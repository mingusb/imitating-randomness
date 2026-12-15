#!/usr/bin/env python3
"""Verify BinaryStretch.lean against independent, hash-pinned statements."""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
SOURCES = ("Target", "PaperTest")
SUITES = ("Generator",)
EXPECTED = {"Standard.at_length", "Standard.equivalence", "Standard.paper_stretch",
            "Extension.binary_stretch"}


def validate():
    expected = {f"{s}.lean" for s in SOURCES} | {f"tests/{s}.claims" for s in SUITES}
    checked = set()
    for path in sorted((ROOT / "tests").glob("*.sha256")):
        for record in path.read_text().splitlines():
            digest, name = record.split()
            if name not in expected or name in checked:
                raise SystemExit(f"Unexpected target {name}")
            file = ROOT / name if name.endswith(".claims") else path.parent / (name + ".fixed")
            if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Changed target {name}")
            checked.add(name)
    if checked != expected:
        raise SystemExit(f"Missing targets {sorted(expected - checked)}")


def originals():
    # Confirm the literal definitions in the single file and recheck the same proof
    # text against the unmodified declarations in their original imports.
    code = (ROOT / "BinaryStretch.lean").read_text()
    imports = re.findall(r"^(?:public )?import (?:all )?(\S+)$", code, re.M)
    if not code.startswith("module\n") or not code.endswith("\nend\n"):
        raise SystemExit("Expected a single public Lean module")
    proof = code.split("@[expose] public section\n", 1)[1][:-5]
    for source in SOURCES:
        data = (ROOT / "tests" / (source + ".lean.fixed")).read_text()
        literal = re.sub(r"^import .+\n", "", data, flags=re.M).strip()
        if proof.count(literal) != 1:
            raise SystemExit(f"Missing or changed declaration block: {source}")
        proof = proof.replace(literal, "")
    prefix = "".join("import " + m + "\n" for m in [*imports, *SOURCES])
    return prefix + proof


def comparator(standalone=False):
    # Only the reference contains holes. No part of it is imported by the solution.
    imports, sections, names = set(), [], []
    for suite in SUITES:
        raw, suite_names = claims(suite)
        names.extend(suite_names)
        imports.update(re.findall(r"^import (\w+)$", raw, re.M))
        body = re.sub(r"^import \w+\n", "", raw, flags=re.M).strip()
        sections.append("section\n" + re.sub(
            r"(?ms)(^theorem .*?)(?=\n\n|\Z)", r"\1 := by sorry", body) + "\nend\n")
    if len(names) != 4 or set(names) != EXPECTED:
        raise SystemExit("Expected the four generator claims")
    config = dict(challenge_module="Benchmark", solution_module="Submission",
                  theorem_names=names, permitted_axioms=sorted(ALLOWED))
    work = ROOT / ".references"
    work.mkdir()
    try:
        for source in SOURCES:
            shutil.copyfile(ROOT / "tests" / (source + ".lean.fixed"), work / (source + ".lean"))
        (work / "Benchmark.lean").write_text("".join(f"import {m}\n" for m in sorted(imports))
                                             + "\n" + "\n".join(sections))
        code = originals()
        (work / "Submission.lean").write_text(code)
        if standalone:
            # Independent elaboration of the fixed statements with the public module's
            # import header. The solution here is the actual on-disk module, unedited.
            config["solution_module"] = "BinaryStretch"
            header = (ROOT / "BinaryStretch.lean").read_text().split("@[expose] public section", 1)[0]
            targets = [re.sub(r"^import .+\n", "", (work / (s + ".lean")).read_text(), flags=re.M)
                       for s in SOURCES]
            (work / "Benchmark.lean").write_text(header + "@[expose] public section\n" +
                "\n".join(targets + sections) + "\nend\n")
        print("Checking", config["solution_module"], "against", len(names), "claims.", flush=True)
        settings = work / "comparator.json"
        settings.write_text(json.dumps(config, indent=2) + "\n")
        subprocess.run(["lake", "comparator", "--paranoid", "--config=.references/comparator.json"],
                       cwd=ROOT, check=True)
    finally:
        shutil.rmtree(work)


DECL = re.compile(r"^(?:@\[[^\]]+\] )?(?:public |private |noncomputable )*"
                  r"(theorem|lemma|abbrev|def|inductive|structure)\s+(\S+)")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def claims(module):
    raw = (ROOT / "tests" / (module + ".claims")).read_text().strip()
    names = re.findall(r"^theorem (\S+)", raw, re.M)
    if not names or len(names) != len(set(names)):
        raise SystemExit(f"Malformed claims for {module}")
    return raw, names


def declarations(modules):
    # This source inventory assumes the explicit namespace blocks used in this project.
    decls = {}
    for name, code in modules.items():
        scope = []
        for line in COMMENT.sub("", code).splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end ") and scope and line.split()[1] == scope[-1]:
                scope.pop()
            elif match := DECL.match(line):
                kind, decl = match.groups()
                decls[".".join([*scope, decl])] = [name, kind]
    return decls


def lean_program(modules, names):
    def literals(seq):
        return ", ".join(chr(96) + n for n in seq)

    return ("import Lean\nimport BinaryStretch\n" + LEAN
            .replace("@ROOTS@", literals(names)).replace("@MODULES@", literals(modules)))


LEAN = r"""
open Lean
private def home (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private partial def traceRefs (env : Environment) (id : Name) : StateM NameSet Unit := do
  if (← get).contains id then return
  modify (·.insert id)
  if !([@MODULES@] : List Name).contains (home env id) then return
  if let some info := env.find? id then
    for n in info.getUsedConstantsAsSet.toArray do traceRefs env n

run_meta do
  let env ← getEnv
  let roots := [@ROOTS@]
  for n in roots do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let ax ← Lean.collectAxioms n
    IO.println s!"AXIOMS\t{n}\t{String.intercalate "," (ax.toList.map toString)}"
    for id in (((traceRefs env n).run {}).2).toArray.qsort Name.lt do
      if (home env id).getRoot == `PaperLib then
        IO.println s!"DIRECT\t{n}\t{id}"
  let seen := (roots.forM (traceRefs env)).run {} |>.2
  for name in seen.toArray.qsort Name.lt do
    if let some info := env.find? name then
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
        | _ => "other"
      IO.println s!"USED\t{home env name}\t{kind}\t{name}"

"""


def run_audit(prefix, output):
    source = ROOT / "BinaryStretch.lean"
    modules = {source.stem: source.read_text()}
    names = [n for suite in SUITES for n in claims(suite)[1]]
    source_decls = declarations(modules)
    program = lean_program(modules, names)
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "Reach.lean"
        path.write_text(program)
        p = subprocess.run([*prefix, "lean", str(path)], text=True, cwd=ROOT, stdout=subprocess.PIPE)
        if p.returncode:
            raise SystemExit(p.stdout)
    axioms, used, links = {}, {}, {n: [] for n in names}
    for line in p.stdout.splitlines():
        fields = line.split("\t")
        if fields[0] == "AXIOMS":
            axioms[fields[1]] = sorted(filter(None, fields[2].split(",")))
        elif fields[0] == "USED":
            mod, kind, symbol = fields[1:]
            used[symbol] = (mod, kind)
        elif fields[0] == "DIRECT":
            links[fields[1]].append(fields[2])
    if set(names) != set(axioms):
        raise SystemExit("Missing axiom reports")
    for key, ax in axioms.items():
        if set(ax) - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {key}: {ax}")
    dead = sorted(set(source_decls) - used.keys())
    direct = {key: val for key, val in used.items() if val[0].startswith("PaperLib.")}
    if explicit := set(direct) ^ set().union(*links.values()):
        raise SystemExit(f"Inconsistent PaperLib references {explicit}")
    if not direct:
        raise SystemExit("No library references found")
    by_kind = Counter(kind for mod, kind in direct.values())
    report = dict(modules=len(modules), lines=sum(len(c.splitlines()) for c in modules.values()),
                  nonblank_code=sum(bool(s.strip()) for s in COMMENT.sub("", modules[source.stem]).splitlines()),
                  source_declarations=len(source_decls),
                  theorems=sum(k in ("lemma", "theorem") for m, k in source_decls.values()),
                  unused=dead, paperlib_declarations=len(direct), by_kind=dict(by_kind),
                  paperlib_modules=len(set(m for m, _ in direct.values())),
                  claims=len(names), axioms=axioms, paperlib_by_claim=links)
    print(json.dumps({k: v for k, v in report.items() if k not in ("axioms", "paperlib_by_claim")},
                     ensure_ascii=False, indent=2))
    if output:
        output.mkdir(exist_ok=True, parents=True)
        (output / "source.sha256").write_text(hashlib.sha256(source.read_bytes()).hexdigest()
                                                + "  BinaryStretch.lean\n")
        with (output / "library.tsv").open("w") as fp:
            print("module", "kind", "name", sep="\t", file=fp)
            for n, (m, k) in sorted(used.items(), key=lambda kv: (*kv[1], kv[0])):
                if m.partition(".")[0] in {"PaperLib", "CslibFrontier", "Cslib", "Mathlib", "TauCeti"}:
                    print(m, k, n, sep="\t", file=fp)
        (output / "audit.json").write_text(json.dumps(report, indent=2, ensure_ascii=False,
                                                      sort_keys=True) + "\n")
        (output / "paperlib.tsv").write_text("module\tkind\tname\n" + "".join(
            f"{m}\t{k}\t{n}\n" for n, (m, k) in sorted(direct.items(), key=lambda kv: (*kv[1], kv[0]))))
    if dead:
        raise SystemExit("Unused local declarations found")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-only", action="store_true", help="build and report dependencies only")
    parser.add_argument("--output", type=Path, help="write JSON and TSV dependency reports here")
    parser.add_argument("--comparison", choices=("both", "original", "standalone"), default="both",
                        help="compare against original imports, the single-module header, or both")
    args = parser.parse_args()
    if (ROOT / "lean-toolchain").read_text().strip() not in (
            "leanprover/lean4:v4.36.0",):
        raise SystemExit("The proof is pinned to Lean 4.36.0")
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT).strip()
    if "version 4.36.0," not in version:
        raise SystemExit("Please use the Lean release specified in lean-toolchain")
    print(version, flush=True)
    validate()
    originals()
    subprocess.run(["lake", "build", "BinaryStretch"], cwd=ROOT, check=True)
    run_audit(["lake", "env"], args.output)
    if not args.audit_only:
        if args.comparison in ("both", "original"):
            comparator()
        if args.comparison in ("both", "standalone"):
            comparator(standalone=True)


if __name__ == "__main__":
    main()
