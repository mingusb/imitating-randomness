#!/usr/bin/env python3
"""Additional local replays and statement comparisons. See README.md for the builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

import verify

ROOT = Path(__file__).resolve().parent
CHECKERS = {
    "lean4lean": ("d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436", ".lake/build/bin/lean4lean"),
    "con-ron": ("3f22699b8fd370f97fa9a784f7df7c5decf8e100", "target/release/con-ron"),
    "con-leche": ("5dc36dc15b7bee891a02406b78a8ac816a47baad", ".lake/build/bin/con-leche"),
}
NAMES = ("Extension.binary_stretch", "Standard.paper_stretch",
         "Standard.equivalence", "Standard.at_length")
# Same export roots and order as lake comparator in Lean 4.36.0 for these four claims.
ROOTS = ("Quot Quot.mk Quot.lift Quot.ind".split() + list(NAMES)
         + """Classical.choice Quot.sound propext Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
              Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
              Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
              String.mk Char optParam autoParam semiOutParam outParam""".split())


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_revision(path):
    sha = sp.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=path).strip()
    sp.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=path, check=True)
    return sha


def setup(tools):
    verify.validate()
    verify.originals()
    require(digest(ROOT / "BinaryStretch.lean") ==
            (ROOT / "verification/source.sha256").read_text().split()[0], "Source mismatch")
    for tool, (rev, binary) in CHECKERS.items():
        require(git_revision(tools / tool) == rev, f"Unexpected {tool} revision")
        require(os.access(tools / tool / binary, os.X_OK), f"Build {tool} first")
        print(tool, rev)
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    for pkg in packages:
        folder = ROOT / ".lake/packages" / pkg["name"].strip("«»")
        require(git_revision(folder) == pkg["rev"], f"Revision mismatch for {pkg['name']}")
    print(f"Matched {len(packages)} pinned dependency revisions and tracked files.")
    version = sp.check_output(["lean", "--version"], text=True).strip()
    require("version 4.36.0," in version, "Use the Lean version in lean-toolchain")
    print(version, flush=True)


def sandbox(prefix, packages, tools, work):
    # Linux with a merged /usr. The compiler can write to scratch space only.
    args = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session",
            "--ro-bind", "/usr", "/usr", "--symlink", "usr/bin", "/bin",
            "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
            "--ro-bind", "/etc/ld.so.cache", "/etc/ld.so.cache",
            "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--clearenv",
            "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
            "--setenv", "LEAN_ABORT_ON_PANIC", "1", "--setenv", "LEAN_NUM_THREADS", "3",
            "--setenv", "PATH", "/lean/bin:/usr/bin:/bin",
            "--setenv", "LEAN_PATH", ":".join(packages + ["/work", "/lean/lib/lean"]),
            "--ro-bind", str(prefix), "/lean", "--ro-bind", str(ROOT / ".lake/packages"), "/deps",
            "--bind", str(work), "/work", "--chdir", "/work"]
    for name, (_, binary) in CHECKERS.items():
        # Only the executables are needed in the sandbox.
        args += ["--ro-bind", str(tools / name / binary), "/" + name]
    return args + ["--"]


def run(cmd, *args):
    r = sp.run(cmd + list(args), stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if r.stdout.strip():
        print(r.stdout.rstrip(), flush=True)
    r.check_returncode()
    return r.stdout


def export(cmd, module, path):
    with path.open("wb") as f:
        sp.run(cmd + ["leanexport", module, "--", *ROOTS], stdout=f, check=True)
    print(f"{module} export    {path.stat().st_size} bytes    SHA256 {digest(path)}", flush=True)


def standalone(cmd, work):
    # Compile the published solution from source before creating any reference file.
    shutil.copyfile(ROOT / "BinaryStretch.lean", work / "BinaryStretch.lean")
    print("Fresh compilation without the project's build directory or challenge.")
    run(cmd, "lean", "-o", "BinaryStretch.olean", "BinaryStretch.lean")
    print("Replay of the sole solution module")
    for checker in ("leanchecker", "/lean4lean"):
        print(checker.lstrip("/"), "BinaryStretch")
        run(cmd, checker, "BinaryStretch")
        print("PASS", flush=True)
    (work / "Audit.lean").write_text("import Lean\nimport BinaryStretch\n" +
        "".join(f"#print axioms {n}\n" for n in NAMES) + r"""
open Lean
run_meta do
  let env ← getEnv
  let mut total := 0
  for (name, info) in env.constants.toList do
    if let .axiomInfo _ := info then
      let some i := env.getModuleIdxFor? name | throwError "local axiom {name}"
      let mod := env.header.moduleNames[i.toNat]!
      unless mod.getRoot == `Init do throwError "axiom {name} from {mod}"
      total := total + 1
  IO.println s!"All {total} axiom declarations in the imported environment come from Init."
""")
    audit = run(cmd, "lean", "Audit.lean")
    for name in NAMES:
        match = re.search(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]+)\]", audit)
        require(match and set(match[1].split(", ")) == verify.ALLOWED, f"Axiom mismatch: {name}")
    export(cmd, "BinaryStretch", work / "solution.ndjson")


def challenge(cmd, work):
    # Only declarations from the separately pinned files enter the challenge.
    for source in ("Target", "PaperTest"):
        shutil.copyfile(ROOT / "tests" / f"{source}.lean.fixed", work / f"{source}.lean")
        run(cmd, "lean", "-o", f"{source}.olean", f"{source}.lean")
    raw, names = verify.claims("Generator")
    require(tuple(names) == NAMES, "Expected the four claims in the original order")
    groups = raw.strip().split("\n\n")
    require(len(groups) == len(NAMES), "Unexpected claim format")
    (work / "Benchmark.lean").write_text("\n\n".join(t + " := by sorry" for t in groups) + "\n")
    print("The next four warnings refer to the statement-only challenge.")
    run(cmd, "lean", "-o", "Benchmark.olean", "Benchmark.lean")
    export(cmd, "Benchmark", work / "challenge.ndjson")


def check(tools, tmp):
    prefix = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip())
    path = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    pkgs = ROOT / ".lake/packages"
    deps = ["/deps/" + str(Path(p).relative_to(pkgs)) for p in path.split(":")
            if Path(p).is_relative_to(pkgs)]
    require(deps, "Run verify.py first to build the dependencies")
    for role in ("proof", "target", "lake", "compare"):
        (tmp / role).mkdir()
    def env(role):
        return sandbox(prefix, deps, tools, tmp / role)
    standalone(env("proof"), tmp / "proof")
    print("Exporting the Lake build for a byte comparison on this same host.")
    for f in (ROOT / ".lake/build/lib/lean").glob("BinaryStretch.olean*"):
        if f.name in ("BinaryStretch.olean", "BinaryStretch.olean.private", "BinaryStretch.olean.server"):
            shutil.copyfile(f, tmp / "lake" / f.name)
    export(env("lake"), "BinaryStretch", tmp / "lake/solution.ndjson")
    require(digest(tmp / "lake/solution.ndjson") == digest(tmp / "proof/solution.ndjson"),
            "Solution exports differ")
    print("The two solution exports have the same SHA-256 digest.")
    challenge(env("target"), tmp / "target")
    for name in ("con-ron", "con-leche"):
        print(f"{name} --verified --compare", flush=True)
        cmd = env("compare")[:-1] + [
            "--ro-bind", str(tmp / "proof/solution.ndjson"), "/solution.ndjson",
            "--ro-bind", str(tmp / "target/challenge.ndjson"), "/challenge.ndjson", "--"]
        log = run(cmd, "/" + name, "--verified", "--jobs=3", "--compare",
                  "/challenge.ndjson", "/solution.ndjson")
        for decl in NAMES:
            require(decl + " justified by the solution" in log, f"No confirmation for {decl}")
    print("PASS    Both comparison tools justified all four statements.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", type=Path, help="directory of the three pinned checker repositories")
    args = parser.parse_args()
    tools = args.tools.resolve()
    os.chdir(ROOT)
    setup(tools)
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        check(tools, Path(tmp))


if __name__ == "__main__":
    main()
