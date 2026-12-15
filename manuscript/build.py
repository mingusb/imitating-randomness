#!/usr/bin/env python3
"""Typeset the white paper from the audited binary proof and verify its printed text."""
from __future__ import annotations
import argparse
import hashlib
import io
import urllib.request
import zipfile
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import pymupdf as pdf
from listing import generate,validate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROOF = ROOT/'proof'
SOURCE = PROOF/'BinaryStretch.lean'
TITLE = 'Imitating randomness with pseudorandomness — A restricted analogue of P versus NP'
PDF = ROOT/'Imitating-Randomness.pdf'
LNCS_URL = ('https://cms-resources.apps.public.k8s.springernature.io/springer-cms/'
            'rest/v1/content/27851904/data/LaTeX2e%20Proceedings%20Template%20ZIP')
LNCS_SHA256 = '04ec99046ad9867f6cd54ffd1ef8c47c767b327d1baec77536db0528cd492fa2'


def stage_class(stage):
    """Use Springer's original class file, never execute an unpinned download."""
    dest = stage/'llncs.cls'
    supplied = os.environ.get('LLNCS_CLS')
    if supplied:
        data = Path(supplied).read_bytes()
    elif dest.is_file() and hashlib.sha256(dest.read_bytes()).hexdigest() == LNCS_SHA256:
        return
    else:
        lookup = subprocess.run(['kpsewhich', 'llncs.cls'], capture_output=True, text=True)
        local = Path(lookup.stdout.strip())
        data = local.read_bytes() if local.is_file() else b''
        if hashlib.sha256(data).hexdigest() != LNCS_SHA256:
            with urllib.request.urlopen(LNCS_URL, timeout=45) as response:
                archive = io.BytesIO(response.read())
            with zipfile.ZipFile(archive) as z:
                [entry] = [n for n in z.namelist() if Path(n).name == 'llncs.cls']
                data = z.read(entry)
    if hashlib.sha256(data).hexdigest() != LNCS_SHA256:
        raise ValueError('Expected Springer LNCS 2.25 (2026-09-03). Set LLNCS_CLS to the pinned file.')
    dest.write_bytes(data)


def stage_input(stage):
    stage.mkdir(parents=True,exist_ok=True)
    certificate = (PROOF/'verification/source.sha256').read_text().split()[0]
    if hashlib.sha256(SOURCE.read_bytes()).hexdigest() != certificate:
        raise ValueError("Source differs from the verified file")
    for name in ('article.tex','paper.tex','appendix.tex'):
        shutil.copyfile(HERE/name,stage/name)
    shutil.copyfile(SOURCE,stage/SOURCE.name)
    (stage/'figures').mkdir(exist_ok=True)
    for name in ('record','corners','window'):
        f=HERE/'figures'/(name+'.pdf')
        shutil.copyfile(f,stage/'figures'/f.name)
    return generate(stage)


def check(file,spans):
    with pdf.open(file) as doc:
        assert doc.metadata['title']==TITLE and doc.metadata['author']=='Brian Mingus'
        cover = doc[0].get_text()
        contact = 'brian@cognatory.com'
        assert 'Cognatory, LLC' in cover and contact in cover
        assert any(l.get('uri') == 'mailto:' + contact for l in doc[0].get_links())
        assert not doc.is_encrypted and not doc.embfile_count()
        body=next(p.number for p in doc if p.get_label()=='A1')
        index=next(p.number for p in doc if 'Challenge.BinaryStretch' in p.get_text())
        lines,colors,size=validate(doc,SOURCE,spans,body,index+1)
        external=set()
        for p in doc:
            assert abs(p.rect.width-612)<0.1 and abs(p.rect.height-792)<0.1
            assert not p.get_images(), f"Raster image on p. {p.number+1}"
            assert '\ufffd' not in p.get_text()
            for f in p.get_fonts(full=True):
                assert f[2]!='Type3' and f[1]!='n/a', f
            for l in p.get_links():
                if l['kind']==pdf.LINK_URI:
                    if p.number == 0 and l['uri'] == 'mailto:' + contact:
                        continue
                    assert l['uri'].startswith('https://')
                    external.add(l['uri'])
                else:
                    assert l['kind'] in (pdf.LINK_GOTO, pdf.LINK_NAMED) and 0<=l['page']<len(doc),l
        assert 'https://github.com/mingusb/imitating-randomness' in external
        assert len(external)>=35
        assert any(l.get('page')==body for l in doc[0].get_links())
        markers=[link.get('page') for link in doc[index].get_links()]
        assert markers.count(body+1)==6 and markers.count(len(doc)-1)==12
        cited={l.get('nameddest','')[5:] for p in doc for l in p.get_links()
               if l.get('nameddest','').startswith('cite.')}
        bibliography=re.findall(r'\\bibitem\{(\w+)\}', (HERE/'article.tex').read_text())
        assert len(cited)==len(bibliography) and cited==set(bibliography)
        assert len(doc.get_toc())>=12+len(spans)
        print(f'{body} text and guide pages, {len(spans)} Lean pages. US Letter, vector graphics.')
        print(f'{lines:,} lines, {colors} syntax colors, minimum Lean size {size:.2f} pt.')
        print('Printed line numbers and non-whitespace text match. Internal links and page labels checked.')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check-only',action='store_true',help='inspect the distributed PDF without running TeX')
    p.add_argument('--work',type=Path,default=HERE/'.build')
    a=p.parse_args()
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled')
    stage=a.work.resolve()
    spans=stage_input(stage)
    if a.check_only:
        check(PDF,spans)
        return
    stage_class(stage)
    env=dict(os.environ,SOURCE_DATE_EPOCH='1797292800',FORCE_SOURCE_DATE='1',TZ='UTC')
    # With older minted releases the formatter may need a different Python.
    bin_dir=os.getenv('MINTED_BIN')
    if bin_dir:
        env['PATH']=bin_dir+os.pathsep+env['PATH']
    if subprocess.run(['latexminted','--version'],env=env,capture_output=True).returncode:
        raise SystemExit('latexminted cannot run. Set MINTED_BIN to a compatible Python bin directory.')
    for k in range(2):
        with (stage/f'tex{k+1}.txt').open('wb') as log:
            cmd=['lualatex','-shell-escape','-interaction=nonstopmode','-halt-on-error',
                 '-file-line-error','paper.tex']
            if subprocess.run(cmd,cwd=stage,env=env,stdout=log,stderr=subprocess.STDOUT).returncode:
                raise SystemExit(f'Inspect {log.name}')
    log=(stage/'paper.log').read_text(errors='replace')
    problems=[line for line in log.splitlines() if re.search(
        r"Missing character:|LaTeX Warning: (?:Label|Citation|Reference)|Overfull \\[hv]box|undefined references|multiply defined|duplicate ignored",line)]
    if problems:
        raise SystemExit('\n'.join(problems[:12]))
    check(stage/'paper.pdf',spans)
    shutil.copyfile(stage/'paper.pdf',PDF)
    print(PDF)


if __name__=='__main__':
    main()
