#!/usr/bin/env python3
"""Typeset the white paper from the audited binary proof and verify its printed text."""
from __future__ import annotations
import argparse
import hashlib
import json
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
BODY = 8
INDEX_PAGE = 5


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
        assert not doc.is_encrypted and not doc.embfile_count()
        lines,colors,size=validate(doc,SOURCE,spans,BODY,INDEX_PAGE)
        external=set()
        for p in doc:
            assert abs(p.rect.width-612)<0.1 and abs(p.rect.height-792)<0.1
            assert not p.get_images(), f"Raster image on p. {p.number+1}"
            assert '\ufffd' not in p.get_text()
            for f in p.get_fonts(full=True):
                assert f[2]!='Type3' and f[1]!='n/a', f
            for l in p.get_links():
                if l['kind']==pdf.LINK_URI:
                    assert l['uri'].startswith('https://')
                    external.add(l['uri'])
                else:
                    assert l['kind'] in (pdf.LINK_GOTO, pdf.LINK_NAMED) and 0<=l['page']<len(doc),l
        assert 'https://github.com/mingusb/imitating-randomness' in external
        assert len(external)>=7
        markers=[link.get('page') for link in doc[INDEX_PAGE-1].get_links()
                 if link.get('page',-1)>=BODY+1]
        assert set(range(INDEX_PAGE,BODY)) <= {x.get('page') for x in doc[INDEX_PAGE-1].get_links()}
        assert any(x.get('page') == INDEX_PAGE for x in doc[0].get_links())
        assert markers.count(BODY+1)==6 and markers.count(len(doc)-1)==12
        assert len(doc.get_toc())>=BODY+len(spans)
        print(f'{BODY} text and guide pages, {len(spans)} Lean pages. US Letter, vector graphics.')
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
        r"Missing character:|Overfull \\[hv]box|undefined references|multiply defined|duplicate ignored",line)]
    if problems:
        raise SystemExit('\n'.join(problems[:12]))
    check(stage/'paper.pdf',spans)
    shutil.copyfile(stage/'paper.pdf',PDF)
    print(PDF)


if __name__=='__main__':
    main()
