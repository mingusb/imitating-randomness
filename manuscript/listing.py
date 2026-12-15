"""Lay out the complete checked source in declaration order and test the rendered glyphs."""
import json
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from hashlib import sha256
from difflib import unified_diff

# In order. Page breaks are calculated from the pinned file below.
TOPICS = [
    "The generator and the observer",
    "Two definitions of binary stretch",
    "Preserving acceptance in PaperLib",
    "Simulation and parity",
    "A nonzero polynomial coefficient",
    "Cancellation at sixteen corners",
    "Two checks on one record",
    "Flips that preserve a check",
    "One record’s contribution",
    "Combining records and parities",
    "The suffix bound and interval colours",
    "One split and its sample estimates",
    "Selecting a split from the record",
    "Sampling and replaying intervals",
    "Checking a record after a flip",
    "One record per retained run",
    "Counting records and choosing parameters",
    "Binary stretch for all large seeds",
]
def paginate(lines):
    """Minimize page count, then raggedness. Break at whole declarations."""
    cost = [0]
    for line in lines:
        cost.append(cost[-1] + (1045 if line.strip() else 373))
    # Page breaks inside multi-paragraph comments would confuse the lexer.
    comments = 0
    breaks = [0]
    for i, s in enumerate(lines[:-1], 1):
        comments += s.count("/-") - s.count("-/")
        if not comments and not s.strip() and not lines[i].startswith("end"):
            breaks.append(i)
    breaks.append(len(lines))
    limit = 70700

    @lru_cache(None)
    def plan(i):
        if i == len(breaks)-1:
            return 0, 0, ()
        options = []
        for j in range(i+1, len(breaks)):
            size = cost[breaks[j]]-cost[breaks[i]]
            if size > limit:
                break
            pages, loss, rest = plan(j)
            options.append((pages + 1, loss + (limit-size)**2, (breaks[j],)+rest))
        return min(options, default=(10_000, 0, ()))

    count, _, end = plan(0)
    if count >= 10_000:
        raise ValueError("A paragraph no longer fits on one page")
    spans = list(zip([1]+[x+1 for x in end[:-1]], end))
    assert [l for i,j in spans for l in lines[i-1:j]] == lines
    return spans



def generate(stage):
    source = stage / 'BinaryStretch.lean'
    lines = source.read_text(encoding='utf-8').splitlines()
    spans = paginate(lines)
    if len(spans) != len(TOPICS):
        raise ValueError("New proof pagination requires a new table of contents")
    def locate(name):
        ln = next(i for i,s in enumerate(lines,1) if s.startswith(name))
        page = next(q for q,(a,b) in enumerate(spans,1) if a<=ln<=b)
        return ln, page
    body = [rf"\proofpage{{{q}}}{{{a}}}{{{b}}}{{{label}}}"
            for q,((a,b),label) in enumerate(zip(spans,TOPICS),1)]
    (stage/'proof-pages.tex').write_text("\n".join(body)+"\n",encoding="utf-8")
    (stage/'pages.json').write_text(json.dumps(spans)+"\n")
    targets = [
        ('def BinaryStretch ', 'Original', 'Challenge.BinaryStretch'),
        ('def PaperStretch ', 'Paper', 'Standard.PaperStretch'),
        ('theorem at_length ', 'Block', 'Standard.at_length'),
        ('theorem paper_stretch ', 'Stretch', 'Standard.paper_stretch'),
        ('theorem equivalence ', 'Equiv', 'Standard.equivalence'),
        ('theorem Extension.binary_stretch ', 'Result', 'Extension.binary_stretch'),
    ]
    index = []
    for prefix, key, sym in targets:
        n,p = locate(prefix)
        sym = sym.replace('_', r'\_')
        index.append(rf"\newcommand{{\entry{key}}}{{\sourceentry{{{p}}}{{{n}}}{{{sym}}}}}")
    hexd = sha256(source.read_bytes()).hexdigest()
    index.append(r"\newcommand{\proofhash}{"+hexd+"}")
    index.append(r"\newcommand{\lengthinlines}{"+f"{len(lines):,}"+"}")
    (stage/'entries.tex').write_text("\n".join(index)+"\n",encoding="utf-8")
    return spans


def validate(doc, src_file, spans, text_pages, index_page):
    """Compare non-space text and every printed line number against the source."""
    source = src_file.read_text(encoding="utf-8").splitlines()
    if len(doc)!=text_pages+len(spans):
        raise ValueError(f'Expected {text_pages} body and {len(spans)} listing pages, got {len(doc)}')
    colors = set()
    previous = 0
    min_size = 1000
    for offset,(first,last) in enumerate(spans):
        page = doc[text_pages+offset]
        assert first == previous+1
        previous = last
        links = page.get_links()
        assert any(x.get('page') == index_page-1 for x in links), page.number
        rows = defaultdict(list)
        printed = {}
        assert page.get_label()==f'A{offset+1}'
        for block in page.get_text('rawdict')['blocks']:
            for line in block.get('lines',[]):
                for span in line['spans']:
                    if 'Mono' not in span['font']:
                        label=''.join(c['c'] for c in span['chars']).strip()
                        x,y=span['origin']
                        if x < 60 and y > 48 and label.isdecimal():
                            printed[int(label)]=round(y)
                        continue
                    colors.add(span['color'])
                    min_size = min(min_size,span['size'])
                    for ch in span['chars']:
                        x,y = ch['origin']
                        if not ch['c'].isspace():
                            assert 58<=x<=570 and 47<=y<757, (page.number,x,y,ch['c'])
                            rows[round(y)].append((x,ch['c']))
        seen=[''.join(c for _,c in sorted(row)) for _,row in sorted(rows.items())]
        numbers=[n for n in range(first,last+1) if source[n-1].strip()]
        expected=[''.join(source[n-1].split()) for n in numbers]
        if set(printed) != set(range(first+(-first)%5, last+1, 5)):
            raise ValueError(f'Unexpected line numbers on A{offset+1}')
        for n,y in zip(numbers,sorted(rows)):
            if n in printed and abs(printed[n]-y)>1:
                raise ValueError(f'Misplaced source line number {n}')
        if seen!=expected:
            raise ValueError(f'Listing page {offset+1}: '+'\n'.join(unified_diff(expected,seen,n=1))[:560])
    if previous!=len(source) or len(colors)<4 or min_size<8:
        raise ValueError((previous,len(colors),min_size))
    return len(source),len(colors),min_size
