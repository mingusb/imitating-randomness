# Rebuilding the white paper

[paper.tex](paper.tex) sets the typography. [article.tex](article.tex) contains the exposition and references. The [three figures](figures/) are provided in editable SVG and vector PDF formats. [appendix.tex](appendix.tex) uses `minted` with the `lean4` lexer and the `xcode` palette.

## Check the distributed PDF

Install Python 3.10 or newer and PyMuPDF. From the repository root, run

```sh
python3 -m pip install PyMuPDF
python3 -B manuscript/build.py --check-only
```

The checker verifies the source checksum and compares all non-whitespace characters in the printed proof with [BinaryStretch.lean](../proof/BinaryStretch.lean) line by line. It checks line numbers, syntax colour, minimum printed size, vector content, page labels and the internal links. This test checks the typesetting. It does not run the proof checker.

## Typeset the paper

The published copy was built with LuaLaTeX (TeX Live 2025), minted 3, latexminted 0.6.0 and Pygments 2.19.1. It uses Latin Modern, IBM Plex Sans, JetBrains Mono NL, DejaVu Sans Mono and FreeMono. The TeX distribution needs the packages in [paper.tex](paper.tex). Confirm that `latexminted --version` works in the build environment.

```sh
python3 -B manuscript/build.py
```

The build invokes LuaLaTeX twice with shell escape enabled for minted. Only run it on trusted sources. To use a separate Python installation for the highlighter, set `MINTED_BIN` to its executable directory. Python 3.12 works with the latexminted release used here.

The builder writes intermediate files to `manuscript/.build/` and replaces the top-level PDF only after its checks pass. [listing.py](listing.py) chooses page breaks between complete blocks of Lean code, preserves the original line numbers, and generates the links on page 5. The appendix comes directly from the same file the verifier reads. A different TeX or font release can change the layout.

To edit a diagram, change its SVG and regenerate the matching PDF before rebuilding the paper. For example, with librsvg installed, run

```sh
cd manuscript/figures
rsvg-convert --format=pdf --output=window.pdf window.svg
```
