# Rebuilding the white paper

[paper.tex](paper.tex) uses [Springer’s LNCS proceedings template](https://www.springer.com/gp/computer-science/lncs/forthcoming-proceedings). The [2012 paper](https://doi.org/10.1007/978-3-642-32512-0_38) appeared in volume 7408 of that series. This manuscript is an independent white paper. [article.tex](article.tex) contains the exposition and references. The [three figures](figures/) are provided in editable SVG and vector PDF formats. [appendix.tex](appendix.tex) uses `minted` with the `lean4` lexer and the `xcode` palette.

## Check the distributed PDF

Install Python 3.10 or newer and PyMuPDF. From the repository root, run

```sh
python3 -m pip install PyMuPDF
python3 -B manuscript/build.py --check-only
```

The checker verifies the source checksum and compares all non-whitespace characters in the printed proof with [BinaryStretch.lean](../proof/BinaryStretch.lean) line by line. It checks line numbers, syntax colour, minimum printed size, vector content, page labels and the internal links. This test checks the typesetting. It does not run the proof checker.

## Typeset the paper

The published copy was built with LuaLaTeX (TeX Live 2025), minted 3, latexminted 0.6.0 and Pygments 2.19.1. It uses the template’s `newtxtext` and `newtxmath` fonts, IBM Plex Sans, JetBrains Mono NL, DejaVu Sans Mono and FreeMono. The TeX distribution needs the packages in [paper.tex](paper.tex). Confirm that `latexminted --version` works in the build environment. On TeX Live, install the `newtx`, `tex-gyre`, `fontaxes` and `kastrup` packages if they are missing.

The build uses Springer's original `llncs.cls` version 2.25, dated 2026-09-03. The SHA-256 digest is `04ec99046ad9867f6cd54ffd1ef8c47c767b327d1baec77536db0528cd492fa2`. For an offline build, set `LLNCS_CLS` to the path of that file. Otherwise, the builder checks its working directory and the TeX installation, then fetches the official template if necessary. It checks the digest before using the file. The PDF check alone needs neither TeX nor network access.

```sh
python3 -B manuscript/build.py
```

The build invokes LuaLaTeX twice with shell escape enabled for minted. Only run it on trusted sources. To use a separate Python installation for the highlighter, set `MINTED_BIN` to its executable directory. Python 3.12 works with the latexminted release used here.

The builder writes intermediate files to `manuscript/.build/` and replaces the top-level PDF only after its checks pass. [listing.py](listing.py) chooses page breaks between complete blocks of Lean code, preserves the original line numbers, and generates the links in Table 1. The appendix comes directly from the same file the verifier reads. A different TeX or font release can change the layout.

To edit a diagram, change its SVG and regenerate the matching PDF before rebuilding the paper. For example, with librsvg installed, run

```sh
cd manuscript/figures
rsvg-convert --format=pdf --output=window.pdf window.svg
```
