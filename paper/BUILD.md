# Build the paper

From this directory, run either:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

or use [Tectonic](https://tectonic-typesetting.github.io/):

```sh
tectonic --untrusted main.tex
```

All manuscript inputs are included. A first Tectonic build downloads the
standard TeX resource bundle. The release-preparation record specifies
the compiler version used for the supplied PDF.
