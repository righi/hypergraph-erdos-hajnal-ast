.PHONY: all clean distclean
all: main.pdf
main.pdf: main.tex refs.bib
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
clean:
	latexmk -c
distclean:
	latexmk -C
