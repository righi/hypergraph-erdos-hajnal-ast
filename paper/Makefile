# Build the paper and the supplementary note.
#   make          build both PDFs
#   make paper    build entropy-defect-blowup-AST.pdf
#   make supplement  build supplement-theorem-B.pdf
#   make clean    remove auxiliary files (keeps PDFs and .bbl)
#   make distclean   remove auxiliary files, PDFs and .bbl
MAIN := entropy-defect-blowup-AST
SUPP := supplement-theorem-B
LATEXMK := latexmk -pdf -interaction=nonstopmode -halt-on-error

.PHONY: all paper supplement clean distclean
all: paper supplement
paper: $(MAIN).pdf
supplement: $(SUPP).pdf

$(MAIN).pdf: $(MAIN).tex refs.bib
	$(LATEXMK) $(MAIN).tex

$(SUPP).pdf: $(SUPP).tex refs.bib
	$(LATEXMK) $(SUPP).tex

clean:
	latexmk -c $(MAIN).tex $(SUPP).tex

distclean:
	latexmk -C $(MAIN).tex $(SUPP).tex
	rm -f $(MAIN).bbl $(SUPP).bbl

# Regenerate and check all numerical tables and claims (see ../computations/README.md).
.PHONY: computations
computations:
	cd .. && for s in kst_table thresholds small_claims entropy_checks embedding_checks \
	    table2_v2 barrier_constants r3_exponent_comparison; do \
	  python3 computations/$$s.py || exit 1; done
