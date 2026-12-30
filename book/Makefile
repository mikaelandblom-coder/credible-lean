# make: numbers, then the PDF.   make check: data and numbers are what the scripts make.
NUM := $(wildcard numbers/ch*.py) numbers/figs.py
all: $(NUM:.py=.tex)
	pdflatex -interaction=nonstopmode -halt-on-error book.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error book.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error book.tex | grep -i "warning\|overfull\|output written" || true
numbers/figs.tex: numbers/ch04.tex
numbers/%.tex: numbers/%.py numbers/common.py data/portfolio.csv
	cd numbers && python3 $*.py >/dev/null
check:
	python3 data/make_portfolio.py --check
	for f in $(NUM); do (cd numbers && python3 $$(basename $$f) --check) || exit 1; done
