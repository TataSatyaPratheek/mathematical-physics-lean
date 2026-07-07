.PHONY: all clean

all: main.pdf

main.pdf: main.tex preamble.tex leanstyle.tex notation.tex \
           frontmatter/*.tex chapters/*.tex appendices/*.tex backmatter/*.bib figures/*.tex
	latexmk -pdf -interaction=nonstopmode main.tex

clean:
	latexmk -C
	rm -f *.aux *.log *.out *.toc *.lof *.lot *.bbl *.blg *.idx *.ilg *.ind *.fls *.fdb_latexmk
