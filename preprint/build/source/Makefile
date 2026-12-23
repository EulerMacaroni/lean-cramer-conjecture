.PHONY: all
all:
	@set -eu; \
	out=$$(mktemp -d "$${TMPDIR:-/tmp}/frame-paper.XXXXXXXX"); \
	trap 'rm -f "$$out"/article.*; rmdir "$$out"' EXIT; \
	latexmk -norc -pdf -halt-on-error -file-line-error -interaction=nonstopmode \
	  -outdir="$$out" article.tex; \
	cp "$$out/article.pdf" ../../article.pdf
