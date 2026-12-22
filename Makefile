.PHONY: all paper check lean
all: paper check

paper:
	latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error counting-coloring.tex

check:
	python3 -B research/certify_lfp_flow.py
	python3 -B research/check_shell_trade.py
	@set -eu; work=$$(mktemp -d); trap 'rm -f "$$work/scalar.json" "$$work/tests.json"; rmdir "$$work"' EXIT; \
	python3 -B research/certify_general_lfp.py > "$$work/scalar.json"; \
	cmp "$$work/scalar.json" research/general-lfp-certificate.json; \
	python3 -B research/check_general_lfp.py > "$$work/tests.json"; \
	cmp "$$work/tests.json" research/general-lfp-tests.json; \
	echo 'Both JSON reports match the checked-in files.'

lean:
	lake build
	lake env lean Audit.lean
	lake env lean ExecutableTest.lean
