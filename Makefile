# Interval lock table — Coq formalization + extracted checker
#
# The toolchain (coqc 8.16 + ocamlc) lives outside the repo; override
# TOOLCHAIN_ROOT if it moves.

TOOLCHAIN_ROOT ?= $(HOME)/toolchain/root
export PATH := $(TOOLCHAIN_ROOT)/usr/bin:$(PATH)
export COQLIB := $(TOOLCHAIN_ROOT)/usr/lib/ocaml/coq
export OCAMLLIB := $(TOOLCHAIN_ROOT)/usr/lib/ocaml
export OCAMLFIND_CONF := $(HOME)/toolchain/ocamlfind.conf
export OCAMLFIND_LDCONF := ignore

.PHONY: all check clean

all: check

# Compiles IntervalLocks.v (all proofs) and, via the Extraction
# command at the end of the file, produces checker.ml / checker.mli.
checker.ml checker.mli IntervalLocks.vo: IntervalLocks.v
	coqc IntervalLocks.v

# Bytecode executable (no C toolchain available for ocamlopt/-custom).
checker: checker.ml checker.mli main.ml
	ocamlfind ocamlc checker.mli checker.ml main.ml -o checker

# Run the boundary scenario; exits non-zero if any check fails.
check: checker
	ocamlrun ./checker

clean:
	rm -f IntervalLocks.vo IntervalLocks.vok IntervalLocks.vos \
	      IntervalLocks.glob checker checker.ml checker.mli \
	      checker.cmi checker.cmo main.cmi main.cmo
