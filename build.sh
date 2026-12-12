#!/bin/sh
# Build and run the verified interval-lock-table checker.
#
#   ./build.sh        compile proofs, extract, build, run the scenario
#   ./build.sh clean  remove build artifacts
#
# The Coq/OCaml toolchain lives outside the repo (no root needed);
# override TOOLCHAIN_ROOT if it moves.

set -eu

TOOLCHAIN_ROOT="${TOOLCHAIN_ROOT:-$HOME/toolchain/root}"

export PATH="$TOOLCHAIN_ROOT/usr/bin:$PATH"
export COQLIB="$TOOLCHAIN_ROOT/usr/lib/ocaml/coq"
export OCAMLLIB="$TOOLCHAIN_ROOT/usr/lib/ocaml"
export OCAMLFIND_CONF="$HOME/toolchain/ocamlfind.conf"
export OCAMLFIND_LDCONF=ignore

cd "$(dirname "$0")"

if [ "${1:-}" = "clean" ]; then
  rm -f IntervalLocks.vo IntervalLocks.vok IntervalLocks.vos \
        IntervalLocks.glob checker checker.ml checker.mli \
        checker.cmi checker.cmo main.cmi main.cmo
  exit 0
fi

echo "== [1/3] coqc: verify proofs and extract checker.ml =="
coqc IntervalLocks.v

echo "== [2/3] ocamlc: build the extracted checker =="
ocamlfind ocamlc checker.mli checker.ml main.ml -o checker

echo "== [3/3] run the boundary scenario =="
ocamlrun ./checker
