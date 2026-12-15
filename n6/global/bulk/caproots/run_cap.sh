#!/bin/sh
# usage: run_cap.sh K CAP   -> out/capK.{trees,json}
P=${N6PROTO:?set N6PROTO to the producer working tree}/producer; K=$1; CAP=$2; mkdir -p out
nice -n 19 $P/clib/n6prod $P/data/lean/n6.problem $P/data/tab_d2.table.f64 $P/bulk/roots/cuts.open.f64 $K $((K+1)) out/cap$K --depths $P/bulk/roots/cuts.open.depth --nodecap $CAP > out/cap$K.json 2> out/cap$K.err
