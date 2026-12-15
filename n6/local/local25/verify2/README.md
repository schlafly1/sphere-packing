# verify2: airtight re-verification of local25 (Dec 14, 2026, PST)

The original certificate files in .. are untouched. Everything here is new.

- verify_tree2.py (sha256 850259817c9c12fae1676044e6bf3e257b1f13cb63910386e30a5ebaf9dc4cd1) is an independent python-flint arb verifier at 128 bits. It does not use local_bnb.py or iv.py.
  - `frames`: sanity checks on frames.pkl.
  - `stage1 NW`: recomputes Stage 1 from scratch on an outward domain, then checks the start box and replays the top bisection. Output: stage1_domain.json.
  - `wedge`: rechecks the wedge side condition on the hand-off box H. Output: wedge.json.
  - `run NW`: checks every node of all 1,024 tasks in resumable units of 4,000 nodes. Output: tasks/*.json.
  - `summary`: writes summary.json.
- negtest.py runs the corruption tests. Output: negtest.json, negtest.log, and the corrupted copies in neg/.
- Result: ALL_OK. 277,982 nodes; 3,068,617 removed slabs on 266,520 nodes. The verifier's own FBBT box C' lies inside the recorded C at all 140,288 split and psatz nodes, so no fallback was needed. All 137,694 leaves closed with 0 failures. Run time: 7,416 core-seconds, 24.5 min wall on 5 workers at nice 19.
- Negative tests: N1–N5, N7 and N8 were all rejected as expected. N6 was rejected with the fallback off. N6b is informative: that slab really is infeasible.
