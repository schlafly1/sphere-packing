# Acknowledgements

The searches were run on a Linux cloud machine, on the author's Windows PCs, and on the author's NVIDIA Jetson and DGX machines.

The repository uses Python, NumPy, SciPy, SymPy, mpmath, and python-flint. SciPy is used for optimisation and linear programming in the square and triangle searches. SymPy checks the exact \(N=5\) algebraic identities. mpmath supplies the high-precision and interval arithmetic. python-flint is the optional hundred-digit check in `programs/n5/n5_exact_verify.py`. There is no C++ source in this repository.

The proofs are checked in Lean 4 with Mathlib. The pin is toolchain `leanprover/lean4:v4.35.0-rc2` and Mathlib tag `v4.35.0-rc2`, revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

The notes and manuscripts were set with LaTeX and pandoc. The history is kept in Git and on GitHub.

LLM-based coding and proof assistants, Grok Bot and Cursor cloud agents, were used while writing programs and formal proofs. The packing statements were checked by the programs in `programs/` and by the Lean kernel.
