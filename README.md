# CβE partition-function moments in Lean

This library formalises the main results of *On the moments of the partition function of the CβE field*, arXiv:2011.10323v3.

For positive integers k and q, it proves the finite weighted interlacing-array formula for the k-th moment of the partition function, the exact Matsumoto Jack-polynomial identity used in that formula, and the asymptotic limit with the paper's explicit integral coefficient. Theorem 1.1 covers all β>0 for k=1, β<4q² for k=2, and β≤2 for k≥3. Proposition 1.2 gives the limit whenever that coefficient is finite. Proposition 1.3 and Lemmas 3.5–3.7 establish the stated finiteness ranges and reduced coefficient formulas.

The main entry point is `CBetaE.lean`. Source-facing moment and limit theorems are exported from `CBetaE/UnconditionalPaperTheorems.lean`, and the admissibility ranges from `CBetaE/Proposition13.lean`.

## Build and verify

Install the exact toolchain in `lean-toolchain`. On a fresh checkout, restore the pinned public dependencies and their cache, then run:

```sh
lake exe cache get
lake build
python3 verification/check.py
bash scripts/verify.sh
```

Python 3.11 or newer is required. To run the 17-target Comparator suite on Linux with Bubblewrap user namespaces:

```sh
bash scripts/verify-comparator.sh
```

The combined configuration checks acceptance with both Lean's kernel and Nanoda bundled with this Lean release. A Docker runner is provided for Linux environments requiring nested namespace support. Full commands are in `VERIFICATION.md`.

- [Paper-to-Lean correspondence](CORRESPONDENCE.md)
- [Corrections, proof alternatives and scope limitations](CORRECTIONS.md)
- [Verification commands](VERIFICATION.md)
- [Completed checks and evidence scope](VERIFICATION_REPORT.md)
- [Dependencies](DEPENDENCIES.md), [references](REFERENCES.md), and [third-party notices](THIRD_PARTY_NOTICES.md)

The code is distributed under Apache License 2.0. See `LICENSE` and `CITATION.cff`.
