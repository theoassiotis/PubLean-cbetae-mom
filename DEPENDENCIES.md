# Dependencies

Lean is pinned to `leanprover/lean4:v4.36.0-rc1`. The complete dependency resolution is in `lake-manifest.json`. The exact external package commits are listed below.

| Package | Commit |
| --- | --- |
| mathlib | `625d8914199bc567cca9b91f90e8e5afafa5ae51` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `b3cc36c295aa5e3e3c0197b09a6556298e710447` |
| proofwidgets | `17137fad38a2cc782ff00b323a13c3a991d085ab` |
| aesop | `cbdde3aa2665915fb286c48bcd4cdf885c629511` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `4453b52d2468f4c346a8711d728c0742e7483c9b` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

Mathlib is the sole direct mathematical dependency. Its transitive public dependencies retain the exact revisions above. There are no companion-project source dependencies or private package inputs, so no `vendor/` tree is required. All 379 production Lean modules and their project-local imports are included. Comparator support uses core Lake, Lean's exporter and kernel, and Nanoda supplied with the pinned toolchain. Python 3.11 or newer handles inventory checks. Linux Bubblewrap is required for Comparator. The optional Docker runner is under `comparators/`.

The library source uses the Apache-2.0 licence. Public dependencies are fetched separately and retain their own licences and notices. No toolchain, cache or prebuilt artifact is bundled.
