# Verification report

## Mathematical source identifier

The paper is arXiv:2011.10323v3. The package keeps Lean v4.36.0-rc1 and all nine public Lake revisions. `verification/source.json` identifies the mathematical snapshot, and `verification/lean-sources.json` lists byte and executable-token contracts for all 383 Lean files. The 379 production modules are reachable from `CBetaE.lean`. The three Comparator modules are explicit separate Lake targets, and `verification/Check.lean` is the exact-type and axiom probe.

## Historical completed verification

| Check | Completed result and scope |
| --- | --- |
| Project build, 3 December 2026 | All 7,140 jobs passed. The preceding focused build and this build covered all 379 production modules. No production warning or proof placeholder was reported. |
| Production axiom audit | 1,247 declaration reports used only `propext`, `Classical.choice`, and `Quot.sound`, including axiom-free declarations. |
| Exact-type consumption | The public probe's 76 axiom reports passed with the standard axioms. It elaborated the weighted probability measure, expectation identity, period-one integral and printed scaling. |
| Kernel replay | Serial replay of 18 principal modules passed. A parallel attempt exited with status 139 and a fresh-environment replay timed out at 180 seconds. Those two attempts are incomplete. |
| Sandboxed Comparator, 5 December 2026 | All 17 statements agreed with their solutions and referenced definitions, and the permitted-axiom check passed. Lean's default kernel and the independent Nanoda implementation both accepted the solution export. Overall verifier exit status was 0. |
| Comparator builds | Challenge 6,282 jobs, Solution 7,122 jobs, then ordinary project build 7,140 jobs. Exactly 17 intentional challenge-hole warnings. |
| Separate solution axiom probe | All 17 transitive closures passed with only the three configured standard axioms. |

The successful Comparator run used the pinned compiler's actual `lake comparator` and exporter, with real Bubblewrap nested in a non-root networkless Linux container. It checked the solution proofs, including the trusted project import closure described in `VERIFICATION.md`. Earlier setup/elaboration attempts returned status 1. One complete export attempt was rejected for separately generated arithmetic witnesses in dependent signatures. The final modules share those witnesses and passed. See `verification/evidence/unsuccessful-checks.json`.

## Evidence binding and lightweight checks

All 383 Lean files, comprising the production library, Comparator modules and exact-type probe, have executable token streams matching the historical inputs. The comparison uses a lexer that handles nested comments and Lean literals. The Comparator source modules moved to `comparators/`, with their module names and configurations retained. The only Lake change adjusts those source-directory paths. Mathematical definitions, statements, namespaces and proofs are preserved.

The following lightweight checks completed for this package: exact file inventory and SHA-256 checks, lexical source preservation, project-local import completeness, exact public dependency pins, 17 challenge signature contracts and isolated challenge holes, local Markdown links, shell syntax, Python syntax, and content consistency. The source distribution has no companion-project dependency, bundled toolchain/cache artifacts or GitHub Actions workflow.

The lightweight checks establish content preservation. Historical Comparator and kernel acceptance applies to token-equivalent inputs and the original configuration locations. The fresh build below separately verifies compilation and the exact-type probe for the packaged source; it does not rerun Comparator or independent kernel/export replay.

## Evidence copies

`verification/evidence/comparator.txt` excerpts the historical accepted run. Source-revision and machine-path lines were removed, and displayed package locations were changed to the public layout. Its acceptance lines and exit status were retained. The 17-solution axiom output is copied in full. `production-axioms.txt` contains only the 1,247 mathematical axiom-report records. `kernel-replay.txt` contains the serial principal-module results. `clean-build.txt` contains the historical final project build log. Earlier replay failures and timeouts are preserved as exit statuses, with no successful verdict attributed to them.

`archival-hashes.json` identifies the original and copied evidence bytes and the excerpting performed. `source-binding.json` records the executable-content comparison and original checker-input hashes in the public path layout. Full original records are retained separately. Reproduction scripts validate this package directly and require no original repository or earlier workspace.

## Fresh-checkout Cloud build, 10 December 2026

Tested source commit: `91ff68ada08f2a7b4f44dc7539708483fd2cf895`. A fresh clone of this commit contained exactly the 419 source-distribution files and no project build artifacts. All 379 production modules were compiled from source. Public dependencies were fetched at the nine revisions in `lake-manifest.json`, and their standard Mathlib cache was restored into isolated directories. No companion checkout or previous project build output was used.

The environment was x86_64 Linux (kernel 6.18.64, glibc 2.41), Python 3.12.14 and Lean v4.36.0-rc1, compiler commit `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`. Commands ran with affinity restricted to three CPUs and `LEAN_NUM_THREADS=3`.

| Command | Result |
| --- | --- |
| `lake exe cache get` | Exit 0; pinned public dependency cache restored. |
| `lake build` | Exit 0; complete production library built freshly. |
| `python3 -B verification/check.py` | Exit 0; 419-file inventory, 383 Lean contracts, 17 challenge signatures, public dependency/import closure and documentation links passed. |
| `bash scripts/verify.sh` | Exit 0; ordinary build, exact-type probe and standard-axiom check passed. The probe produced 76 axiom reports. |

[Build record](verification/evidence/cloud-build-20261210.json), [console evidence](verification/evidence/cloud-build-20261210.txt) and [exact-type axiom reports](verification/evidence/cloud-axioms-20261210.txt) identify commands, exit statuses, dependency revisions and evidence hashes. The full dependency transfer log is represented by its hash and exit status. The earlier evidence files are unchanged.

This establishes compilation and the stated interface/axiom checks for the tested source commit. It is not a new paper-statement audit, Comparator run or independent kernel/export replay. Subsequent changes affect only this report, evidence and the file-hash inventory; the mathematical source and build inputs are unchanged. The final inventory includes the three additional evidence files.
