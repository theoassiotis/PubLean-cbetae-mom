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

The following lightweight checks completed for this package: exact file inventory and SHA-256 checks, lexical source preservation, project-local import completeness, exact public dependency pins, 17 challenge signature contracts and isolated challenge holes, local Markdown links, shell syntax, Python syntax, and content consistency. The package has no companion-project dependency, Git history, toolchain/cache artifacts or GitHub Actions workflow.

The lightweight checks establish content preservation. No fresh clean build, Comparator, standalone export or kernel replay has been run on this relocated snapshot. Historical acceptance applies to the token-equivalent inputs and original configuration locations; it is not a fresh compiler or kernel result for this packaged snapshot.

## Evidence copies

`verification/evidence/comparator.txt` excerpts the historical accepted run. Source-revision and machine-path lines were removed, and displayed package locations were changed to the public layout. Its acceptance lines and exit status were retained. The 17-solution axiom output is copied in full. `production-axioms.txt` contains only the 1,247 mathematical axiom-report records. `kernel-replay.txt` contains the serial principal-module results. `clean-build.txt` contains the historical final project build log. Earlier replay failures and timeouts are preserved as exit statuses, with no successful verdict attributed to them.

`archival-hashes.json` identifies the original and copied evidence bytes and the excerpting performed. `source-binding.json` records the executable-content comparison and original checker-input hashes in the public path layout. Full original records are retained separately. Reproduction scripts validate this package directly and require no original repository or earlier workspace.
