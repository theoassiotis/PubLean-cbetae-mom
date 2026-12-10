# Reproducing verification

Use the toolchain in `lean-toolchain` and the public revisions in `lake-manifest.json`. On a fresh machine run `lake exe cache get` to restore pinned Mathlib dependencies and cached public artifacts.

```sh
python3 verification/check.py
bash scripts/verify.sh
```

The Python command is lightweight. It checks file hashes, executable Lean contracts, imports, 17 exact challenge signatures, dependency pins, and the isolation of challenge placeholders. `scripts/verify.sh` also runs the ordinary `lake build`, elaborates `verification/Check.lean`, and checks its transitive axiom output. Those Lean commands perform compilation and are separate from the lightweight inventory check.

For actual Comparator checking on Linux with working unprivileged user namespaces:

```sh
bash scripts/verify-comparator.sh
```

The script uses `comparators/comparator-nanoda.json`, builds and exports the challenge and solution inside the real Bubblewrap sandbox, compares statements and the definitions that determine their meaning, checks the standard axiom allowlist, and checks the solution export with Lean and Nanoda. It then runs the ordinary project build and exact-type/axiom probe. `comparators/comparator.json` provides a Lean-only checker configuration for diagnosis.

When the outer Linux environment restricts user namespaces, use the Docker runner with the actual pinned toolchain's `bin` directory on PATH:

```sh
docker build -t cbetae-comparator-linux:local - < comparators/Dockerfile
bash comparators/run-linux.sh
```

The container runs with the caller's non-root UID, no outer network, read-only source and toolchain mounts, and a writable project-local `.lake`. It permits the nested namespace and proc operations needed by Bubblewrap. Its CPU affinity uses at most four available cores. Restore dependencies before using this networkless runner.

`Challenge` imports the small `ComparatorDefinitions` module. Its reviewed transitive project imports include normalized angles, actual moments, branching evaluation, and the continuous coefficient. This closure also exposes the earlier Lemmas 2.6/2.7 proofs and conditional Proposition 2.8 through the existing definition imports. The checks verify existing proofs against explicit mathematical targets with those fixed definitions. No definition holes are permitted. Only `comparators/Challenge.lean` has the 17 intentional theorem placeholders. The solution module and the production library have none.

The accepted foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. Explicit mathematical conditions such as positive parameters, interlacing and finiteness are visible in each theorem type. Earlier conditional declarations with an `hM` premise remain in the library; the configured targets use unconditional proofs.

See `VERIFICATION_REPORT.md` for the scope of completed historical checks, lightweight checks, and the binding of existing evidence to these sources. No automation workflow is included.
