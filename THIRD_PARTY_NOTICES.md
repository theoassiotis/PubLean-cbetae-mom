# Third-party source notices

The Lean mathematical source is distributed under Apache License 2.0. Original copyright and Apache licence headers are retained in the source files. Some documentation comments have been edited for this distribution; executable mathematical content is preserved.

No companion-project code or manuscript text is bundled. Mathlib and its public transitive dependencies are resolved at the pinned commits. Their upstream licences and required notices remain in those dependency checkouts. See `DEPENDENCIES.md` and `verification/source.json`.

The standalone lexical utility in `verification/lean_lex.py` follows the corresponding utility in the Ehrhart verification package. It is distributed here under Apache License 2.0. It handles nested Lean comments and literals to calculate executable token contracts.
