# A test of the Lean statement

[`statement_review.lean.txt`](statement_review.lean.txt) was written by the session that compared [`Statement.lean`](../Statement.lean) with the source. It is not part of the proof, and it ends in `.txt` so that the main build leaves it out. It proves that `Claim` is equivalent to

- the same sentence about sets of points: closed squares inside the closed rectangle, with disjoint interiors (`as_sets`);
- `meir_moser_square_packing` as proposed for formal-conjectures (`theirs`).

To run it from the main folder, after `./setup.sh`:

```bash
lake build conjectures.meir_moser_squares.Statement
cp conjectures/meir_moser_squares/checkers/statement_review.lean.txt /tmp/t.lean
lake env lean /tmp/t.lean
```

No error means that Lean accepts the file. It prints the axioms used: `propext`, `Classical.choice` and `Quot.sound`.

The definitions from `AxisAlignedRect` to `IsAxisAlignedPacking` and the right side of `theirs` are those of [google-deepmind/formal-conjectures, pull request 11254](https://github.com/google-deepmind/formal-conjectures/pull/11254) (Apache License 2.0).
