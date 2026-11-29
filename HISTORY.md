# History

What was added, corrected or reclassified, newest first. Nothing is removed from this
file.

## 2026-11-29

- **The unfair 0-1 polynomial conjecture, a small case**: accepted by the checker on 27
  November and reviewed. Listed as a partial result; the conjecture stays open. The
  case: the two factors together have at most four coefficients other than 0 and 1.
  - Graded "less sure" to be new: the MathOverflow page of the problem could not be
    read, and the first steps of the proof were already in a paper of 10 November 2026.
  - The search for earlier work was made on 27 November and repeated on 29 November.
    Between the two, another public project (Left to Solve) published machine-checked
    proofs of other small cases of the same conjecture; none of them is this case.

## 2026-11-27

- **Final check before release.** Every result called new was searched again for
  earlier solutions. One change:
  - **The divisor sum over shifted squares** moved from new to known. Qianghao Wu
    published a Lean proof of a stronger statement on the morning of 27 November 2026
    (`KenWuqianghao/kenwu-lab`, Zenodo DOI 10.5281/zenodo.24580854). The proof here had
    been checked about fourteen hours earlier and was found independently, but it was
    not public, so theirs is the first published proof.
  - The other nine full results and the partial result kept their grades.
- **Kourovka problem 20.52, the odd half**: accepted by the checker and reviewed. Listed
  as a partial result; the problem stays open.
  - Correction during review: the first working note said the problem had no
    literature. That was wrong. The review found the 2013 paper the question comes from
    (Buckley and MacHale), which already has every m below 512. The paper was then read
    in full, and the result was graded "fairly sure" to be new for the infinite family.
- **Stable consecutive patterns**: reviewed. Graded "less sure" to be new, for the two
  reasons given on its page.
- This repository was assembled from the private working repository. The Lean files
  were copied unchanged.
- **Comments tidied in two results** (the Δ-primitive result and the ultra-Euclidean
  ring result): out-of-date comments in their Lean files were rewritten. No statement
  and no proof changed; with comments removed the files are identical to before. Both
  were re-checked, and their pages show the new fingerprints.

## 2026-11-26

- Twenty results accepted by the checker over 25 and 26 November.
- **Reclassified as known, after review:** nine of them had been done before, in public
  collections of machine-found proofs or in earlier papers. They are kept as known
  results and credited to whoever was first.
- **Re-check against other collections of machine-found proofs.** Every result still
  called new was searched again in the places listed in
  [docs/prior-art.md](docs/prior-art.md). Two changes:
  - **Dimitrov's Conjecture 7** moved from new to known: another group's public record
    says it was proved and checked there twelve days earlier.
  - **Dimitrov's Conjecture 2** stays new but dropped to "less sure".

## 2026-11-25

- **Dimitrov's Conjecture 1** accepted by the checker: the first result, used to set up
  the checking process. It was later found to have a public Lean proof from
  September 2026 and is listed as known.
