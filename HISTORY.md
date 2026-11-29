# History

What was added, corrected or reclassified, newest first. Nothing is removed from this
file.

## 2026-11-29

- **Tilted R-polynomials in type A** (Conjecture 6.23 of Gao, Gao and Gao, and
  Conjecture 4.15 of He and Yu): proved on paper, reviewed twice by separate sessions,
  and listed as a full resolution of both conjectures.
  - **This is the first result here without a Lean proof.** No machine has checked it.
    It has a table of its own on the front page and is not counted among the results
    checked in Lean. The front page, the guides in `docs/` and the index script were
    changed to allow this one kind of exception and to keep it marked.
  - It rests on theorems of the two source preprints, which are not refereed. They
    were tested by computer on small cases. The first review did not read their
    proofs. The second review read the proofs behind the statements taken from Gao,
    Gao and Gao and raised no objection; it did not check the classical facts those
    proofs start from.
  - Correction during the second review: two numbers under which the proof cited the
    paper of Gao, Gao and Gao were wrong (Definition 2.20 for 2.16, Lemma 2.16 for
    2.12), and the first review had passed them. They were corrected before the page
    was published. No statement and no step of the proof changed.
  - Searched for earlier solutions five times on the day it was added; nothing found.
- **Flag layered families of triples**: accepted by the checker and reviewed. Listed as
  a partial result, and it is a follow-up to someone else's disproof. The conjecture of
  Benedetti and Menara (arXiv:2611.08071, Conjecture 7.1) was disproved earlier the same
  evening by the GitHub user `rterzini` (pull request 112799 of
  `lefttosolve2/open-math-agents`), with one family of triples. The result here says how
  far the conjecture fails: for triples, by a factor that comes arbitrarily close to 2.
  - This is the first page that also has statements proved on paper only, next to the
    machine-checked one. The page says which is which.
  - Correction during review: the first write-up also claimed an upper bound (at most
    2m − 4 layers for triples) as new. That was wrong. The review found Salem
    Levinstein's note of 25 November 2026 (`s66lem/conjectures`, Zenodo record
    24536099), which already has the stronger 2m − 5. The claim was removed, and the
    bound is credited to him.
  - The eleven known results each moved down one place in the order.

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
