# Adding a result

Every result is one folder under `conjectures/`. The front page is generated from the
folders, so adding a result never means editing a table by hand.

## The folder

```
conjectures/<folder>/
  README.md         the result's page (sections below)
  result.json       the data behind its row on the front page
  Statement.lean    def Claim : Prop := ...
  Proof.lean        theorem result : Claim
  <Name>.lean       optional helpers imported by Proof.lean
  ...               optional: a proof on paper, scripts that test the claim numerically
```

`<folder>` is lowercase with underscores and is also the Lean module name, so it must
start with a letter and contain only letters, digits and underscores.

## `result.json`

```json
{
  "slug": "<folder>",
  "title": "A short title",
  "kind": "full | partial | known",
  "outcome": "Proved | Disproved | ...",
  "summary": "One sentence saying what is established.",
  "source": "Authors, \"Title\", arXiv:XXXX.XXXXX (date), Conjecture N.",
  "url": "https://arxiv.org/abs/XXXX.XXXXX",
  "label": "lean",
  "checked": "YYYY-MM-DD",
  "rank": 12,
  "new": "fairly sure | less sure | partly anticipated | no",
  "doubt": "only if there is a stated reason for doubt about being first: one short sentence",
  "first_by": "only for kind \"known\": who had it first, and when"
}
```

- `kind`: `full` settles the statement as its source prints it. `partial` settles part
  of a question that stays open. `known` means someone else had it first.
- `rank` orders the front page, most significant first. Renumber when a new result
  belongs above existing ones.
- `new` is the grade shown on the result's own page ([prior-art.md](prior-art.md)). The
  front page does not show it. It shows `doubt`, when there is one, under the result,
  marked ⚠. Leave `doubt` out when the searches found nothing and there is no stated
  reason for doubt; a known result has `first_by` instead.

## A result proved on paper only

Use Lean whenever the mathematics allows it. A result may be listed without a Lean
proof only when Mathlib does not reach its objects and formalising them would cost far
more than the result is worth. A result may also be listed as proved on paper while its
Lean version is still in progress, and its page says so. In both cases:

- `result.json` has `"label": "written"` and `"machine_checked": false`. The index
  script lists such a result in a table of its own, "Proved on paper, not
  machine-checked", and never counts it among the results checked in Lean.
- The folder holds `PROOF.md`, a complete proof, in place of `Statement.lean` and
  `Proof.lean`. It must not hold those two files.
- `PROOF.md` lists every statement it takes from the literature, and says for each
  whether it is refereed.
- The folder holds programs that test the statement and the steps of the proof on small
  cases, wherever that is possible, with their outputs.
- On the page, the section "Machine check" is replaced by "How it was checked". It
  starts by saying that there is no machine check, and why.
- If the result settles conjectures of two papers, the second goes in an optional
  `"more_sources"` list of `{"source": ..., "url": ...}`.

Before it is merged, step 1 below is replaced by this: a session that did not write
the proof has read it line by line trying to break it, has compared each theorem with
its source, hypotheses and all, and has rerun the programs or written its own.

### A proof on paper with one part checked in Lean

Sometimes one part of a written proof can be stated and proved in Lean on its own,
while the rest cannot. The result is still a result proved on paper, and the rules
above all apply, with these differences:

- `result.json` has `"machine_checked": false`, `"label": "lean-partial"` and
  `"lean_part"`: one sentence saying which part of the proof the checker accepts.
- The folder holds `Statement.lean` and `Proof.lean` for that part, besides
  `PROOF.md`. `Claim` states the part, not the result, and `Statement.lean` says so.
- The index script lists the result in the table "Partly machine-checked" (the
  heading that table takes when a result in it has a part in Lean), never among the
  results checked in Lean, and ends the text of its
  row with "Checked in Lean: only" followed by `lean_part`.
- On the page, "How it was checked" starts by saying that the proof as a whole is not
  machine-checked, and why; then it says what the Lean part covers and what it does not,
  and quotes the checker's output unchanged. `PROOF.md` says the same in its header.
- Before it is merged, step 1 below applies to the Lean part as well, and the review
  has checked that `Claim` says what the written proof needs from it.

## The page (`README.md`)

Use the same sections as the existing pages, in the same order:

1. Title, a one-line status, a line of links that starts with `**Read:**` (idea of the
   proof, written proof if there is a `PROOF.md`, Lean statement, Lean proof), and the
   summary table.
2. **Overview**: what the question is and what was established, for a reader who
   is not a specialist. For a partial result, say plainly what is not proved.
3. **The statement as printed**: the reference, and the conjecture quoted exactly.
   Quote the statement only; describe the definitions in your own words.
4. **What is proved**: what `Claim` says, and every choice made in reading the
   source.
5. **Idea of the proof**: enough for a mathematician to see why it is true.
6. **Machine check**: the checker's output, pasted unchanged.
7. **Is it new?** (or **Who had it first**): the grade, the reasons, and anything that
   could not be searched.
8. **Files**.

## Before it is merged

1. `tools/check_lean.sh <folder>` prints `ACCEPTED`, and the page quotes that output.
2. A review by someone, or some session, that did not write the proof has compared
   `Statement.lean` with the source and searched for earlier solutions
   ([prior-art.md](prior-art.md) says where).
3. `python3 scripts/build_index.py` has been run, so the front page includes the new
   row. The automatic check fails if it has not.
   A second automatic check runs the checker on every result whose Lean files changed
   in the pull request; it must be green before merging.
4. A line is added to [HISTORY.md](../HISTORY.md).

## Changing or withdrawing a result

Nothing is deleted. If a result is found to be wrong, its page says so at the top, its
`kind` and `outcome` are changed to say what still stands, and HISTORY.md records what
happened and who found the problem. If earlier work turns up, the result becomes
`known` and `first_by` credits it.
