# What "new" means here, and what was searched

A result is called new when a search for an earlier solution found nothing. That is a
statement about the search, not a proof that nobody did it before.

On the front page there is no "New?" column. A result in the tables of full resolutions
and partial results was searched and nothing earlier was found, unless it carries a
short note marked ⚠, which says what the doubt is. Results that someone else had first
are in the table of known results, with credit. Each result's own page gives a grade:

- **Fairly sure**: the searches below found nothing.
- **Less sure**: they found nothing, but there is a stated reason for doubt.
- **Partly anticipated**: the statement as a whole was found nowhere, but part of it
  was published first. The page says which part and whose.
- **No**: somebody else had it first. The page says who, and the result is listed as
  known.

## What was searched

Every result was searched before it was released: those released on 27 November 2026
on 26 or 27 November and again in a final check that evening; later ones on the day
they were added, as their pages say. **All of them were searched again on
2 December 2026**, and the public collections of machine-found proofs again, more
widely, on 4 December 2026. Together, these searches covered:

- **arXiv**: later versions of the source paper, its journal reference if any, and
  searches by the mathematical objects involved and by the authors.
- **Citation indexes** (from 2 December 2026): every work that cites the source paper,
  through OpenAlex, which also indexes Zenodo records; and, for questions with older
  literature, every work that cites the classic papers on the subject. Also Crossref and
  zbMATH Open. On 5 December 2026 every result listed as new was searched again in
  zbMATH Open and OpenAlex, and nothing earlier was found.
- **Preprints outside arXiv**: Zenodo (by title, subject and arXiv number), the full
  aiXiv corpus, `hexagonmath.org`, and notes of research groups that publish
  machine-found results on their own sites (for example IRSI).
- **Public collections of machine-found proofs**, by arXiv number, author names and
  subject: `PrincipiaMathOrg/math-solutions`, `1337isnot1337/solved-conjectures`
  (including its work-in-progress branch), `openai/math`,
  `the-omega-institute/trureturing` (issues and pull requests as well as code),
  `senamakel/conjectures-lean`, `pro20541/dimitrov-conjectures-lean`,
  `ArtificialZeng/AI-Has-Taste`, `kolinhuang0427/open-math-results`, `JUrban/kour1`,
  `TRBF/kogaion`, `s66lem/conjectures`, `andyst-dev/conjecture-hunting`,
  `facebookresearch/atlas-lean`, and others found along the way.
- **All public GitHub issues, pull requests, code and commits**, by arXiv number, by
  the authors' surnames and by the terms of the statement.
- **Registries of results**: `palomar-registry.org`, `isitsolved.com` and Left to Solve
  (its GitHub repository, `lefttosolve2/open-math-agents`, every pull request on the
  source paper).
- **MathOverflow and Mathematics Stack Exchange**, **Mathlib**, and a general web
  search.
- **Google Scholar** (on 5 December 2026): for each result listed as new, every work
  that Scholar lists as citing the source paper. Nothing was found that the pages did
  not already credit.

Results on problems from an established list had a further search of their own,
described on their page.

## What could not be searched

- MathSciNet does not open from the machines used here. zbMATH is searched through its
  open interface, where the text of some reviews is hidden by licence. A paper that no
  open index lists can be missed.
- Older printed literature was searched through the works that cite it, not read in
  full. Where a paper that might matter could not be read, the result's page names it.
- A search finds only what is public and indexed, up to the moment it was run.
  Several groups work on conjectures of this kind with AI, and a proof that exists but
  has not been published cannot be found.

## What the searches changed

Sixteen of the forty-one results here turned out to have been done before, or were
published by someone else before this repository was public, mostly in public
collections of machine-found proofs and in preprints on Zenodo rather than in papers.
Two of those were found only in the search of 2 December 2026, which was the first to
use a citation index, and one more in the wider search of 4 December 2026. The fifteenth, the
[cycle formula](../conjectures/cycle_consistency_probability/), was not found by any search:
it became known in December 2026 that the corrected formula had been proved earlier, in
October 2026, a month before the proof here. The sixteenth, the
[bound on Erdős problem 579](../conjectures/erdos_579_density/), was published by someone else
three hours before the page here, and the search made that evening missed it. Those are
the "known results" on the front page. See
[HISTORY.md](../HISTORY.md) for the record.

If you know of earlier work on anything listed as new, please
[open an issue](https://github.com/marcosmartinsalvador/conjecture-proofs/issues); the
result will be moved to the known results and credited.
