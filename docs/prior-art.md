# What "new" means here, and what was searched

A result is called new when a search for an earlier solution found nothing. That is a
statement about the search, not a proof that nobody did it before.

In the [catalogue](../CONTENTS.md) there is no "New?" column. A result in the tables of full resolutions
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

Every result was searched before it was released, on the day its page names. The results
listed as new were searched again on 2, 4 and 5 December 2026 (those released by then) and
all of them on 22 December 2026. Together, these searches covered:

- **arXiv**: later versions of the source paper, its journal reference if any, and
  searches by the mathematical objects involved and by the authors.
- **Citation indexes** (from 2 December 2026): every work that cites the source paper,
  through OpenAlex, which also indexes Zenodo records; and, for questions with older
  literature, every work that cites the classic papers on the subject. Also Crossref and
  zbMATH Open.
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
- **Google Scholar** (on 5 December 2026, for the results listed as new on that day; for later results, where
  their page says so): every
  work that Scholar lists as citing the source paper.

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

The [known results](../CONTENTS.md#known-results) are those that someone else had first. Most
were found before they were published here, usually in a public collection of machine-found
proofs or a preprint on Zenodo rather than in a paper. Seven were published here as new, or as
new in part, and moved later:

| Result | How the earlier work was found | Why it was missed |
|---|---|---|
| [Stable consecutive patterns](../conjectures/stable_consecutive_pattern_nonmonotone/) | Search of 2 December 2026 | A Zenodo record, not on arXiv; no citation index had been searched before |
| [Positively expansive maps](../conjectures/expansive_restriction_torsion/) | Search of 2 December 2026 | The same theorem in a dual form, under other words |
| [Ku's Conjecture 5.4](../conjectures/ku_kinarow_conj54/) | Search of 4 December 2026 | A GitHub repository made fifteen hours before the proof here |
| [Cycle formula](../conjectures/cycle_consistency_probability/) | No search: it became known here in December 2026 | The earlier proof (October 2026) was not public |
| [Erdős problem 579, density 1/36](../conjectures/erdos_579_density/) | Search of 22 December 2026 | Published on GitHub three hours before the page here |
| [Quasigroup of order 18](../conjectures/cgmn_recursive_mds_q18/) | Search of 22 December 2026 | A preprint and tables on GitHub only |
| [White's conjecture](../conjectures/white_genus/) | A web search on 22 December 2026, made when its Lean statement was checked | Announced in two conference abstracts and never published, as far as we found. A paper that mentions it had been on our list of citing papers and was not opened |

So a result listed as new can still turn out not to be. [HISTORY.md](../HISTORY.md) has the
record.

If you know of earlier work on anything listed as new, please
[open an issue](https://github.com/marcosmartinsalvador/conjecture-proofs/issues); the
result will be moved to the known results and credited.
