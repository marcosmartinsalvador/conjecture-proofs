# Notice for the files `Oma*.lean`

The six files `OmaChain.lean`, `OmaTree.lean`, `OmaSmith.lean`, `OmaRank.lean`, `OmaCount.lean`
and `OmaOliver.lean` are a copy of parts 1 to 6 and 8 to 10 of
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
https://github.com/lefttosolve2/open-math-agents (Left to Solve), licensed under the Apache License,
Version 2.0 (`OLIVER_LICENSE.txt` in this folder). In that file, parts 1 to 7 are credited to
@IvanWest33 and parts 8 to 11 to @Semyazi. The copy was taken on 24 December 2026, with the owner's
permission to reuse it with credit.

What we changed: the file was cut into six files at its part boundaries (parts 7 and 11 are not
used and not copied); each file opens the namespace `OMA.Ev6` again; the line opening the namespace
of their problem statement was dropped; one word of a comment was replaced; one lemma name was
changed for our Mathlib; and three tactic lines at the end of `oliver_eq` were adapted to our
Mathlib. Each file says which of these apply to it. `OliverAb.lean` is ours: it derives the form of
Oliver's theorem that our proof uses from their lemma `OMA.Ev6.oliver_eq`.

The NOTICE file of that repository reads, in full:

```
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Licensing of this repository
----------------------------
- Source code of the site, the desk and the tools, and every Lean file in proofs/,
  reductions/ and statements/: Apache License 2.0 (see LICENSE). Each Lean proof
  remains credited to the GitHub account named in its header.
- Problem texts and metadata in data/ and content/ that are taken from the OEIS,
  MathOverflow or Mathematics Stack Exchange: Creative Commons Attribution-ShareAlike
  4.0 International (CC BY-SA 4.0), the licence of those sources. Each problem keeps a
  link to its source page.
- Formal statements imported from google-deepmind/formal-conjectures: Apache License 2.0,
  Copyright The Formal Conjectures Authors.
- Problem descriptions from erdosproblems.com, the Open Problem Garden, arXiv papers and
  other sources remain the property of their authors; this repository quotes them with a
  link to the source.
- app/fonts/cert/serif.ttf (cut from Newsreader) and app/fonts/cert/sans.ttf, sansbold.ttf (cut from Inter): SIL Open Font
  License 1.1, app/fonts/cert/LICENSE-OFL.txt.
- app/fonts/cert/math.ttf (Greek and mathematical signs of the PDF certificate) is cut from DejaVu Serif and DejaVu Sans:
  app/fonts/cert/LICENSE-DejaVu.txt.
- Sponsor names and logos in public/sponsor-logos/ are trademarks of their owners and are
  not covered by these licences.

Earlier contributions
---------------------
Proofs and other files merged before 29 November 2026 were submitted without an explicit licence line. They are
published here under the same terms as above; any author who disagrees can ask for their file to be removed by
opening an issue.
```
