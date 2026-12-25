# How results are checked

A result is listed in this repository only when three things hold: the checker prints
`ACCEPTED` for it, a review has compared its Lean statement with the source, and a
search for earlier solutions has been made and recorded. This page is about the first.

**One kind of result is listed without the first:** a result proved on paper only. The
checker never sees it, and nothing on this page applies to it. Its `result.json` says
`"machine_checked": false`, it never has a row among the results checked in Lean, and its
page says what stands in for the machine check (a line-by-line review and programs
that test small cases) and that this is weaker. See
[adding-a-result.md](adding-a-result.md). A result proved on paper may have one part
of its proof stated and proved in Lean (its `result.json` then has `"lean_part"`); the
checker sees that part only, this page applies to that part only, and the rest of the
proof is not machine-checked.

## What is pinned

| What | Version | Where it is pinned |
|---|---|---|
| Lean | 4.36.0 (commit `611c117bfaf7`) | `lean-toolchain`, and again inside `tools/check_lean.sh` |
| Mathlib | tag `v4.36.0` (commit `fc4f59e577fe`) | `lakefile.toml`, `lake-manifest.json`, and again inside `tools/check_lean.sh` |
| Mathlib's own dependencies | whatever that Mathlib commit pins | `lake-manifest.json` |

The checker does not trust the three project files. It carries its own copy of the two
commits and refuses to run if the installed tools differ, or if any package's source
files were edited.

## The files of a result

```
conjectures/<folder>/Statement.lean    defines  def Claim : Prop := ...
conjectures/<folder>/Proof.lean        proves   theorem result : Claim
conjectures/<folder>/<Name>.lean       optional helper files that Proof.lean imports
```

`Statement.lean` imports nothing from this repository, only Mathlib, so the statement
can be read on its own.

## What the checker does

`tools/check_lean.sh <folder>`:

1. Checks that Lean and Mathlib are the pinned ones, with unmodified sources.
2. Copies only this result's `.lean` files to a scratch directory, so that a proof
   cannot lean on another folder's files or on stale build output.
3. Refuses text that has no business in these files: `sorry`, `admit`, `native_decide`,
   declared axioms, and a list of commands that could run code at compile time. This
   scan is crude on purpose; it also fires inside comments.
4. Compiles `Statement.lean`, then `Proof.lean` and its helpers.
5. Writes its own file stating `theorem checker_generated_check : Claim := result`,
   compiles it, prints its axioms, and accepts only `propext`, `Classical.choice` and
   `Quot.sound`.
6. Loads the compiled files as data, without running any of their code, and checks
   that `Claim` is a plain definition of type `Prop` in this result's `Statement.lean`,
   that `result` is a theorem whose statement is literally `Claim`, that the axioms
   found by walking the proof terms are the allowed ones, and that `Statement.lean`
   declares no axiom and nothing opaque, partial or unsafe.
7. Replays every declaration of the result's files through the Lean kernel in a fresh
   process.

The header of [`tools/check_lean.sh`](../tools/check_lean.sh) describes each step and
its limits in full. [`tests/test_lean_checker.sh`](../tests/test_lean_checker.sh) is a
set of deliberately dishonest proof files that the checker must reject; run it with
`make test-lean` (about five minutes).

## Reading the output

```
ACCEPTED  slug=<folder>  result : Claim  (Claim as defined in conjectures/<folder>/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: <16 hex digits>   proof sha256: <16 hex digits>   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: <16 hex digits> (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

- **`statement sha256`, `proof sha256`**: the first 16 hex digits of the SHA-256 of
  `Statement.lean` and `Proof.lean`. They tie the output to exact files:
  `sha256sum conjectures/<folder>/Statement.lean` should begin with the same digits.
- **`checker`**: the same for `tools/check_lean.sh` itself. "(same as main)" records
  that the checker was byte-identical to the one on the main branch of the repository
  the work was done in, so a working branch could not have altered its own judge.
- **`sandbox: on`**: the proof files were compiled as an unprivileged user with no
  network and a read-only filesystem. This happens only on Linux when run as root;
  elsewhere the line says `sandbox: off`, and the result is the same.
- **`REVIEW.md`**: the working name of the review record. This repository does not
  carry those records in full; what each review concluded, and the reading choices it
  examined, are on the result's page under "What is proved" and "Is it new?".

The blocks quoted on the result pages were produced in the private repository this work
was done in, before the files were copied here unchanged. Running the checker here
should reproduce them, apart from `sandbox` and the "(same as main)" note.

## What `ACCEPTED` does not mean

- It does not mean the Lean statement is a faithful reading of the source. That is a
  human-style judgement. Each result's page lists the reading choices so that anyone
  can disagree with them.
- It does not mean the result is new.
- It trusts Lean's kernel, the pinned Mathlib as compiled on the machine, and the
  three standard axioms, as almost all Lean mathematics does. The second checker below
  removes the first two of these.

## A second checker, not Lean's own

`scripts/second_checker.sh <folder>` hands the same proof to
[nanoda](https://github.com/ammkrn/nanoda_lib), a separate proof checker written in Rust
by other people, which shares no code with Lean's kernel. It re-checks `result` together
with every definition and theorem it uses, those of Mathlib included, allows only the same
three axioms, and confirms that the statement of `result` is `Claim`. A mistake in Lean's
kernel or in the compiled Mathlib would have to be repeated in nanoda to go unnoticed.

**What it gave.** On 22 December 2026 nanoda 0.4.17 accepted the `result` of the 41 pages
there were at the time. The pages added later that day were checked by it on GitHub, except for the four-table proof. For each
of the 41 it re-checked between about 4,500 and 54,000 definitions and theorems, in most cases within
a few seconds; the three-table proof, which holds large finite computations, took six and a half
minutes. For the result that is only partly in Lean, this covers the part that is.

On GitHub it runs whenever a proof is added or changed, after the main checker. There are six exceptions,
all added later and with a lot of data: [the four-table proof](../conjectures/oberwolfach_many/), about
678,000 lines, for which the main checker alone needs about seven hours, [the proof on Meir and Moser's squares](../conjectures/meir_moser_squares/), 82 MB, [the proof on two cycles that share up to six vertices](../conjectures/winter_cycles_six/), nearly three hours, [the proof of Pósa's conjecture](../conjectures/posa_square_cycle/), 62 MB, [the proof on Heawood's empire problem](../conjectures/heawood_empire/), 8 MB of tables, and [the proof on endless chess](../conjectures/infinite_chess_undecidable/), 47 MB.
That is more than the time limit of the check on GitHub, so the main checker was run by hand, its output is on the
result's page, and GitHub only compiles the proof. nanoda has not been run on these six.

## A note on comments in the Lean files

The Lean files are byte-for-byte the files that were checked, comments included, so
that the fingerprints match. Their comments were written while the work was in
progress. A few refer to working notes that are not in this repository (`source.md`,
`REVIEW.md`). The comments are not part of what Lean checks. In the same way, the checker's own comments call it "the lane A
checker", its name in the repository the work was done in.

## Running it

```bash
./setup.sh
export PATH="$HOME/.elan/bin:$PATH"
tools/check_lean.sh <folder>
```

`./setup.sh` installs `elan`, the Lean toolchain (about 3 GB) and Mathlib with its
prebuilt cache (about 7 GB). On a 4-core machine it takes a few minutes; a check then
takes from about half a minute to about 25 minutes, depending on the result. The three-table proof takes
about 50 minutes, the proof on two cycles nearly three hours, the four-table proof about seven hours and the proof on Meir and Moser's squares several hours (54 minutes with four files at a time). If you
already have Lean, `lake exe cache get && lake build` builds every result without the checker.
