import conjectures.white_genus.BaseList

/-!
# The base lists for `M = 8, 16, 24, 32` (explicit lists)

* `M = 8`: `P = 0, 1, 3, 7, 4, 2, 6, 5` (one of the 64 lists found by exhaustive search).
* `M = 16, 24, 32`: the list of `C2F0.lean` (its table of runs is valid for `q ≥ 2`; only the
  closed forms of `μ` and of the orbit need `q ≥ 5`):
  - `M = 16`: `fam0(16)`, `M = 24`: `fam0(24)`, `M = 32`: `fam0(32)` of
    `/tmp/c2search/fam.py`.

`μ i` is the position whose step is the opposite of the step at `i` (for the step `M / 2`:
the other position with that step). `ZMod (k + 1)` is `Fin (k + 1)` by definition, so the
maps can be given as tables and every field checked by `decide` (for `reach`, give the
number of steps as a table too).
-/

namespace WhiteGenus

private def c2s_8_P (i : ZMod 8) : ZMod 8 :=
  ([0, 1, 3, 7, 4, 2, 6, 5] : List (ZMod 8)).getD i.val 0
private def c2s_8_pos (i : ZMod 8) : ZMod 8 :=
  ([0, 1, 5, 2, 4, 7, 6, 3] : List (ZMod 8)).getD i.val 0
private def c2s_8_mu (i : ZMod 8) : ZMod 8 :=
  ([6, 4, 5, 7, 1, 2, 0, 3] : List (ZMod 8)).getD i.val 0
private def c2s_8_K (i : ZMod 8) : ℕ :=
  ([0, 3, 5, 1, 6, 2, 4, 7] : List (ℕ)).getD i.val 0
private def c2s_8_S (i : ZMod 8) : ZMod 8 :=
  ([0, 6, 4, 3, 5, 7, 1, 0] : List (ZMod 8)).getD i.val 0

theorem baseList_8 : Nonempty (BaseList 8) :=
  ⟨⟨c2s_8_P, c2s_8_pos, c2s_8_mu, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    fun i => ⟨c2s_8_K i, (by decide +kernel :
      ∀ i : ZMod 8, (fun x => c2s_8_mu x + 1)^[c2s_8_K i] i = 0) i⟩,
    fun b hb => ⟨c2s_8_S b, (by decide +kernel :
      ∀ b : ZMod 8, b ≠ 0 → c2s_8_P (c2s_8_S b) - c2s_8_P (c2s_8_S b + 1) = b) b hb⟩⟩⟩

private def c2s_16_P (i : ZMod 16) : ZMod 16 :=
  ([0, 1, 15, 2, 10, 6, 11, 8, 7, 9, 3, 14, 4, 13, 5, 12] : List (ZMod 16)).getD i.val 0
private def c2s_16_pos (i : ZMod 16) : ZMod 16 :=
  ([0, 1, 3, 10, 12, 14, 5, 8, 7, 9, 4, 6, 15, 13, 11, 2] : List (ZMod 16)).getD i.val 0
private def c2s_16_mu (i : ZMod 16) : ZMod 16 :=
  ([7, 8, 6, 13, 15, 10, 2, 0, 1, 11, 5, 9, 14, 3, 12, 4] : List (ZMod 16)).getD i.val 0
private def c2s_16_K (i : ZMod 16) : ℕ :=
  ([0, 12, 14, 4, 1, 8, 5, 13, 15, 11, 6, 7, 10, 2, 3, 9] : List (ℕ)).getD i.val 0
private def c2s_16_S (i : ZMod 16) : ZMod 16 :=
  ([0, 7, 1, 6, 4, 10, 9, 12, 13, 14, 11, 5, 15, 2, 8, 0] : List (ZMod 16)).getD i.val 0

theorem baseList_16 : Nonempty (BaseList 16) :=
  ⟨⟨c2s_16_P, c2s_16_pos, c2s_16_mu, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    fun i => ⟨c2s_16_K i, (by decide +kernel :
      ∀ i : ZMod 16, (fun x => c2s_16_mu x + 1)^[c2s_16_K i] i = 0) i⟩,
    fun b hb => ⟨c2s_16_S b, (by decide +kernel :
      ∀ b : ZMod 16, b ≠ 0 → c2s_16_P (c2s_16_S b) - c2s_16_P (c2s_16_S b + 1) = b) b hb⟩⟩⟩

private def c2s_24_P (i : ZMod 24) : ZMod 24 :=
  ([0, 1, 23, 2, 22, 3, 15, 9, 16, 8, 17, 12, 11, 13, 10, 14, 4, 21, 5, 20, 6, 19, 7, 18] : List (ZMod 24)).getD i.val 0
private def c2s_24_pos (i : ZMod 24) : ZMod 24 :=
  ([0, 1, 3, 5, 16, 18, 20, 22, 9, 7, 14, 12, 11, 13, 15, 6, 8, 10, 23, 21, 19, 17, 4, 2] : List (ZMod 24)).getD i.val 0
private def c2s_24_mu (i : ZMod 24) : ZMod 24 :=
  ([11, 12, 13, 14, 10, 21, 23, 16, 17, 18, 4, 0, 1, 2, 3, 19, 7, 8, 9, 15, 22, 5, 20, 6] : List (ZMod 24)).getD i.val 0
private def c2s_24_K (i : ZMod 24) : ℕ :=
  ([0, 18, 22, 16, 20, 4, 1, 12, 7, 10, 5, 19, 23, 17, 21, 15, 8, 11, 6, 9, 14, 2, 3, 13] : List (ℕ)).getD i.val 0
private def c2s_24_S (i : ZMod 24) : ZMod 24 :=
  ([0, 11, 1, 13, 3, 10, 6, 16, 8, 18, 15, 20, 21, 22, 19, 9, 17, 7, 23, 4, 14, 2, 12, 0] : List (ZMod 24)).getD i.val 0

theorem baseList_24 : Nonempty (BaseList 24) :=
  ⟨⟨c2s_24_P, c2s_24_pos, c2s_24_mu, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    fun i => ⟨c2s_24_K i, (by decide +kernel :
      ∀ i : ZMod 24, (fun x => c2s_24_mu x + 1)^[c2s_24_K i] i = 0) i⟩,
    fun b hb => ⟨c2s_24_S b, (by decide +kernel :
      ∀ b : ZMod 24, b ≠ 0 → c2s_24_P (c2s_24_S b) - c2s_24_P (c2s_24_S b + 1) = b) b hb⟩⟩⟩

private def c2s_32_P (i : ZMod 32) : ZMod 32 :=
  ([0, 1, 31, 2, 30, 3, 29, 4, 20, 12, 21, 11, 22, 10, 23, 16, 15, 17, 14, 18, 13, 19, 5, 28, 6, 27, 7, 26, 8, 25, 9, 24] : List (ZMod 32)).getD i.val 0
private def c2s_32_pos (i : ZMod 32) : ZMod 32 :=
  ([0, 1, 3, 5, 7, 22, 24, 26, 28, 30, 13, 11, 9, 20, 18, 16, 15, 17, 19, 21, 8, 10, 12, 14, 31, 29, 27, 25, 23, 6, 4, 2] : List (ZMod 32)).getD i.val 0
private def c2s_32_mu (i : ZMod 32) : ZMod 32 :=
  ([15, 16, 17, 18, 19, 20, 14, 29, 31, 22, 23, 24, 25, 26, 6, 0, 1, 2, 3, 4, 5, 27, 9, 10, 11, 12, 13, 21, 30, 7, 28, 8] : List (ZMod 32)).getD i.val 0
private def c2s_32_K (i : ZMod 32) : ℕ :=
  ([0, 24, 30, 22, 28, 20, 26, 4, 1, 16, 9, 14, 7, 12, 5, 25, 31, 23, 29, 21, 27, 19, 10, 15, 8, 13, 6, 11, 18, 2, 3, 17] : List (ℕ)).getD i.val 0
private def c2s_32_S (i : ZMod 32) : ZMod 32 :=
  ([0, 15, 1, 17, 3, 19, 5, 14, 8, 22, 10, 24, 12, 26, 21, 28, 29, 30, 27, 13, 25, 11, 23, 9, 31, 6, 20, 4, 18, 2, 16, 0] : List (ZMod 32)).getD i.val 0

theorem baseList_32 : Nonempty (BaseList 32) :=
  ⟨⟨c2s_32_P, c2s_32_pos, c2s_32_mu, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel,
    fun i => ⟨c2s_32_K i, (by decide +kernel :
      ∀ i : ZMod 32, (fun x => c2s_32_mu x + 1)^[c2s_32_K i] i = 0) i⟩,
    fun b hb => ⟨c2s_32_S b, (by decide +kernel :
      ∀ b : ZMod 32, b ≠ 0 → c2s_32_P (c2s_32_S b) - c2s_32_P (c2s_32_S b + 1) = b) b hb⟩⟩⟩

end WhiteGenus
