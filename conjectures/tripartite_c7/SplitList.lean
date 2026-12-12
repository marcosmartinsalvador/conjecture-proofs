import conjectures.tripartite_c7.SplitCore

namespace TripartiteC7

/-! ### Step 1: expanding multiplicities -/

/-- One index per cycle of the table, counted with multiplicity. -/
abbrev LIdx (L : Table) : Type := Σ i : Fin L.length, Fin (L[i.1]).2

/-- The group cycle of an expanded index. -/
def lcyc (L : Table) (o : LIdx L) : Word := (L[o.1.1]).1

lemma lcyc_mem (L : Table) (o : LIdx L) : (L[o.1.1]) ∈ L := List.getElem_mem _

lemma card_filter_prod {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → Word) (g h : Grp) :
    (Finset.univ.filter fun o : ι × Fin 7 =>
      (c o.1 o.2 = g ∧ c o.1 (o.2 + 1) = h) ∨ (c o.1 o.2 = h ∧ c o.1 (o.2 + 1) = g)).card
      = ∑ k : ι, cnt (c k) g h := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cnt, Finset.card_filter]

lemma count_eq_sum (L : Table) (g h : Grp) :
    count L g h = ∑ o : LIdx L, cnt (lcyc L o) g h := by
  rw [Fintype.sum_sigma, count, ← Fin.sum_univ_fun_getElem L (fun x => x.2 * cnt x.1 g h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ y : Fin (L[i.1]).2, cnt (lcyc L ⟨i, y⟩) g h = cnt L[i.1].1 g h := fun _ => rfl
  rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

lemma lcount (L : Table) (g h : Grp) :
    (Finset.univ.filter fun o : LIdx L × Fin 7 =>
      (lcyc L o.1 o.2 = g ∧ lcyc L o.1 (o.2 + 1) = h) ∨
        (lcyc L o.1 o.2 = h ∧ lcyc L o.1 (o.2 + 1) = g)).card = count L g h := by
  rw [card_filter_prod, count_eq_sum]

/-! ### Step 4: labels to vertices -/

/-- The offset of group `g` inside its part: the total size of the earlier groups of the part. -/
def off (n : Grp → ℕ) (g : Grp) : ℕ :=
  ![0, n 0, n 0 + n 1, n 0 + n 1 + n 2, 0, n 4, n 4 + n 5, n 4 + n 5 + n 6,
    0, n 8, n 8 + n 9, n 8 + n 9 + n 10] g

/-- The sizes of the three parts. -/
def psz (n : Grp → ℕ) (p : Fin 3) : ℕ :=
  ![n 0 + n 1 + n 2 + n 3, n 4 + n 5 + n 6 + n 7, n 8 + n 9 + n 10 + n 11] p

lemma off_lt (n : Grp → ℕ) (g : Grp) (a : ℕ) (ha : a < n g) :
    off n g + a < psz n (gpart g) := by
  fin_cases g <;> simp [off, psz, gpart] at ha ⊢ <;> omega

lemma off_inj (n : Grp → ℕ) (g g' : Grp) (a b : ℕ) (hg : gpart g = gpart g')
    (ha : a < n g) (hb : b < n g') (he : off n g + a = off n g' + b) : g = g' ∧ a = b := by
  fin_cases g <;> fin_cases g' <;> simp [off, gpart] at hg ha hb he ⊢ <;> omega

lemma off_surj (n : Grp → ℕ) (p : Fin 3) (v : ℕ) (hv : v < psz n p) :
    ∃ g a, gpart g = p ∧ a < n g ∧ off n g + a = v := by
  fin_cases p <;> simp only [psz] at hv
  · by_cases h0 : v < n 0
    · exact ⟨0, v, rfl, h0, by simp [off]⟩
    by_cases h1 : v < n 0 + n 1
    · exact ⟨1, v - n 0, rfl, by omega, by simp [off]; omega⟩
    by_cases h2 : v < n 0 + n 1 + n 2
    · exact ⟨2, v - (n 0 + n 1), rfl, by omega, by simp [off]; omega⟩
    · exact ⟨3, v - (n 0 + n 1 + n 2), rfl, by simp at hv; omega, by simp [off]; omega⟩
  · by_cases h0 : v < n 4
    · exact ⟨4, v, rfl, h0, by simp [off]⟩
    by_cases h1 : v < n 4 + n 5
    · exact ⟨5, v - n 4, rfl, by omega, by simp [off]; omega⟩
    by_cases h2 : v < n 4 + n 5 + n 6
    · exact ⟨6, v - (n 4 + n 5), rfl, by omega, by simp [off]; omega⟩
    · exact ⟨7, v - (n 4 + n 5 + n 6), rfl, by simp at hv; omega, by simp [off]; omega⟩
  · by_cases h0 : v < n 8
    · exact ⟨8, v, rfl, h0, by simp [off]⟩
    by_cases h1 : v < n 8 + n 9
    · exact ⟨9, v - n 8, rfl, by omega, by simp [off]; omega⟩
    by_cases h2 : v < n 8 + n 9 + n 10
    · exact ⟨10, v - (n 8 + n 9), rfl, by omega, by simp [off]; omega⟩
    · exact ⟨11, v - (n 8 + n 9 + n 10), rfl, by simp at hv; omega, by simp [off]; omega⟩

/-- The vertex of `K_{r,s,t}` given to a valid label `x` (a group and an index below its size). -/
def toV (n : Grp → ℕ) (x : Grp × ℕ) (hx : x.2 < n x.1) :
    V (psz n 0) (psz n 1) (psz n 2) :=
  if h0 : gpart x.1 = 0 then Sum.inl ⟨off n x.1 + x.2, h0 ▸ off_lt n x.1 x.2 hx⟩
  else if h1 : gpart x.1 = 1 then Sum.inr (Sum.inl ⟨off n x.1 + x.2, h1 ▸ off_lt n x.1 x.2 hx⟩)
  else
    have h2 : gpart x.1 = 2 := by omega
    Sum.inr (Sum.inr ⟨off n x.1 + x.2, h2 ▸ off_lt n x.1 x.2 hx⟩)

lemma part_toV (n : Grp → ℕ) (x : Grp × ℕ) (hx : x.2 < n x.1) :
    part (toV n x hx) = gpart x.1 := by
  unfold toV
  split_ifs with h0 h1
  · simp [part, h0]
  · simp [part, h1]
  · simp only [part]; omega

lemma toV_inj (n : Grp → ℕ) (x y : Grp × ℕ) (hx : x.2 < n x.1) (hy : y.2 < n y.1)
    (h : toV n x hx = toV n y hy) : x = y := by
  have hp : gpart x.1 = gpart y.1 := by rw [← part_toV n x hx, ← part_toV n y hy, h]
  have he : off n x.1 + x.2 = off n y.1 + y.2 := by
    unfold toV at h
    split_ifs at h <;> first | omega | (simp at h; omega)
  obtain ⟨h1, h2⟩ := off_inj n x.1 y.1 x.2 y.2 hp hx hy he
  exact Prod.ext h1 h2

lemma toV_surj (n : Grp → ℕ) (u : V (psz n 0) (psz n 1) (psz n 2)) :
    ∃ x : Grp × ℕ, ∃ hx : x.2 < n x.1, toV n x hx = u := by
  rcases u with v | v | v
  · obtain ⟨g, a, hg, ha, he⟩ := off_surj n 0 v v.2
    exact ⟨(g, a), ha, by simp [toV, hg, he]⟩
  · obtain ⟨g, a, hg, ha, he⟩ := off_surj n 1 v v.2
    exact ⟨(g, a), ha, by simp [toV, hg, he]⟩
  · obtain ⟨g, a, hg, ha, he⟩ := off_surj n 2 v v.2
    exact ⟨(g, a), ha, by simp [toV, hg, he]⟩

/-! ### Step 5: from labels to a decomposition -/

section Decomp

variable {ι : Type} [Fintype ι] (n : Grp → ℕ) (c : ι → Fin 7 → Grp)
  (idx : ι × Fin 7 → ℕ)

lemma idx_lt (hpart : ∀ k i, gpart (c k i) ≠ gpart (c k (i + 1)))
    (hE : ∀ x y : Grp × ℕ, gpart x.1 ≠ gpart y.1 →
      Ecount c idx x y = (if x.2 < n x.1 then 1 else 0) * (if y.2 < n y.1 then 1 else 0))
    (o : ι × Fin 7) : idx o < n (c o.1 o.2) := by
  have h := hE (lab c idx o) (lab c idx (nx o)) (hpart o.1 o.2)
  have hpos : 0 < Ecount c idx (lab c idx o) (lab c idx (nx o)) := by
    unfold Ecount
    exact Finset.card_pos.mpr ⟨o, by simp⟩
  by_contra hc
  have : ¬ (lab c idx o).2 < n (lab c idx o).1 := hc
  rw [h] at hpos
  simp only [this, ↓reduceIte, zero_mul] at hpos
  exact lt_irrefl 0 hpos

lemma sym2_toV_iff (x y x' y' : Grp × ℕ) (hx : x.2 < n x.1) (hy : y.2 < n y.1)
    (hx' : x'.2 < n x'.1) (hy' : y'.2 < n y'.1) :
    s(toV n x hx, toV n y hy) = s(toV n x' hx', toV n y' hy') ↔
      (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨toV_inj n _ _ _ _ h1, toV_inj n _ _ _ _ h2⟩
    · exact Or.inr ⟨toV_inj n _ _ _ _ h1, toV_inj n _ _ _ _ h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem decomp_of_idx (hinj : ∀ k, Function.Injective (c k))
    (hpart : ∀ k i, gpart (c k i) ≠ gpart (c k (i + 1)))
    (hE : ∀ x y : Grp × ℕ, gpart x.1 ≠ gpart y.1 →
      Ecount c idx x y = (if x.2 < n x.1 then 1 else 0) * (if y.2 < n y.1 then 1 else 0)) :
    HasC7Decomposition (psz n 0) (psz n 1) (psz n 2) := by
  have hl : ∀ o, (lab c idx o).2 < n (lab c idx o).1 := idx_lt n c idx hpart hE
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C : Fin (Fintype.card ι) → Fin 7 → V (psz n 0) (psz n 1) (psz n 2) :=
    fun k i => toV n (lab c idx (e k, i)) (hl (e k, i))
  refine ⟨Fintype.card ι, C, ?_, ?_, ?_⟩
  · intro k i j hij
    have := toV_inj n _ _ _ _ hij
    exact hinj (e k) (congrArg Prod.fst this)
  · intro k i
    simp only [C]
    rw [part_toV, part_toV]
    exact hpart (e k) i
  · intro u v huv
    obtain ⟨x, hx, rfl⟩ := toV_surj n u
    obtain ⟨y, hy, rfl⟩ := toV_surj n v
    rw [part_toV, part_toV] at huv
    have h1 := hE x y huv
    simp only [hx, hy, ↓reduceIte, mul_one] at h1
    unfold Ecount at h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have key : ∀ q : Fin (Fintype.card ι) × Fin 7,
        s(C q.1 q.2, C q.1 (q.2 + 1)) = s(toV n x hx, toV n y hy) ↔ (e q.1, q.2) = a := by
      intro q
      refine (sym2_toV_iff n _ _ _ _ _ _ _ _).trans ?_
      have hm := Finset.ext_iff.mp ha (e q.1, q.2)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hm
      rw [← hm]
      rfl
    refine ⟨(e.symm a.1, a.2), ?_, ?_⟩
    · exact (key _).mpr (by simp)
    · intro q hq
      replace hq := (key q).mp hq
      rw [← hq]
      simp

end Decomp

/-- The splitting lemma for tables on the twelve groups. -/
theorem splitting_list (σ : Grp → Grp → Bool) (n : Grp → ℕ) (L : Table)
    (hv : ∀ x ∈ L, Valid σ x.1)
    (hc : ∀ g h, gpart g ≠ gpart h → count L g h = n g * n h)
    {r s t : ℕ} (hr : n 0 + n 1 + n 2 + n 3 = r) (hs : n 4 + n 5 + n 6 + n 7 = s)
    (ht : n 8 + n 9 + n 10 + n 11 = t) : HasC7Decomposition r s t := by
  subst hr hs ht
  have hval : ∀ o : LIdx L, Valid σ (lcyc L o) := fun o => hv _ (lcyc_mem L o)
  obtain ⟨idx, hidx⟩ := split_core gpart n (lcyc L) σ (fun k => (hval k).1)
    (fun k => (hval k).2.1) (fun k => (hval k).2.2)
    (fun g h hgh => (lcount L g h).trans (hc g h hgh))
  exact decomp_of_idx n (lcyc L) idx (fun k => (hval k).1) (fun k => (hval k).2.1) hidx

end TripartiteC7
