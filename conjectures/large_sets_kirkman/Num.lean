import conjectures.large_sets_kirkman.Main

/-! The recursion with lists: `u` full layers of size `w = ps.prod` and the layers in `rs`. -/
namespace Kirk

section
variable {u w : ℕ} {rs ps : List ℕ}

theorem sum_get {β : Type*} [AddCommMonoid β] (l : List ℕ) (f : ℕ → β) : ∑ y : Fin l.length, f l[y.1] = (l.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- the hypotheses on the numbers -/
structure Ok (F : ℕ → Prop) (u w : ℕ) (rs ps : List ℕ) : Prop where
  pos : 0 < u
  prod : ps.prod = w
  srt : ps.Pairwise (· ≥ ·)
  pp : ∀ p ∈ ps, IsPrimePow p ∧ u + rs.length ≤ p
  le : ∀ r ∈ rs, r ≤ w
  con : ∀ p ∈ ps, ∀ k, k ≤ p + 1 → 2 * (u + rs.length) + 1 ≤ k + p + (rs.map fun r => min 2 (w - r)).sum → F k

def lays (u w : ℕ) (rs : List ℕ) : List ℕ := List.replicate u w ++ rs

theorem lays_len : (lays u w rs).length = u + rs.length := by simp [lays]
theorem mem_lays {r : ℕ} (h : r ∈ lays u w rs) : r = w ∨ r ∈ rs := by
  rcases List.mem_append.mp h with h | h
  exacts [.inl (List.eq_of_mem_replicate h), .inr h]

theorem Ok.good (h : Ok F1 u w rs ps) : Good (lays u w rs).length (fun y => (lays u w rs)[y.1]) ps := by
  refine ⟨h.srt, fun p hp => ⟨(h.pp p hp).1, lays_len ▸ (h.pp p hp).2⟩, fun y => ?_, fun p hp k hk hs => h.con p hp k hk ?_⟩
  · rw [h.prod]
    rcases mem_lays (List.getElem_mem y.2) with e | e
    exacts [e.le, h.le _ e]
  · rw [sum_get (lays u w rs) (fun r => min 2 (ps.prod - r)), h.prod, lays_len] at hs
    simpa [lays] using hs

theorem part_le (h : ps.prod = w) : part' (lays u w rs).length (fun y => (lays u w rs)[y.1]) ps ≤ rs.length := by
  rw [part', Finset.card_filter, sum_get (lays u w rs) (fun r => if r < ps.prod then 1 else 0), h]
  simp only [lays, List.map_append, List.sum_append, List.map_replicate, lt_irrefl, if_false, List.sum_replicate, smul_zero, zero_add]
  calc _ ≤ (rs.map fun _ => 1).sum := List.sum_le_sum fun r _ => by split_ifs <;> omega
    _ = _ := by simp

theorem lays_sum : ∑ y : Fin (lays u w rs).length, (lays u w rs)[y.1] = u * w + rs.sum := by
  exact (sum_get (lays u w rs) id).trans (by simp [lays])

variable (h : Ok F1 u w rs ps)
include h

theorem Ok.bnd {k : ℕ} (hk : k ≤ (lays u w rs).length) (hp : (lays u w rs).length ≤ k + part' (lays u w rs).length (fun y => (lays u w rs)[y.1]) ps) :
    u ≤ k ∧ k ≤ u + rs.length := by
  have := part_le (u := u) (rs := rs) h.prod
  have e : (lays u w rs).length = u + rs.length := lays_len
  omega

theorem num_L (h2 : ∀ k, u ≤ k → k ≤ u + rs.length → F2 k) (hw : L w) (hr : ∀ r ∈ rs, L r) : L (u * w + rs.sum) := by
  rw [← lays_sum]
  refine rec_L h.good (fun k a b => h2 k (h.bnd a b).1 (h.bnd a b).2) (fun y => ?_) ⟨0, by rw [lays_len]; have := h.pos; omega⟩
  rcases mem_lays (List.getElem_mem y.2) with e | e
  exacts [by rw [e]; exact hw, hr _ e]

theorem num_F2 (h2 : ∀ k, u ≤ k → k ≤ u + rs.length → F2 k) (hw : F2 w) (hr : ∀ r ∈ rs, F2 r) : F2 (u * w + rs.sum) := by
  rw [← lays_sum]
  refine rec_F2 h.good (fun k a b => h2 k (h.bnd a b).1 (h.bnd a b).2) (fun y => ?_)
  rcases mem_lays (List.getElem_mem y.2) with e | e
  exacts [by rw [e]; exact hw, hr _ e]

theorem num_F1 (h2 : ∀ k, u ≤ k → k ≤ u + rs.length → F1 k) (hw : F1 w) (hr : ∀ r ∈ rs, F1 r) : F1 (u * w + rs.sum) := by
  rw [← lays_sum]
  refine rec_F1 h.good (fun k a b => h2 k (h.bnd a b).1 (h.bnd a b).2) (fun y => ?_)
  rcases mem_lays (List.getElem_mem y.2) with e | e
  exacts [by rw [e]; exact hw, hr _ e]

theorem num_F1' (h2 : ∀ k, u ≤ k → k ≤ u + rs.length → F1 (k + 1)) (hw : F1 (w + 1)) (hr : ∀ r ∈ rs, F1 (r + 1)) : F1 (u * w + rs.sum + 1) := by
  rw [← lays_sum]
  refine rec_F1' h.good (fun k a b => h2 k (h.bnd a b).1 (h.bnd a b).2) (fun y => ?_)
  rcases mem_lays (List.getElem_mem y.2) with e | e
  exacts [by rw [e]; exact hw, hr _ e]
end

/-- when every partial layer may have any size -/
theorem Ok.any {F : ℕ → Prop} {u w : ℕ} {rs ps : List ℕ} (h0 : 0 < u) (h1 : ps.prod = w) (h2 : ps.Pairwise (· ≥ ·)) (h3 : ∀ p ∈ ps, IsPrimePow p ∧ u + rs.length ≤ p)
    (h4 : ∀ r ∈ rs, r ≤ w) (h5 : ∀ p ∈ ps, ∀ k, k ≤ p + 1 → 2 * u + 1 ≤ k + p → F k) : Ok F u w rs ps := by
  refine ⟨h0, h1, h2, h3, h4, fun p hp k hk hs => h5 p hp k hk ?_⟩
  have : (rs.map fun r => min 2 (w - r)).sum ≤ 2 * rs.length := by
    calc _ ≤ (rs.map fun _ => 2).sum := List.sum_le_sum fun r _ => min_le_left _ _
      _ = _ := by simp [mul_comm]
  omega

end Kirk
