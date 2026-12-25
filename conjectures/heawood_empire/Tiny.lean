import conjectures.heawood_empire.Surg

/-! # The sphere for two and three pieces: the whole map as a table -/

open Function

namespace HeawoodEmpire

/-- `N` directed borders: the next one round the corner point, the same border from the other side, the
country (`m` times the empire, plus which of its countries), and certificates. -/
structure Tri where
  n : ℕ
  m : ℕ
  N : ℕ
  nx : List ℕ
  rv : List ℕ
  lab : List ℕ
  /-- how far from the first border; the first border of each country, and how far from it -/
  ht : List ℕ
  rt : List ℕ
  rk : List ℕ
  /-- where two empires meet -/
  jn : List ℕ

namespace Tri
variable (T : Tri)

def Ok1 : Prop := 0 < T.N ∧ 0 < T.m ∧ (∀ d : Fin T.N, T.nx.getD d 0 < T.N ∧ T.rv.getD d 0 < T.N ∧ T.lab.getD d 0 < T.n * T.m) ∧
  (∀ d : Fin T.N, T.nx.getD (T.nx.getD (T.nx.getD d 0) 0) 0 = d ∧ T.nx.getD d 0 ≠ d ∧
    T.rv.getD (T.rv.getD d 0) 0 = d ∧ T.rv.getD d 0 ≠ d ∧ T.lab.getD (T.rv.getD d 0) 0 = T.lab.getD (T.nx.getD d 0) 0) ∧
  (∀ d : Fin T.N, d.1 = 0 ∨ T.ht.getD (T.nx.getD d 0) 0 < T.ht.getD d 0 ∨ T.ht.getD (T.rv.getD d 0) 0 < T.ht.getD d 0) ∧
  (∀ d : Fin T.N, T.rt.getD (T.lab.getD d 0) 0 = d ∨ T.rk.getD (T.nx.getD (T.rv.getD d 0) 0) 0 < T.rk.getD d 0) ∧
  (∀ c < T.n * T.m, T.rt.getD c 0 < T.N ∧ T.lab.getD (T.rt.getD c 0) 0 = c) ∧
  ∀ i < T.n, ∀ j < T.n, i ≠ j → T.jn.getD (i * T.n + j) 0 < T.N ∧ T.lab.getD (T.jn.getD (i * T.n + j) 0) 0 / T.m = i ∧
    T.lab.getD (T.nx.getD (T.jn.getD (i * T.n + j) 0) 0) 0 / T.m = j
instance : Decidable T.Ok1 := by unfold Ok1; infer_instance

variable {T}

theorem tp (h : T.Ok1) : Tp T.N T.m T.n := by
  obtain ⟨N0, m0, lt, a, b, c, r, j⟩ := h
  let nx : Fin T.N → Fin T.N := fun d => ⟨_, (lt d).1⟩
  let rv : Fin T.N → Fin T.N := fun d => ⟨_, (lt d).2.1⟩
  let E : Darts (Fin T.N) :=
    { nxt := nx
      nxt3 := fun d => Fin.ext (a d).1
      nxt_ne := fun d h => (a d).2.1 (congrArg Fin.val h)
      rev := rv
      rev_rev := fun d => Fin.ext (a d).2.2.1
      rev_ne := fun d h => (a d).2.2.2.1 (congrArg Fin.val h)
      tw := fun _ => false
      tw_rev := fun _ => rfl
      root := ⟨0, N0⟩
      conn := by
        intro g h1 h2
        have key : ∀ k, ∀ d : Fin T.N, T.ht.getD d 0 = k → g d = g ⟨0, N0⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro d hd
            rcases b d with h | h | h
            · rw [show d = ⟨0, N0⟩ from Fin.ext h]
            · rw [← h1 d]; exact ih _ (hd ▸ h) (nx d) rfl
            · rw [← h2 d]; exact ih _ (hd ▸ h) (rv d) rfl
        exact fun d => key _ d rfl }
  let vt : Fin T.N → Fin T.n × Fin T.m := fun d =>
    (⟨T.lab.getD d 0 / T.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (lt d).2.2)⟩, ⟨T.lab.getD d 0 % T.m, Nat.mod_lt _ m0⟩)
  have lv : ∀ d d', T.lab.getD (d : Fin T.N) 0 = T.lab.getD (d' : Fin T.N) 0 → vt d = vt d' := fun d d' h =>
    Prod.ext (Fin.ext (congrArg (· / T.m) h)) (Fin.ext (congrArg (· % T.m) h))
  have vl : ∀ d d', vt d = vt d' → T.lab.getD (d : Fin T.N) 0 = T.lab.getD (d' : Fin T.N) 0 := fun d d' h => by
    have h1 : T.lab.getD d 0 / T.m = T.lab.getD d' 0 / T.m := congrArg (fun x => x.1.1) h
    have h2 : T.lab.getD d 0 % T.m = T.lab.getD d' 0 % T.m := congrArg (fun x => x.2.1) h
    rw [← Nat.div_add_mod (T.lab.getD d 0) T.m, h1, h2, Nat.div_add_mod]
  refine ⟨Fin T.N, inferInstance, E, vt, ⟨fun _ => rfl, fun d => lv _ _ (a d).2.2.2.2, ?_, ?_⟩, Fintype.card_fin _, ?_⟩
  · rintro ⟨i, q⟩
    have hc : i.1 * T.m + q.1 < T.n * T.m := by
      calc i.1 * T.m + q.1 < i.1 * T.m + T.m := by omega
        _ = (i.1 + 1) * T.m := by ring
        _ ≤ T.n * T.m := Nat.mul_le_mul_right _ i.2
    obtain ⟨h1, h2⟩ := r _ hc
    refine ⟨⟨_, h1⟩, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change T.lab.getD (T.rt.getD (i.1 * T.m + q.1) 0) 0 / T.m = i
      rw [h2, Nat.mul_comm, Nat.mul_add_div m0, Nat.div_eq_of_lt q.2, Nat.add_zero]
    · change T.lab.getD (T.rt.getD (i.1 * T.m + q.1) 0) 0 % T.m = q
      rw [h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
  · intro g hg
    have key : ∀ k, ∀ d : Fin T.N, T.rk.getD d 0 = k → ∃ d' : Fin T.N, T.rt.getD (T.lab.getD d 0) 0 = d' ∧ g d = g d' := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro d hd
        rcases c d with h | h
        · exact ⟨d, h, rfl⟩
        · obtain ⟨d', e1, e2⟩ := ih _ (hd ▸ h) (nx (rv d)) rfl
          have h1 : T.lab.getD (nx (rv d)) 0 = T.lab.getD d 0 := by
            have := (a (rv d)).2.2.2.2
            rw [show T.rv.getD (rv d) 0 = d from (a d).2.2.1] at this
            exact this.symm
          refine ⟨d', by rw [← h1]; exact e1, ?_⟩
          have h2 := hg (rv d)
          rw [show E.rev (rv d) = d from E.rev_rev d] at h2
          rw [h2]; exact e2
    intro d d' h
    obtain ⟨e, h1, h2⟩ := key _ d rfl
    obtain ⟨e', h1', h2'⟩ := key _ d' rfl
    have : e = e' := Fin.ext (by rw [← h1, ← h1', vl _ _ h])
    rw [h2, h2', this]
  · intro i i' hne
    obtain ⟨h1, h2, h3⟩ := j i i.2 i' i'.2 (fun h => hne (Fin.ext h))
    exact .inl ⟨⟨_, h1⟩, Fin.ext h2, Fin.ext h3⟩

theorem poss (h : T.Ok1) (hn : T.n = 6 * T.m) (hN : T.N + 12 = 6 * (T.m * T.n)) : Possible true 2 T.m (6 * T.m) := by
  obtain ⟨χ, h1, h2⟩ := (tp h).possible
  have : χ = 2 := by
    have : (T.N : ℤ) + 12 = 6 * (T.m * T.n) := by exact_mod_cast hN
    linarith
  rw [this, hn] at h2; exact h2

end Tri
end HeawoodEmpire
