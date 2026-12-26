import conjectures.large_sets_kirkman.Mas
import conjectures.large_sets_kirkman.Fill

/-! The master design on a subset `S` of `A × U`, with infinity. -/
namespace Kirk
section
variable {A U : Type*} {lin : Set (U → A)} {blk : Set (Set (A × U))} {T : List ℕ} (S : Set (A × U))

def Ln (l : U → A) : Set (Option S) := {o | ∀ q : S, o = some q → l q.1.2 = q.1.1}
def Cb (B : Set (A × U)) : Set (Option S) := {o | ∃ q : S, o = some q ∧ q.1 ∈ B}
def MD (lin : Set (U → A)) (blk : Set (Set (A × U))) : Set (Set (Option S)) := {X | (∃ l ∈ lin, X = Ln S l) ∨ (∃ B ∈ blk, X = Cb S B)}

variable {S}
theorem none_ln (l : U → A) : none ∈ Ln S l := fun _ h => by cases h
theorem none_cb (B : Set (A × U)) : none ∉ Cb S B := by rintro ⟨q, h, _⟩; cases h
theorem some_ln {l : U → A} {q : S} : some q ∈ Ln S l ↔ l q.1.2 = q.1.1 := ⟨fun h => h q rfl, fun h _ e => by cases e; exact h⟩
theorem some_cb {B : Set (A × U)} {q : S} : some q ∈ Cb S B ↔ q.1 ∈ B := ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨q, rfl, h⟩⟩

/-- of three different options two are not `none` -/
theorem two_some {ι : Type*} {u v w : Option ι} (h1 : u ≠ v) (h2 : u ≠ w) (h3 : v ≠ w) :
    ∃ p q : ι, p ≠ q ∧ (u = some p ∨ v = some p ∨ w = some p) ∧ (u = some q ∨ v = some q ∨ w = some q) := by
  rcases u with _ | p
  · rcases v with _ | q
    · exact absurd rfl h1
    · rcases w with _ | r
      · exact absurd rfl h2
      · exact ⟨q, r, fun e => h3 (by rw [e]), by simp, by simp⟩
  · rcases v with _ | q
    · rcases w with _ | r
      · exact absurd rfl h3
      · exact ⟨p, r, fun e => h2 (by rw [e]), by simp, by simp⟩
    · exact ⟨p, q, fun e => h1 (by rw [e]), by simp, by simp⟩

theorem mem3 {ι : Type*} {X : Set ι} {u v w p : ι} (h1 : u ∈ X) (h2 : v ∈ X) (h3 : w ∈ X) (h : u = p ∨ v = p ∨ w = p) : p ∈ X := by
  rcases h with rfl | rfl | rfl <;> assumption

theorem md_des (M : Mas A U lin blk T) : Des (fun q : S => q.1.2) (MD S lin blk) where
  un := by
    rintro _ _ u v w (⟨l, hl, rfl⟩ | ⟨B, hB, rfl⟩) (⟨l', hl', rfl⟩ | ⟨B', hB', rfl⟩) h1 h2 h3 hu hv hw hu' hv' hw'
    · obtain ⟨p, q, hpq, hp, hq⟩ := two_some h1 h2 h3
      have a := some_ln.mp (mem3 hu hv hw hp)
      have b := some_ln.mp (mem3 hu hv hw hq)
      have a' := some_ln.mp (mem3 hu' hv' hw' hp)
      have b' := some_ln.mp (mem3 hu' hv' hw' hq)
      have : p.1.2 ≠ q.1.2 := fun e => hpq (Subtype.ext (Prod.ext (by rw [← a, ← b, e]) e))
      rw [M.lun hl hl' this (a.trans a'.symm) (b.trans b'.symm)]
    · obtain ⟨p, rfl, hp⟩ := hu'; obtain ⟨q, rfl, hq⟩ := hv'; obtain ⟨r, rfl, hr⟩ := hw'
      exact absurd ⟨some_ln.mp hu, some_ln.mp hv, some_ln.mp hw⟩ (M.nl hB' hl (fun e => h1 (by rw [Subtype.ext e])) (fun e => h2 (by rw [Subtype.ext e])) (fun e => h3 (by rw [Subtype.ext e])) hp hq hr)
    · obtain ⟨p, rfl, hp⟩ := hu; obtain ⟨q, rfl, hq⟩ := hv; obtain ⟨r, rfl, hr⟩ := hw
      exact absurd ⟨some_ln.mp hu', some_ln.mp hv', some_ln.mp hw'⟩ (M.nl hB hl' (fun e => h1 (by rw [Subtype.ext e])) (fun e => h2 (by rw [Subtype.ext e])) (fun e => h3 (by rw [Subtype.ext e])) hp hq hr)
    · obtain ⟨p, rfl, hp⟩ := hu; obtain ⟨q, rfl, hq⟩ := hv; obtain ⟨r, rfl, hr⟩ := hw
      rw [M.bun hB hB' (fun e => h1 (by rw [Subtype.ext e])) (fun e => h2 (by rw [Subtype.ext e])) (fun e => h3 (by rw [Subtype.ext e])) hp hq hr
        (some_cb.mp hu') (some_cb.mp hv') (some_cb.mp hw')]
  ex := by
    have key : ∀ p q : S, p.1.2 ≠ q.1.2 → ∃ X ∈ MD S lin blk, none ∈ X ∧ some p ∈ X ∧ some q ∈ X := by
      intro p q h
      obtain ⟨l, hl, a, b⟩ := M.lex h
      exact ⟨_, .inl ⟨l, hl, rfl⟩, none_ln l, some_ln.mpr a, some_ln.mpr b⟩
    intro u v w h1 h2 h3 hf
    have nf2 : ∀ p q : S, (∀ b, (u = some b ∨ v = some b ∨ w = some b) → b = p ∨ b = q) → p.1.2 ≠ q.1.2 := by
      intro p q h e
      refine hf ⟨p, fun b hb => ?_⟩
      rcases h b hb with rfl | rfl
      · rfl
      · exact e.symm
    rcases u with _ | p
    · rcases v with _ | q
      · exact absurd rfl h1
      · rcases w with _ | r
        · exact absurd rfl h2
        · exact key q r (nf2 q r (by simp [eq_comm]))
    · rcases v with _ | q
      · rcases w with _ | r
        · exact absurd rfl h3
        · obtain ⟨X, hX, a, b, c⟩ := key p r (nf2 p r (by simp [eq_comm]))
          exact ⟨X, hX, b, a, c⟩
      · rcases w with _ | r
        · obtain ⟨X, hX, a, b, c⟩ := key p q (nf2 p q (by simp [eq_comm]))
          exact ⟨X, hX, b, c, a⟩
        · by_cases hl : ∃ l ∈ lin, l p.1.2 = p.1.1 ∧ l q.1.2 = q.1.1 ∧ l r.1.2 = r.1.1
          · obtain ⟨l, hl, a, b, c⟩ := hl
            exact ⟨_, .inl ⟨l, hl, rfl⟩, some_ln.mpr a, some_ln.mpr b, some_ln.mpr c⟩
          · obtain ⟨B, hB, a, b, c⟩ := M.bex (p := p.1) (q := q.1) (r := r.1) (fun e => h1 (by rw [Subtype.ext e])) (fun e => h2 (by rw [Subtype.ext e])) (fun e => h3 (by rw [Subtype.ext e]))
              (fun h => hf ⟨p, fun b hb => by
                rcases hb with e | e | e <;> cases e
                exacts [rfl, h.1.symm, h.2.symm]⟩) hl
            exact ⟨_, .inr ⟨B, hB, rfl⟩, some_cb.mpr a, some_cb.mpr b, some_cb.mpr c⟩
  nf := by
    rintro _ u v w (⟨l, hl, rfl⟩ | ⟨B, hB, rfl⟩) h1 h2 h3 hu hv hw ⟨a, ha⟩
    · obtain ⟨p, q, hpq, hp, hq⟩ := two_some h1 h2 h3
      have a1 := some_ln.mp (mem3 hu hv hw hp)
      have b1 := some_ln.mp (mem3 hu hv hw hq)
      have e : p.1.2 = q.1.2 := (ha p hp).trans (ha q hq).symm
      exact hpq (Subtype.ext (Prod.ext (by rw [← a1, ← b1, e]) e))
    · obtain ⟨p, rfl, hp⟩ := hu; obtain ⟨q, rfl, hq⟩ := hv; obtain ⟨r, rfl, hr⟩ := hw
      exact M.lay hB (fun e => h1 (by rw [Subtype.ext e])) (fun e => h2 (by rw [Subtype.ext e])) (fun e => h3 (by rw [Subtype.ext e])) hp hq hr
        ⟨(ha p (.inl rfl)).trans (ha q (.inr (.inl rfl))).symm, (ha p (.inl rfl)).trans (ha r (.inr (.inr rfl))).symm⟩

theorem low_cb [Finite A] [Finite U] (B : Set (A × U)) : (low (Cb S B)).ncard + (B \ S).ncard = B.ncard := by
  have : (low (Cb S B)).ncard = (B ∩ S).ncard := by
    refine Set.ncard_congr (fun q _ => q.1) (fun q hq => ⟨some_cb.mp hq, q.2⟩) (fun p q _ _ h => Subtype.ext h) ?_
    rintro q ⟨h1, h2⟩
    exact ⟨⟨q, h2⟩, some_cb.mpr h1, rfl⟩
  rw [this, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)]

theorem low_ln [Finite A] [Finite U] (l : U → A) (V : Set U) (hS : ∀ a y, y ∉ V → (a, y) ∈ S) :
    (low (Ln S l)).ncard ≤ Nat.card U ∧ Nat.card U ≤ (low (Ln S l)).ncard + V.ncard := by
  have : (low (Ln S l)).ncard = {y | (l y, y) ∈ S}.ncard := by
    refine Set.ncard_congr (fun q _ => q.1.2) (fun q hq => ?_) (fun p q hp hq h => ?_) ?_
    · have := some_ln.mp hq
      simp only [Set.mem_ofPred_eq, this]; exact q.2
    · have a := some_ln.mp hp
      have b := some_ln.mp hq
      exact Subtype.ext (Prod.ext (by rw [← a, ← b]; exact congrArg l h) h)
    · intro y hy
      exact ⟨⟨_, hy⟩, some_ln.mpr rfl, rfl⟩
  rw [this]
  refine ⟨Set.ncard_le_card _, ?_⟩
  have h2 := Set.ncard_add_ncard_compl {y | (l y, y) ∈ S}
  have h3 : {y | (l y, y) ∈ S}ᶜ.ncard ≤ V.ncard := Set.ncard_le_ncard (fun y hy => by by_contra h; exact hy (hS _ _ h)) (Set.toFinite _)
  omega

end
end Kirk
