import conjectures.boolean_dimension_planar.Star
import conjectures.boolean_dimension_planar.Family

/-!
PROOF.md, C7: the star map with its digraph, and the relation "a contact that reaches `a`
lies above `b` in the tree" has bounded cost.
-/

namespace BDP

open Classical

universe u

variable {V : Type u} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ} {B : V → Prop}

/-- both search trees of a digraph -/
theorem Dig.mp (D : Dig P E root) (pt : ∀ e v, E root e → E v e → v = root) :
    ∃ T T' ent ent' K, Mp P P.mirror E root T T' ent ent' K := by
  obtain ⟨T, ent, a1, a2, a3⟩ := D.tree
  obtain ⟨T', ent', b1, b2, b3⟩ := D.mirror.tree
  have S : TE P E root T ent := ⟨a1, a2, a3⟩
  have S' : TE P.mirror E root T' ent' := ⟨b1, b2, b3⟩
  exact ⟨T, T', ent, ent', _, D, S, D.mirror, S', ⟨D.ac, S.stree D, S'.stree D.mirror, rot D S S'⟩, pt⟩

/-- the edges of the star digraph -/
def SE (E : V → V → Prop) (B : V → Prop) : St E B → St E B → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl c), some (Sum.inr a) => c.1.2 = a.1
  | some (Sum.inr a), some (Sum.inr b) => E a.1 b.1
  | _, _ => False

theorem SE_up (hB : ∀ u v, E u v → B v → B u) {a b : V} (r : Reach E a b) (ha : ¬ B a) (hb : ¬ B b) :
    Reach (SE E B) (so ⟨a, ha⟩) (so ⟨b, hb⟩) := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c h1 h2 ih =>
    have hb' : ¬ B b := fun q => ha (closed_up hB h1 q)
    exact (ih hb').tail (show SE E B (so ⟨b, hb'⟩) (so ⟨c, hb⟩) from h2)

theorem SE_down {x y : St E B} (r : Reach (SE E B) x y) : ∀ b, y = so b →
    (∀ a, x = so a → Reach E a.1 b.1) ∧ (∀ c, x = sc c → Reach E c.1.2 b.1) := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro b hb
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · rw [hb] at ha
      have : b = a := by simpa using ha
      rw [this]
    · rw [hb] at hc; exact absurd hc (by simp)
  | @head x z h _ ih =>
    intro b hb
    obtain ⟨i1, i2⟩ := ih b hb
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · subst ha
      match z, h, i1 with
      | some (Sum.inr a'), h, i1 => exact Relation.ReflTransGen.head h (i1 a' rfl)
    · subst hc
      match z, h, i1 with
      | some (Sum.inr a'), h, i1 =>
        have h' : c.1.2 = a'.1 := h
        rw [h']; exact i1 a' rfl

theorem SE_reach (hB : ∀ u v, E u v → B v → B u) (c : Ct E B) (a : {v // ¬ B v}) :
    Reach (SE E B) (sc c) (so a) ↔ Reach E c.1.2 a.1 := by
  refine ⟨fun r => (SE_down r a rfl).2 c rfl, fun r => ?_⟩
  exact Relation.ReflTransGen.head (show SE E B (sc c) (so ⟨c.1.2, c.2.2.2⟩) from rfl) (SE_up hB r _ _)

theorem rnk_pos (kk : Ct E B → ℤ) (c : Ct E B) : 0 < rnk kk c :=
  Finset.card_pos.2 ⟨c, by simp⟩

theorem rnk_card (kk : Ct E B → ℤ) (c : Ct E B) : rnk kk c ≤ Fintype.card (Ct E B) :=
  Finset.card_le_univ _

/-- the star map -/
noncomputable def star (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    (kk : Ct E B → ℤ) (hk : ∀ c d : Ct E B, Cle T (rkk P ent) c.1.1 c.1.2 d.1.1 d.1.2 ↔ kk c ≤ kk d)
    (ki : ∀ c d, kk c = kk d → c = d) : PMap (St E B) where
  adj := sadj P
  symm := by
    rintro (_ | c | a) (_ | d | b) h
    all_goals first | exact h.elim | exact h | exact P.symm _ _ h | trivial
  M := P.M + Fintype.card (Ct E B) + 3
  pos := spos P (rnk kk)
  pos_lt := by
    rintro (_ | c | a) (_ | d | b) h
    · exact h.elim
    · have := rnk_pos kk d; have := rnk_card kk d
      show 0 < rnk kk d ∧ rnk kk d < _
      omega
    · exact h.elim
    · show 0 < 1 ∧ 1 < _
      omega
    · exact h.elim
    · show 0 < 2 ∧ 2 < _
      omega
    · exact h.elim
    · have h : d.1.2 = a.1 := h
      have := P.pos_lt a.1 d.1.1 (by rw [← h]; exact P.symm _ _ (D.adj _ _ d.2.1))
      show 0 < P.pos a.1 d.1.1 ∧ P.pos a.1 d.1.1 < _
      omega
    · have := P.pos_lt a.1 b.1 h
      show 0 < P.pos a.1 b.1 ∧ P.pos a.1 b.1 < _
      omega
  pos_inj := by
    have adj' : ∀ (a : {v // ¬ B v}) (d : Ct E B), d.1.2 = a.1 → P.adj a.1 d.1.1 := fun a d h => by
      rw [← h]; exact P.symm _ _ (D.adj _ _ d.2.1)
    rintro (_ | c | a) (_ | d | b) (_ | d' | b') h h' e
    all_goals first | exact h.elim | exact h'.elim | skip
    · have e : rnk kk d = rnk kk d' := e
      have := ki d d' (le_antisymm ((rnk_le kk d d').1 e.le) ((rnk_le kk d' d).1 e.ge))
      rw [this]
    · rfl
    · exact absurd e (show (1 : ℕ) ≠ 2 by omega)
    · exact absurd e (show (2 : ℕ) ≠ 1 by omega)
    · have h : c.1.2 = b.1 := h
      have h' : c.1.2 = b'.1 := h'
      rw [Subtype.ext (h.symm.trans h')]
    · have h : d.1.2 = a.1 := h
      have h' : d'.1.2 = a.1 := h'
      have := P.pos_inj _ _ _ (adj' a d h) (adj' a d' h') e
      rw [Subtype.ext (Prod.ext this (h.trans h'.symm))]
    · have h : d.1.2 = a.1 := h
      have := P.pos_inj _ _ _ (adj' a d h) h' e
      exact absurd d.2.2.1 (by rw [this]; exact b'.2)
    · have h' : d'.1.2 = a.1 := h'
      have := P.pos_inj _ _ _ h (adj' a d' h') e
      exact absurd d'.2.2.1 (by rw [← this]; exact b.2)
    · rw [Subtype.ext (P.pos_inj _ _ _ h h' e)]
  planar := star_planar D S hB hk ki

theorem star_dig (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    (hr : B root) (kk : Ct E B → ℤ)
    (hk : ∀ c d : Ct E B, Cle T (rkk P ent) c.1.1 c.1.2 d.1.1 d.1.2 ↔ kk c ≤ kk d)
    (ki : ∀ c d, kk c = kk d → c = d) : Dig (star D S hB kk hk ki) (SE E B) none := by
  obtain ⟨g, hg⟩ : ∃ g : St E B → ℕ, ∀ x y, SE E B x y → g x < g y := by
    refine ⟨fun x => match x with | none => 0 | some (Sum.inl _) => 1 | some (Sum.inr a) => 2 + hgt E a.1, ?_⟩
    rintro (_ | c | a) (_ | d | b) h
    all_goals first | exact h.elim | skip
    · show 0 < 1
      omega
    · show 1 < 2 + _
      omega
    · have := D.hgt_lt (show E a.1 b.1 from h)
      show 2 + _ < 2 + _
      omega
  have hg' : ∀ x y, Reach (SE E B) x y → x = y ∨ g x < g y := by
    intro x y r
    induction r with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      have := hg _ _ h
      rcases ih with rfl | ih
      · exact Or.inr this
      · exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | c | a) (_ | d | b) h
    all_goals first | exact h.elim | exact h | exact D.adj _ _ h | trivial
  · intro x h
    have := hg _ _ h; omega
  · intro a b h h'
    rcases hg' _ _ h with q | q
    · exact q
    · rcases hg' _ _ h' with q' | q'
      · exact q'.symm
      · omega
  · have out : ∀ v, Reach E root v → ∀ hv : ¬ B v, Reach (SE E B) none (so ⟨v, hv⟩) := by
      intro v r
      induction r with
      | refl => intro hv; exact absurd hr hv
      | @tail b c h1 h2 ih =>
        intro hc
        by_cases hb : B b
        · have s1 : SE E B none (sc ⟨(b, c), h2, hb, hc⟩) := trivial
          have s2 : SE E B (sc ⟨(b, c), h2, hb, hc⟩) (so ⟨c, hc⟩) := rfl
          exact (Relation.ReflTransGen.single s1).tail s2
        · exact (ih hb).tail (show SE E B (so ⟨b, hb⟩) (so ⟨c, hc⟩) from h2)
    rintro (_ | c | a)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (show SE E B none (sc c) from trivial)
    · exact out a.1 (D.src _) a.2

theorem TE.nb (D : Dig P E root) (S : TE P E root T ent) : ∃ M L : ℤ, Nb E (rkk P ent) T M L := by
  refine ⟨P.M, (Finset.univ.sup T.pre : ℕ) + 1, ⟨fun t a h => ?_, fun t => ?_⟩⟩
  · have h1 := S.rk_pos D h
    have h2 := P.pos_lt _ _ (D.adj _ _ h)
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : rkk P ent t a < P.M := by unfold rkk cw; split_ifs <;> omega
    exact_mod_cast this
  · have := Finset.le_sup (f := T.pre) (Finset.mem_univ t)
    omega

/-- **The tree relation** -/
theorem TE.rel (D : Dig P E root) (S : TE P E root T ent) (hB : ∀ u v, E u v → B v → B u)
    (hr : B root) : Cost 444 (fun (a : {v // ¬ B v}) (b : V) => ∃ c : Ct E B, Reach E c.1.2 a.1 ∧ AE T c.1.1 b) := by
  obtain ⟨M, L, N⟩ := S.nb D
  obtain ⟨kk, hkk⟩ : ∃ kk : Ct E B → ℤ, ∀ c, kk c = key T (rkk P ent) M L c.1.1 c.1.2 := ⟨_, fun _ => rfl⟩
  have hk : ∀ c d : Ct E B, Cle T (rkk P ent) c.1.1 c.1.2 d.1.1 d.1.2 ↔ kk c ≤ kk d := fun c d => by
    rw [hkk, hkk]; exact key_iff S.s N hB d.2 c.2
  have ki : ∀ c d, kk c = kk d → c = d := fun c d h => by
    rw [hkk, hkk] at h
    have := key_inj S.s N hB d.2 c.2 h
    exact Subtype.ext (Prod.ext this.1 this.2)
  obtain ⟨T1, T2, e1, e2, K, Q⟩ := (star_dig D S hB hr kk hk ki).mp (fun e v h h' => by
    match e, v, h, h' with
    | some (Sum.inl c), none, _, _ => rfl)
  -- the ports are the contacts
  have hport : ∀ e : {e : St E B // SE E B none e}, ∃ c : Ct E B, e.1 = sc c := by
    rintro ⟨_ | c | a, h⟩
    · exact h.elim
    · exact ⟨c, rfl⟩
    · exact h.elim
  choose C hC using hport
  have hC' : ∀ c : Ct E B, C ⟨sc c, trivial⟩ = c := fun c => by
    have := hC ⟨sc c, trivial⟩
    simpa using this.symm
  have rk0 : ∀ c, rkk (star D S hB kk hk ki) e1 none (sc c) = rnk kk c := by
    intro c
    unfold rkk cw; rw [Q.S.e0]; simp; rfl
  have hκ : ∀ e f, kk (C e) < kk (C f) ↔ rkk (star D S hB kk hk ki) e1 none e.1 <
      rkk (star D S hB kk hk ki) e1 none f.1 := by
    intro e f
    rw [hC e, hC f, rk0, rk0]
    have := rnk_le kk (C f) (C e)
    omega
  have good : ∀ (fe : Ct E B → ℤ) (b : V), (∀ c, fkey T M L b ≠ fe c) →
      Good (fun e => kk (C e)) (fun e => fe (C e)) (fkey T M L b) := fun fe b h e =>
    ⟨by beta_reduce; rw [hkk]; exact (key_fkey S.s N (C e).2.1 b).2.symm, h _⟩
  have c1 := Q.arms (Y := V) (fun e => kk (C e)) (fun _ => 0) hκ
    (fun e b => kk (C e) < fkey T M L b ∧ fkey T M L b < rkey T (rkk P ent) M L (C e).1.1 (C e).1.2)
    (fun Z ρ F => F.arms (fun e => by
        beta_reduce; rw [hkk]; exact (right_lam S.s N hB (C e).2 (C e).2).1) (fun e f h => by
        beta_reduce at *; rw [hkk, hkk] at h; rw [hkk]
        exact (right_lam S.s N hB (C e).2 (C f).2).2 h) (fkey T M L)
      (fun b => good (fun c => rkey T (rkk P ent) M L c.1.1 c.1.2) b fun c => (right_arm S.s N c.2.1 b).2))
  have c2 := Q.arms (Y := V) (fun e => kk (C e)) (fun _ => 0) hκ
    (fun e b => lkey' T (rkk P ent) M L (C e).1.1 (C e).1.2 < fkey T M L b ∧ fkey T M L b < kk (C e))
    (fun Z ρ F => F.arms' (fun e => by
        beta_reduce; rw [hkk]; exact (left_lam S.s N hB (C e).2 (C e).2).1) (fun e f h => by
        beta_reduce at *; rw [hkk, hkk] at h; rw [hkk]
        exact (left_lam S.s N hB (C e).2 (C f).2).2 h) (fkey T M L)
      (fun b => good (fun c => lkey' T (rkk P ent) M L c.1.1 c.1.2) b fun c => (left_arm S.s N c.2.1 b).2))
  refine ((c1.or c2).comp (fun a : {v // ¬ B v} => ⟨so a, by simp⟩) (id : V → V)).congr fun a b => ?_
  constructor
  · rintro ⟨c, h1, h2⟩
    have hr := (SE_reach hB c a).2 h1
    by_cases h : An T c.1.1 b ∧ rkk P ent c.1.1 c.1.2 ≤ rkk P ent c.1.1 (T.ch c.1.1 b)
    · have := (right_arm S.s N c.2.1 b).1.2 h
      refine Or.inl ⟨⟨sc c, trivial⟩, hr, ?_⟩
      rw [hC', hkk]; exact this
    · have := (left_arm S.s N c.2.1 b).1.2 ⟨h2, h⟩
      refine Or.inr ⟨⟨sc c, trivial⟩, hr, ?_⟩
      rw [hC', hkk]; exact this
  · rintro (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩)
    · rw [hkk] at h2
      have h1 : Reach (SE E B) e.1 (so a) := h1
      rw [hC e] at h1
      have h3 := (right_arm S.s N (C e).2.1 b).1.1 h2
      exact ⟨C e, (SE_reach hB _ a).1 h1, h3.1.1.le, h3.1.2⟩
    · rw [hkk] at h2
      have h1 : Reach (SE E B) e.1 (so a) := h1
      rw [hC e] at h1
      exact ⟨C e, (SE_reach hB _ a).1 h1, ((left_arm S.s N (C e).2.1 b).1.1 h2).1⟩

end BDP
