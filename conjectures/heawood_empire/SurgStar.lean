import conjectures.heawood_empire.FlipG
import conjectures.heawood_empire.Cyclic

/-!
# Flips, and then stars: the one-sided map at the end
-/

open Function

namespace HeawoodEmpire
namespace Darts
variable {D Q ι κ : Type}

/-- A side of each of the four triangles of the star round the triangle of `d`. -/
def quad (E : Darts D) (d : D) : Fin 4 → D := ![d, E.rev d, E.rev (E.nxt (E.nxt d)), E.rev (E.nxt d)]
/-- The three sides of a triangle. -/
def adv (E : Darts D) (d : D) : Fin 3 → D := ![d, E.nxt d, E.nxt (E.nxt d)]

/-- Flips and stars together. -/
theorem flipStar [Fintype D] [Fintype ι] [Fintype κ] [Nonempty κ] {E : Darts D} {m n : ℕ} {vt : D → Fin n × Fin m}
    (T : Tg E vt) (τ : D → Q) (hτ : ∀ d, τ (E.nxt d) = τ d) (f : ι → D) (htw : ∀ i, E.tw (f i) = false)
    (a : κ → D)
    (hf : Injective fun p : ι × Bool => τ (if p.2 then E.rev (f p.1) else f p.1))
    (hs : Injective fun p : κ × Fin 4 => τ (E.quad (a p.1) p.2))
    (hd : ∀ i j l, τ (f i) ≠ τ (E.quad (a j) l) ∧ τ (E.rev (f i)) ≠ τ (E.quad (a j) l))
    (hj : ∀ i j, i ≠ j →
      (∃ x, (∀ i, x ≠ f i ∧ x ≠ E.rev (f i)) ∧
        ((vt x).1 = i ∧ (vt (E.nxt x)).1 = j ∨ (vt x).1 = j ∧ (vt (E.nxt x)).1 = i)) ∨
      (∃ x, ((∃ i, x = f i) ∨ ∃ i l, x = E.adv (a i) l) ∧
        ((vt (E.nxt (E.nxt x))).1 = i ∧ (vt (E.nxt (E.nxt (E.rev x)))).1 = j ∨
          (vt (E.nxt (E.nxt x))).1 = j ∧ (vt (E.nxt (E.nxt (E.rev x)))).1 = i))) :
    ∃ χ : ℤ, 12 * χ = 12 * (m * n) - (2 * Fintype.card D + 12 * Fintype.card κ) ∧ Possible false χ m n := by
  classical
  obtain ⟨E1, v1, T1, r1, ro1, t1, n1, s1, o1⟩ := flipsG T τ hτ f htw hf Finset.univ
  -- the triangles of the stars are not touched by the flips
  have ka : ∀ j l x, τ x = τ (E.quad (a j) l) → E1.nxt x = E.nxt x ∧ v1 x = vt x := fun j l x hx =>
    n1 x fun i _ => ⟨by rw [hx]; exact (hd i j l).1.symm, by rw [hx]; exact (hd i j l).2.symm⟩
  have q0 : ∀ j, E1.nxt (a j) = E.nxt (a j) := fun j => (ka j 0 _ rfl).1
  have q1 : ∀ j, E1.nxt (E.nxt (a j)) = E.nxt (E.nxt (a j)) := fun j => (ka j 0 _ (hτ _)).1
  have hq : ∀ j, E1.quad (a j) = E.quad (a j) := fun j => by simp only [quad, r1, q0, q1]
  let Q' := Quot fun x y => E1.nxt x = y
  let τ' : D → Q' := Quot.mk _
  have hτ' : ∀ d, τ' (E1.nxt d) = τ' d := fun d =>
    (Quot.sound (r := fun x y => E1.nxt x = y) rfl).symm
  have back : ∀ j l x, τ' x = τ' (E.quad (a j) l) → τ x = τ (E.quad (a j) l) := by
    intro j l x h
    have ab : ∀ z, τ z = τ (E.quad (a j) l) → E1.nxt z = E.nxt z := fun z hz => (ka j l z hz).1
    have key : ∀ x y, E1.nxt x = y → (τ x = τ (E.quad (a j) l) ↔ τ y = τ (E.quad (a j) l)) := by
      rintro x _ rfl
      constructor
      · intro hx; rw [ab x hx, hτ, hx]
      · intro hx
        have h1 := ab _ hx
        have h2 : τ (E1.nxt (E1.nxt x)) = τ (E.quad (a j) l) := by rw [h1, hτ, hx]
        have h3 := ab _ h2
        rw [E1.nxt3] at h3
        rw [h3, hτ, h2]
    have := congrArg (Quot.lift (fun x => τ x = τ (E.quad (a j) l)) fun x y h => propext (key x y h)) h
    exact this.mpr rfl
  have hs' : Injective fun p : κ × Fin 4 => τ' (E1.quad (a p.1) p.2) := by
    intro p p' h
    simp only [hq] at h
    exact hs (back p'.1 p'.2 _ h)
  have hl : ∀ d, [d, E1.rev d, E1.rev (E1.nxt (E1.nxt d)), E1.rev (E1.nxt d)] = List.ofFn (E1.quad d) := fun d => by
    simp [quad, List.ofFn_succ]
  have hvv := T1.hv
  simp only [Resp, ends, ov] at hvv
  let L := (Finset.univ : Finset κ).toList.map a
  have hLm : ∀ j, a j ∈ L := fun j => List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ j))
  obtain ⟨χ, h1, h2⟩ := E1.possible τ' (m := m) (n := n) hτ' v1
    (fun d h => by have := hvv d; rw [h] at this; exact congrArg Prod.fst this)
    (fun d h => by have := hvv d; rw [h] at this; exact congrArg Prod.fst this)
    (fun d h => by have := hvv d; rw [h] at this; exact congrArg Prod.snd this)
    T1.sur
    (fun g g0 g1 g2 d d' h => T1.sep g (fun x => by
      simp only [ends, ov]
      rcases hx : E1.tw x
      · have := g0 (E1.rev x) (by rw [E1.tw_rev, hx])
        rw [E1.rev_rev] at this
        rw [g0 x hx, ← this]; rfl
      · rw [g1 x hx, g2 x hx]; rfl) d d' h)
    L
    (by
      intro d hd'
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd'
      rw [hl, List.map_ofFn, List.nodup_ofFn]
      intro l l' h
      exact congrArg Prod.snd (@hs' (j, l) (j, l') h))
    (by
      rw [List.pairwise_map]
      refine (Finset.nodup_toList _).imp fun {j j'} hne x hx y hy => ?_
      rw [hl] at hx hy
      obtain ⟨l, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      obtain ⟨l', rfl⟩ := (List.mem_ofFn' _ _).1 hy
      exact fun h => hne (congrArg Prod.fst (@hs' (j, l) (j', l') h)))
    (.inl fun h => by
      obtain ⟨j⟩ := ‹Nonempty κ›
      have := hLm j
      rw [h] at this; cases this)
    (by
      intro i j hij
      rcases hj i j hij with ⟨x, hx, h⟩ | ⟨x, ⟨u, rfl⟩ | ⟨u, l, rfl⟩, h⟩
      · have h3 := o1 x fun i _ => hx i
        have h4 : v1 x = vt x := congrArg Prod.fst h3
        have h5 : v1 (E1.nxt x) = vt (E.nxt x) := congrArg Prod.snd h3
        rcases h with h | h
        · exact .inl ⟨x, by rw [h4, h5]; exact h⟩
        · exact .inr (.inl ⟨x, by rw [h4, h5]; exact h⟩)
      · have h3 := s1 u (Finset.mem_univ _)
        have h4 : v1 (f u) = _ := congrArg Prod.fst h3
        have h5 : v1 (E1.nxt (f u)) = _ := congrArg Prod.snd h3
        rcases h with h | h
        · exact .inl ⟨f u, by rw [h4, h5]; exact h⟩
        · exact .inr (.inl ⟨f u, by rw [h4, h5]; exact h⟩)
      · refine .inr (.inr ⟨a u, hLm u, E.adv (a u) l, ?_, ?_⟩)
        · rw [q0, q1]; fin_cases l <;> simp [adv]
        · have m1 : ∀ x, τ x = τ (a u) → E1.nxt (E1.nxt x) = E.nxt (E.nxt x) ∧ v1 (E.nxt (E.nxt x)) = vt (E.nxt (E.nxt x)) := by
            intro x hx
            rw [(ka u 0 x hx).1, (ka u 0 _ (by rw [hτ]; exact hx)).1]
            exact ⟨rfl, (ka u 0 _ (by rw [hτ, hτ]; exact hx)).2⟩
          have m2 : ∀ x l, x = E.quad (a u) l → E1.nxt (E1.nxt x) = E.nxt (E.nxt x) ∧ v1 (E.nxt (E.nxt x)) = vt (E.nxt (E.nxt x)) := by
            rintro x l rfl
            rw [(ka u l _ rfl).1, (ka u l _ (hτ _)).1]
            exact ⟨rfl, (ka u l _ (by rw [hτ, hτ])).2⟩
          have a1 := m1 (E.adv (a u) l) (by fin_cases l <;> simp [adv, hτ])
          have a2 := m2 (E.rev (E.adv (a u) l)) (![1, 3, 2] l) (by fin_cases l <;> rfl)
          rw [r1, a1.1, a1.2, a2.1, a2.2]
          exact h)
  refine ⟨χ, ?_, h2⟩
  rw [h1]
  simp [L]

end Darts

namespace Cyc
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- The two tips over a side, in the two triangles. -/
def tA (d : ZMod n × S) : ZMod n := d.1 - E.c (E.nx (E.nx d.2))
def tB (d : ZMod n × S) : ZMod n := d.1 + E.sh d.2 - E.c (E.nx (E.nx (E.g d.2)))
def ot (d : ZMod n × S) : ZMod n × S := (d.1 + E.sh d.2, E.g d.2)
def ad (d : ZMod n × S) : Fin 3 → ZMod n × S :=
  ![d, (d.1 + E.c d.2, E.nx d.2), (d.1 + E.c d.2 + E.c (E.nx d.2), E.nx (E.nx d.2))]
def qu (d : ZMod n × S) : Fin 4 → ZMod n × S := ![d, E.ot d, E.ot (E.ad d 2), E.ot (E.ad d 1)]
/-- The triangle of a directed border. -/
def tr {K : Type} (k : S → K) (d : ZMod n × S) : ZMod n × K := (d.1 - E.pos d.2, k d.2)

/-- The joins made by flips and stars. -/
def Mk {ι κ : Type} (f : ι → ZMod n × S) (a : κ → ZMod n × S) (x y : ZMod n) : Prop :=
  ∃ d, ((∃ i, d = f i) ∨ ∃ i l, d = E.ad (a i) l) ∧ (E.tA d = x ∧ E.tB d = y ∨ E.tA d = y ∧ E.tB d = x)

theorem Mk.symm {ι κ : Type} {f : ι → ZMod n × S} {a : κ → ZMod n × S} {x y : ZMod n}
    (h : E.Mk f a x y) : E.Mk f a y x := by
  obtain ⟨d, h1, h2⟩ := h; exact ⟨d, h1, h2.symm⟩

theorem flipStar [NeZero n] [Fintype S] {m : ℕ} {K : Type} (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin m)
    (hv0 : ∀ s, E.tw s = false → kap (E.g s) = kap (E.nx s))
    (hv1 : ∀ s, E.tw s = true → kap (E.g s) = kap s)
    (hv2 : ∀ s, E.tw s = true → kap (E.nx (E.g s)) = kap (E.nx s))
    (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, E.tw s = false → G (E.g s) = G (E.nx s)) →
      (∀ s, E.tw s = true → G (E.g s) = G s) →
      (∀ s, E.tw s = true → G (E.nx (E.g s)) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] (f : ι → ZMod n × S) (htw : ∀ i, E.tw (f i).2 = false)
    (a : κ → ZMod n × S)
    (hf : Injective fun p : ι × Bool => E.tr k (if p.2 then E.ot (f p.1) else f p.1))
    (hs : Injective fun p : κ × Fin 4 => E.tr k (E.qu (a p.1) p.2))
    (hd : ∀ i j l, E.tr k (f i) ≠ E.tr k (E.qu (a j) l) ∧ E.tr k (E.ot (f i)) ≠ E.tr k (E.qu (a j) l))
    (src : ∀ i, E.Mk f a (f i).1 ((f i).1 + E.c (f i).2))
    (cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y) ∨ E.Mk f a x y) :
    ∃ χ : ℤ, 12 * χ = 12 * (m * n) - (2 * (n * Fintype.card S) + 12 * Fintype.card κ) ∧ Possible false χ m n := by
  classical
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let D := E.toDarts hconn
  let vt : ZMod n × S → Fin n × Fin m := fun d => (e d.1, kap d.2)
  have hrev : ∀ d, D.rev d = E.ot d := fun d => rfl
  have hnxt : ∀ d, D.nxt d = (d.1 + E.c d.2, E.nx d.2) := fun d => rfl
  have htwd : ∀ d, D.tw d = E.tw d.2 := fun d => rfl
  have hv0' : ∀ s, E.tw s = false → kap (E.nx (E.g s)) = kap s := fun s h => by
    rw [← hv0 (E.g s) (by rw [E.tw_g, h]), E.g_g]
  have T : Tg D vt := by
    refine ⟨fun ⟨x, s⟩ => ?_, ?_, ?_⟩
    · simp only [ends, ov, vt, hrev, hnxt, htwd, ot]
      rcases h : E.tw s
      · simp [sh, h, hv0 s h, hv0' s h, E.c_g0 s h]
      · simp [sh, h, hv1 s h, hv2 s h, E.c_g1 s h]
    · rintro ⟨i, j⟩
      obtain ⟨s, hs⟩ := hsur j
      exact ⟨(e.symm i, s), by simp [vt, hs]⟩
    · intro G g0 ⟨x, s⟩ ⟨x', s'⟩ h
      simp only [vt, Prod.mk.injEq, e.injective.eq_iff] at h
      obtain ⟨rfl, h⟩ := h
      refine hsep (fun s => G (x, s)) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) s s' h
      · have := congrArg Prod.fst (g0 (x - E.c s, s))
        simpa [ends, ov, hrev, hnxt, htwd, ot, sh, hs] using this
      · have := congrArg Prod.fst (g0 (x, s))
        simpa [ends, ov, hrev, hnxt, htwd, ot, sh, hs] using this
      · have := congrArg Prod.snd (g0 (x - E.c s, s))
        simpa [ends, ov, hrev, hnxt, htwd, ot, sh, hs, E.c_g1 s hs] using this
  have hτ : ∀ d, E.tr k (D.nxt d) = E.tr k d := fun ⟨x, s⟩ => by
    simp only [tr, hnxt, hk, E.pos_nx]; congr 1; ring
  have hqu : ∀ d, D.quad d = E.qu d := fun d => rfl
  have had : ∀ d, D.adv d = E.ad d := fun d => rfl
  have n2 : ∀ d, (D.nxt (D.nxt d)).1 = E.tA d := fun d => by
    simp only [hnxt, tA]; linear_combination E.sum d.2
  have n2r : ∀ d, (D.nxt (D.nxt (D.rev d))).1 = E.tB d := fun d => by
    rw [n2, hrev]; rfl
  have main := D.flipStar T (E.tr k) hτ f (fun i => htw i) a hf hs hd (by
    have made : ∀ x y, E.Mk f a x y → ∃ z, ((∃ i, z = f i) ∨ ∃ i l, z = D.adv (a i) l) ∧
        ((vt (D.nxt (D.nxt z))).1 = e x ∧ (vt (D.nxt (D.nxt (D.rev z)))).1 = e y ∨
          (vt (D.nxt (D.nxt z))).1 = e y ∧ (vt (D.nxt (D.nxt (D.rev z)))).1 = e x) := by
      rintro x y ⟨d, h1, h2⟩
      refine ⟨d, h1, ?_⟩
      simp only [vt, n2, n2r, e.injective.eq_iff]
      exact h2
    have base : ∀ x s, (∃ z, (∀ i, z ≠ f i ∧ z ≠ D.rev (f i)) ∧
        ((vt z).1 = e x ∧ (vt (D.nxt z)).1 = e (x + E.c s) ∨ (vt z).1 = e (x + E.c s) ∧ (vt (D.nxt z)).1 = e x)) ∨
        E.Mk f a x (x + E.c s) := by
      intro x s
      by_cases h : ∃ i, (x, s) = f i ∨ (x, s) = D.rev (f i)
      · refine .inr ?_
        obtain ⟨i, h | h⟩ := h
        · have := src i
          rwa [← h] at this
        · have h1 := src i
          rw [hrev, ot] at h
          have hx : x = (f i).1 + E.sh (f i).2 := congrArg Prod.fst h
          have hs : s = E.g (f i).2 := congrArg Prod.snd h
          have hx' : x = (f i).1 + E.c (f i).2 := by rw [hx, sh, htw]; rfl
          have hy : x + E.c s = (f i).1 := by rw [hx', hs, E.c_g0 _ (htw i)]; ring
          rw [hy, hx']
          exact Mk.symm E h1
      · push_neg at h
        exact .inl ⟨(x, s), h, .inl ⟨rfl, rfl⟩⟩
    intro i j hij
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rcases cov x y (fun h => hij (by rw [h])) with ⟨s, hs⟩ | ⟨s, hs⟩ | h
    · have := base x s
      rw [hs, add_sub_cancel] at this
      exact this.imp id (made x y)
    · have := base y s
      rw [hs, add_sub_cancel] at this
      exact this.imp (fun ⟨z, h1, h2⟩ => ⟨z, h1, h2.symm⟩) fun h => made x y (Mk.symm E h)
    · exact .inr (made x y h))
  obtain ⟨χ, h1, h2⟩ := main
  refine ⟨χ, ?_, h2⟩
  rw [h1, Fintype.card_prod, ZMod.card]; push_cast; ring

end Cyc
end HeawoodEmpire
