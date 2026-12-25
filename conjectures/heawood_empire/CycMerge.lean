import conjectures.heawood_empire.CycTwo
import conjectures.heawood_empire.Merge

/-!
# Two-sided maps that look the same from every empire, with flips, tubes and glued borders
-/

open Function

namespace HeawoodEmpire

/-- Two-sided drawings with `n` empires, `N` countries, at most `m` to an empire, and `c` directed borders,
all empires joined. -/
def Tq (c m n N : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (E : Darts D) (L : Type) (_ : Fintype L) (vt : D → L) (lab : L → Fin n),
    Tw E vt ∧ Fintype.card D = c ∧ Fintype.card L = N ∧ (∀ i, Nat.card {l // lab l = i} ≤ m) ∧
    ∀ i j, i ≠ j → (∃ d, lab (vt d) = i ∧ lab (vt (E.nxt d)) = j) ∨ ∃ d, lab (vt d) = j ∧ lab (vt (E.nxt d)) = i

theorem Tp.tq {c m n : ℕ} (h : Tp c m n) : Tq c m n (n * m) := by
  obtain ⟨D, F, E, vt, T, h1, h2⟩ := h
  refine ⟨D, F, E, _, inferInstance, vt, Prod.fst, T, h1, by simp, fun i => ?_, h2⟩
  let ψ : {p : Fin n × Fin m // p.1 = i} ≃ Fin m :=
    ⟨fun p => p.1.2, fun k => ⟨(i, k), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by
      have h : a = i := h
      subst h; rfl, fun k => rfl⟩
  rw [Nat.card_congr ψ]; simp

/-- One more handle. -/
theorem Tq.tube {c m n N : ℕ} (h : Tq c m n N) (hc : 3 < c) : Tq (c + 12) m n N := by
  classical
  obtain ⟨D, F, E, L, FL, vt, lab, T, h1, hN, hm, h2⟩ := h
  let Q := Quot fun x y => E.nxt x = y
  let τ : D → Q := Quot.mk _
  have hτ : ∀ d, τ (E.nxt d) = τ d := fun d =>
    (Quot.sound (r := fun x y => E.nxt x = y) rfl).symm
  -- a second triangle
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D) := by
    by_contra hh
    push Not at hh
    have h3 : Finset.univ ⊆ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D) := fun x _ => hh x
    have h4 := Finset.card_le_card h3
    rw [Finset.card_univ, h1] at h4
    have := h4.trans Finset.card_le_three
    omega
  have hab : τ E.root ≠ τ b := by
    intro h
    have key : ∀ x y, E.nxt x = y → ((x ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D)) ↔
        y ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D)) := by
      rintro x _ rfl
      have i := E.nxt_inj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · simp
        · simp
        · left; exact E.nxt3 _
      · rintro (h | h | h)
        · right; right; exact i (by rw [h, E.nxt3])
        · left; exact i h
        · right; left; exact i h
    have := congrArg (Quot.lift (fun x => x ∈ ({E.root, E.nxt E.root, E.nxt (E.nxt E.root)} : Finset D))
      fun x y h => propext (key x y h)) h
    exact hb ((iff_of_eq this).mp (Finset.mem_insert_self _ _))
  obtain ⟨D', F', E', v', e, T', -, h3, -, h4, -⟩ := Darts.tubes (κ := Unit) T τ hτ (fun _ => E.root) (fun _ => b)
    (fun _ => 0) (by
      rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ h
      cases x <;> cases y <;> first | rfl | exact absurd h hab | exact absurd h.symm hab) Finset.univ
  refine ⟨D', F', E', L, FL, v', lab, T', by rw [h3, h1]; simp, hN, hm, fun i j hij => ?_⟩
  have h5 : ∀ d, v' (e d) = vt d ∧ v' (E'.nxt (e d)) = vt (E.nxt d) := fun d =>
    ⟨congrArg Prod.fst (h4 d), congrArg Prod.snd (h4 d)⟩
  rcases h2 i j hij with ⟨d, a1, a2⟩ | ⟨d, a1, a2⟩
  · exact .inl ⟨e d, by rw [(h5 d).1, a1], by rw [(h5 d).2, a2]⟩
  · exact .inr ⟨e d, by rw [(h5 d).1, a1], by rw [(h5 d).2, a2]⟩

/-- From directed borders to the map. -/
theorem Tq.possible {c m n N : ℕ} (h : Tq c m n N) : ∃ χ : ℤ, 6 * χ = 6 * N - c ∧ Possible true χ m n := by
  classical
  obtain ⟨D, F, E, L, FL, vt, lab, T, hcard, hN, hm, hj⟩ := h
  let G : D × Bool → L := fun x => vt (if x.2 then E.nxt x.1 else x.1)
  have Ge : ∀ x, G (E.toMap.e x) = G x := by
    rintro ⟨d, b⟩; cases b <;> simp [G, E.nxt3]
  have hv' : ∀ d, vt (E.nxt (E.rev d)) = vt d := fun d => by rw [← T.hv, E.rev_rev]
  have Gf : ∀ x, G (E.toMap.f x) = G x := by
    rintro ⟨d, b⟩
    cases b <;> simp [G, T.tw, T.hv, hv']
  have Gs : Surjective G := fun p => by
    obtain ⟨d, rfl⟩ := T.sur p; exact ⟨(d, false), rfl⟩
  have Ce : ∀ d, cell E.toMap.e E.toMap.f (d, true) = cell E.toMap.e E.toMap.f (E.nxt d, false) :=
    fun d => (cell_left (a := E.toMap.e) (b := E.toMap.f) (d, true)).symm
  have key : ∀ d d', vt d = vt d' →
      cell E.toMap.e E.toMap.f (d, false) = cell E.toMap.e E.toMap.f (d', false) := by
    intro d d' hd
    have := T.sep (fun x => cell E.toMap.e E.toMap.f (x, false) = cell E.toMap.e E.toMap.f (d', false))
      ?_ d d' hd
    · exact this.mpr rfl
    · intro d
      have := cell_right (a := E.toMap.e) (b := E.toMap.f) (d, true)
      rw [Darts.toMap_f, Darts.fP_apply, T.tw, Ce] at this
      exact congrArg (· = _) this
  have Gsep : ∀ x y, G x = G y → cell E.toMap.e E.toMap.f x = cell E.toMap.e E.toMap.f y := by
    have : ∀ x, cell E.toMap.e E.toMap.f x =
        cell E.toMap.e E.toMap.f (if x.2 then E.nxt x.1 else x.1, false) := by
      rintro ⟨d, b⟩; cases b
      · rfl
      · exact Ce d
    intro x y h
    rw [this x, this y]
    exact key _ _ h
  let φ : E.toMap.Country ≃ L := cellEquiv G Ge Gf Gs Gsep
  have h1 : Nat.card E.toMap.Country = N := by
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, hN]
  have h2 := E.toMap.card_border
  have h3 := E.toMap.card_corner E.toMap_tri
  have h4 : Fintype.card (D × Bool) = 2 * c := by rw [Fintype.card_prod, hcard]; simp; ring
  rw [h4] at h2 h3
  refine ⟨E.toMap.euler, ?_, D × Bool, inferInstance, E.toMap, rfl, ?_, fun C => lab (φ C), fun i => ?_, fun i j hij => ?_⟩
  · unfold SurfaceMap.euler
    rw [h1]
    push_cast
    have h2' : (2 * c : ℤ) = 4 * (Nat.card (Cells E.toMap.v E.toMap.f) : ℤ) := by exact_mod_cast h2
    have h3' : (2 * c : ℤ) = 6 * (Nat.card (Cells E.toMap.v E.toMap.e) : ℤ) := by exact_mod_cast h3
    linarith
  · refine ⟨fun _ => rfl, fun _ => ⟨fun x => x.2, ?_⟩⟩
    rintro ⟨d, b⟩
    cases b <;> simp [T.tw]
  · rw [Nat.card_congr (φ.subtypeEquiv (q := fun p : L => lab p = i) fun C => Iff.rfl)]
    exact hm i
  · have hG : ∀ x, lab (φ (E.toMap.country x)) = lab (G x) := fun x => rfl
    simp only [hG]
    rcases hj i j hij with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩
    · exact ⟨(d, false), e1, e2⟩
    · exact ⟨(d, true), e2, e1⟩


namespace Cyc
open TubeTab
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- The other side of a side. -/
def rv (d : ZMod n × S) : ZMod n × S := (d.1 + E.c d.2, E.g d.2)

/-- The joins made by flips and tubes, and by the glued borders. -/
def MadeM {ι κ μ : Type} (f : ι → ZMod n × S) (a b : κ → ZMod n × S) (s : κ → Fin 3) (w e : μ → ZMod n × S)
    (x y : ZMod n) : Prop :=
  E.Made f a b s x y ∨ ∃ i, (E.tipA (e i) = x ∧ (w i).1 = y) ∨ (E.tipA (e i) = y ∧ (w i).1 = x)

theorem MadeM.symm {ι κ μ : Type} {f : ι → ZMod n × S} {a b : κ → ZMod n × S} {s : κ → Fin 3}
    {w e : μ → ZMod n × S} {x y : ZMod n} (h : E.MadeM f a b s w e x y) : E.MadeM f a b s w e y x :=
  h.imp (Made.symm E) fun ⟨i, h⟩ => ⟨i, h.symm⟩

theorem twoM [NeZero n] [Fintype S] {M m : ℕ} {K L : Type} [Fintype L] (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (htw : ∀ s, E.tw s = false)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (kap : S → Fin M) (hv : ∀ s, kap (E.g s) = kap (E.nx s)) (hsur : Surjective kap)
    (hsep : ∀ G : S → Prop, (∀ s, G (E.g s) = G (E.nx s)) → ∀ s s', kap s = kap s' → G s = G s')
    {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (f : ι → ZMod n × S) (a b : κ → ZMod n × S)
    (s : κ → Fin 3) (w e : μ → ZMod n × S)
    (hf : Injective fun p : ι × Bool => E.tri k (if p.2 then E.rv (f p.1) else f p.1))
    (ht : Injective fun p : κ × Bool => E.tri k (if p.2 then b p.1 else a p.1))
    (hd : ∀ i j, E.tri k (f i) ≠ E.tri k (a j) ∧ E.tri k (f i) ≠ E.tri k (b j) ∧
      E.tri k (E.rv (f i)) ≠ E.tri k (a j) ∧ E.tri k (E.rv (f i)) ≠ E.tri k (b j))
    (hw : Injective fun p : μ × Fin 3 => E.tri k (![w p.1, E.rv (w p.1), e p.1] p.2))
    (hwf : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (f j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (E.rv (f j)))
    (hwt : ∀ i j l, E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (a j) ∧
      E.tri k (![w i, E.rv (w i), e i] l) ≠ E.tri k (b j))
    (hiw : Injective fun p : μ × Fin 4 => (![((e p.1).1, kap (e p.1).2), (E.tipA (w p.1), kap (E.nx (E.nx (w p.1).2))),
      ((e p.1).1 + E.c (e p.1).2, kap (E.g (e p.1).2)),
      (E.tipB (w p.1), kap (E.nx (E.nx (E.g (w p.1).2))))] p.2 : ZMod n × Fin M))
    (π : ZMod n × Fin M → L) (hπ : Surjective π) (lab : L → ZMod n) (hlab : ∀ x, lab (π x) = x.1)
    (hm : ∀ i, Nat.card {l // lab l = i} ≤ m)
    (h0 : ∀ i, π ((e i).1, kap (e i).2) = π (E.tipA (w i), kap (E.nx (E.nx (w i).2))) ∧
      π ((e i).1 + E.c (e i).2, kap (E.g (e i).2)) = π (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2)))))
    (h1 : ∀ x y, π x = π y → x = y ∨ ∃ i,
      (x = ((e i).1, kap (e i).2) ∧ y = (E.tipA (w i), kap (E.nx (E.nx (w i).2)))) ∨
      (y = ((e i).1, kap (e i).2) ∧ x = (E.tipA (w i), kap (E.nx (E.nx (w i).2)))) ∨
      (x = ((e i).1 + E.c (e i).2, kap (E.g (e i).2)) ∧ y = (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2))))) ∨
      (y = ((e i).1 + E.c (e i).2, kap (E.g (e i).2)) ∧ x = (E.tipB (w i), kap (E.nx (E.nx (E.g (w i).2))))))
    (src : ∀ i, E.MadeM f a b s w e (f i).1 ((f i).1 + E.c (f i).2))
    (srw : ∀ i, E.MadeM f a b s w e (w i).1 ((w i).1 + E.c (w i).2))
    (cov : ∀ x y, x ≠ y → (∃ s, E.c s = y - x) ∨ (∃ s, E.c s = x - y) ∨ E.MadeM f a b s w e x y) :
    Tq (n * Fintype.card S + 12 * Fintype.card κ) m n (Fintype.card L) := by
  classical
  let en : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let D := E.toDarts hconn
  let vt : ZMod n × S → ZMod n × Fin M := fun d => (d.1, kap d.2)
  have hsh : ∀ s, E.sh s = E.c s := fun s => by simp [sh, htw]
  have hrev : ∀ d, D.rev d = E.rv d := fun d => by
    simp only [D, toDarts, hsh, rv]
  have hnxt : ∀ d, D.nxt d = (d.1 + E.c d.2, E.nx d.2) := fun d => rfl
  have T : Tw D vt := by
    refine ⟨fun d => htw d.2, fun d => ?_, ?_, ?_⟩
    · simp only [vt, hrev, hnxt, hv, rv]
    · rintro ⟨i, j⟩
      obtain ⟨s, hs⟩ := hsur j
      exact ⟨(i, s), by simp [vt, hs]⟩
    · intro G g0 ⟨x, s⟩ ⟨x', s'⟩ h
      simp only [vt, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      refine hsep (fun s => G (x, s)) (fun s => ?_) s s' h
      have := g0 (x - E.c s, s)
      simpa [hrev, hnxt, rv] using this
  let τ := E.tri k
  have hτ : ∀ d, τ (D.nxt d) = τ d := fun ⟨x, s⟩ => by
    simp only [τ, tri, hnxt, hk, E.pos_nx]; congr 1; ring
  -- places of tips and corner points
  have n2 : ∀ d, D.nxt (D.nxt d) = (E.tipA d, E.nx (E.nx d.2)) := fun d => by
    simp only [hnxt, tipA]; congr 1; linear_combination E.sum d.2
  have n2r : ∀ d, D.nxt (D.nxt (D.rev d)) = (E.tipB d, E.nx (E.nx (E.g d.2))) := fun d => by
    rw [n2, hrev]; rfl
  have hpt : ∀ a b k, (D.osix a b k).1 = E.pt a b k := by
    intro a b k
    fin_cases k <;> first | rfl | simp only [Darts.osix, pt, n2] <;> rfl
  -- the glueing
  obtain ⟨E3, v3, T3, m1, m2, m3, m4, m5, m6⟩ := Darts.merge T τ hτ w e (by simpa only [hrev] using hw)
    (by
      convert hiw using 1
      funext p
      rcases p with ⟨i, k⟩
      fin_cases k
      · rfl
      · simp only [n2]; rfl
      · simp only [hrev]; rfl
      · simp only [n2r]; rfl) π hπ (fun i => by rw [n2, n2r, hrev]; exact h0 i)
    (fun x y h => by simp only [n2, n2r, hrev]; exact h1 x y h)
  -- the classes that see the three triangles of a glueing as one
  let sp : μ × Fin 3 → ZMod n × K := fun p => τ (![w p.1, E.rv (w p.1), e p.1] p.2)
  let cl : ZMod n × K → ZMod n × K := fun q => if h : ∃ p, q = sp p then τ (w h.choose.1) else q
  have cl1 : ∀ p, cl (sp p) = τ (w p.1) := fun p => by
    have h : ∃ p', sp p = sp p' := ⟨p, rfl⟩
    simp only [cl, h, dite_true]
    rw [← hw h.choose_spec]
  have cl2 : ∀ q, (∀ p, q ≠ sp p) → cl q = q := fun q h => by
    simp only [cl]; rw [dite_eq_right (by push Not; exact h)]
  have hτ3 := m6 (fun d => cl (τ d)) (fun d => by rw [hτ]) fun i => by
    rw [hrev]
    exact ⟨(cl1 (i, 1)).trans (cl1 (i, 0)).symm, (cl1 (i, 2)).trans (cl1 (i, 0)).symm⟩
  -- a triangle away from the glueings
  have away : ∀ x, (∀ p, τ x ≠ sp p) → (E3.nxt x = D.nxt x ∧ v3 x = π (vt x)) := fun x hx =>
    m1 x fun i => by rw [hrev]; exact ⟨hx (i, 0), hx (i, 1), hx (i, 2)⟩
  have away2 : ∀ x, (∀ p, τ x ≠ sp p) → (E3.nxt (E3.nxt x) = D.nxt (D.nxt x) ∧
      v3 (E3.nxt x) = π (vt (D.nxt x)) ∧ v3 (E3.nxt (E3.nxt x)) = π (vt (D.nxt (D.nxt x)))) := fun x hx => by
    have h1 := away x hx
    have h2 := away (D.nxt x) (by rw [hτ]; exact hx)
    have h3 := away (D.nxt (D.nxt x)) (by rw [hτ, hτ]; exact hx)
    rw [h1.1, h2.1]; exact ⟨rfl, h2.2, h3.2⟩
  have af : ∀ i p, τ (f i) ≠ sp p := fun i p => ((hwf p.1 i p.2).1).symm
  have af' : ∀ i p, τ (E.rv (f i)) ≠ sp p := fun i p => ((hwf p.1 i p.2).2).symm
  have aa : ∀ i p, τ (a i) ≠ sp p := fun i p => ((hwt p.1 i p.2).1).symm
  have ab : ∀ i p, τ (b i) ≠ sp p := fun i p => ((hwt p.1 i p.2).2).symm
  have rf : ∀ i, E3.rev (f i) = E.rv (f i) := fun i => by
    rw [m2, hrev]
    intro j
    refine ⟨fun h => af i (j, 0) (by rw [h]; rfl), fun h => af i (j, 1) (by rw [h, hrev]; rfl),
      fun h => af i (j, 2) (by rw [h]; rfl), fun h => af' i (j, 2) ?_⟩
    rw [h, ← hrev, D.rev_rev]; rfl
  have ho : ∀ i k, E3.osix (a i) (b i) k = D.osix (a i) (b i) k ∧
      v3 (D.osix (a i) (b i) k) = π (vt (D.osix (a i) (b i) k)) := by
    intro i k
    have a1 := away _ (aa i)
    have a2 := away2 _ (aa i)
    have b1 := away _ (ab i)
    have b2 := away2 _ (ab i)
    rw [a1.1] at a2
    rw [b1.1] at b2
    fin_cases k
    · exact ⟨rfl, a1.2⟩
    · exact ⟨a1.1, a2.2.1⟩
    · have h1 : E3.nxt (E3.nxt (a i)) = D.nxt (D.nxt (a i)) := by rw [a1.1, a2.1]
      have h2 := a2.2.2
      rw [a2.1] at h2
      exact ⟨h1, h2⟩
    · exact ⟨rfl, b1.2⟩
    · exact ⟨b1.1, b2.2.1⟩
    · have h1 : E3.nxt (E3.nxt (b i)) = D.nxt (D.nxt (b i)) := by rw [b1.1, b2.1]
      have h2 := b2.2.2
      rw [b2.1] at h2
      exact ⟨h1, h2⟩
  obtain ⟨D', F', E', vt', T', hc, o1, o2, o3⟩ := Darts.surgery T3 (fun d => cl (τ d)) hτ3 f a b s
    (by
      convert hf using 1
      funext p
      rcases p with ⟨i, _ | _⟩
      · exact cl2 _ (af i)
      · simp only [if_true, rf]; exact cl2 _ (af' i))
    (by
      convert ht using 1
      funext p
      rcases p with ⟨i, _ | _⟩
      · exact cl2 _ (aa i)
      · exact cl2 _ (ab i))
    (fun i j => by
      rw [rf, cl2 _ (af i), cl2 _ (af' i), cl2 _ (aa j), cl2 _ (ab j)]
      exact hd i j)
  refine ⟨D', F', E', L, inferInstance, vt', fun l => en (lab l), T', by rw [hc, Fintype.card_prod, ZMod.card], rfl,
    fun i => ?_, ?_⟩
  · have := hm (en.symm i)
    rwa [show {l // en (lab l) = i} = {l // lab l = en.symm i} from by
      congr 1; funext l; exact propext en.apply_eq_iff_eq_symm_apply]
  -- the joins
  let J : ZMod n → ZMod n → Prop := fun x y => ∃ d, lab (vt' d) = x ∧ lab (vt' (E'.nxt d)) = y
  have hends : ∀ {d p q}, ends E' vt' d = (p, q) → J (lab p) (lab q) := fun {d p q} h =>
    ⟨d, by rw [show vt' d = _ from congrArg Prod.fst h], by rw [show vt' (E'.nxt d) = _ from congrArg Prod.snd h]⟩
  have made : ∀ x y, E.MadeM f a b s w e x y → J x y ∨ J y x := by
    rintro x y ((⟨i, h⟩ | ⟨j, l, h⟩) | ⟨i, h⟩)
    · obtain ⟨d, hd⟩ := o2 i
      rw [rf, (away2 _ (af i)).2.2, (away2 _ (af' i)).2.2] at hd
      have := hends hd
      rw [hlab, hlab, ← hrev, n2, n2r] at this
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; rw [← h3, ← h4]; exact this
      · right; rw [← h3, ← h4]; exact this
    · obtain ⟨d, hd⟩ := o3 j l
      rw [(ho _ _).1, (ho _ _).1, (ho _ _).2, (ho _ _).2] at hd
      have := hends hd
      rw [hlab, hlab] at this
      simp only [vt, hpt] at this
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; rw [← h3, ← h4]; exact this
      · right; rw [← h3, ← h4]; exact this
    · obtain ⟨d, hd⟩ := o1 (e i) fun j => ⟨fun h => af j (i, 2) (by rw [← h]; rfl), fun h => af' j (i, 2) (by rw [← rf, ← h]; rfl)⟩
      rw [m4] at hd
      have := hends hd
      rw [hlab, hlab, n2] at this
      rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; rw [← h3, ← h4]; exact this
      · right; rw [← h3, ← h4]; exact this
  -- joins of the base drawing
  have base : ∀ x z, J x (x + E.c z) ∨ J (x + E.c z) x := by
    intro x z
    have back : ∀ d : ZMod n × S, E.MadeM f a b s w e d.1 (d.1 + E.c d.2) → (x, z) = D.rev d →
        J x (x + E.c z) ∨ J (x + E.c z) x := by
      intro d hd h
      rw [hrev] at h
      have hx : x = d.1 + E.c d.2 := congrArg Prod.fst h
      have hs : z = E.g d.2 := congrArg Prod.snd h
      have hy : x + E.c z = d.1 := by rw [hx, hs, E.c_g0 _ (htw _)]; ring
      rw [hy, hx]
      exact made _ _ (MadeM.symm E hd)
    by_cases h : ∃ i, (x, z) = f i ∨ (x, z) = D.rev (f i)
    · obtain ⟨i, h | h⟩ := h
      · have := src i
        rw [← h] at this
        exact made _ _ this
      · exact back _ (src i) h
    push Not at h
    by_cases h' : ∃ i, (x, z) = w i ∨ (x, z) = D.rev (w i)
    · obtain ⟨i, h' | h'⟩ := h'
      · have := srw i
        rw [← h'] at this
        exact made _ _ this
      · exact back _ (srw i) h'
    push Not at h'
    have hf' : ∀ y, (∀ i, y ≠ f i ∧ y ≠ D.rev (f i)) → ∀ i, y ≠ f i ∧ y ≠ E3.rev (f i) := fun y hy i => by
      rw [rf, ← hrev]; exact hy i
    by_cases h2 : ∃ i, (x, z) = e i
    · obtain ⟨i, h2⟩ := h2
      obtain ⟨y, hy⟩ := o1 (w i) fun j => ⟨fun h => af j (i, 0) (by rw [← h]; rfl), fun h => af' j (i, 0) (by rw [← rf, ← h]; rfl)⟩
      rw [m5] at hy
      have := hends hy
      have e1 := congrArg lab (h0 i).1
      have e2 := congrArg lab (h0 i).2
      rw [hlab, hlab] at e1 e2
      rw [hlab, hlab, n2, n2r] at this
      simp only [vt] at this
      simp only at e1 e2
      rw [← e1, ← e2, ← h2] at this
      exact .inl this
    push Not at h2
    obtain ⟨y, hy⟩ := o1 (x, z) (hf' _ h)
    rw [m3 _ fun i => ⟨(h' i).1, (h' i).2, h2 i⟩] at hy
    have := hends hy
    rw [hlab, hlab] at this
    exact .inl this
  have fin : ∀ {x y}, J x y → ∃ d, en (lab (vt' d)) = en x ∧ en (lab (vt' (E'.nxt d))) = en y :=
    fun ⟨d, h, h'⟩ => ⟨d, by rw [h], by rw [h']⟩
  intro i j hij
  obtain ⟨x, rfl⟩ := en.surjective i
  obtain ⟨y, rfl⟩ := en.surjective j
  refine Or.imp fin fin ?_
  rcases cov x y (fun h => hij (by rw [h])) with ⟨s, hs⟩ | ⟨s, hs⟩ | h
  · have := base x s
    rwa [hs, add_sub_cancel] at this
  · have := base y s
    rw [hs, add_sub_cancel] at this
    exact this.symm
  · exact made x y h

end Cyc
end HeawoodEmpire
