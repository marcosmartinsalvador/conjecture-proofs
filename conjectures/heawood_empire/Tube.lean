import conjectures.heawood_empire.Flip

/-!
# A tube between two triangles of a two-sided map

The triangles `a0 a1 a2` and `b0 b1 b2` are cut out and the hole is closed by a ring of six triangles.
This adds one handle and six new borders, and no country.  There are three ways to lay the ring.
-/

open Function

namespace HeawoodEmpire
namespace TubeTab

/-- Positions `0 .. 5` are the sides of the two triangles, `6 + 2 k` and `7 + 2 k` the two directions
of the new border `k`.  Next side in the ring. -/
def nT : Fin 3 → Fin 18 → Fin 18 := ![![8, 12, 16, 17, 13, 9, 3, 0, 7, 10, 5, 1, 11, 14, 4, 2, 15, 6], ![8, 10, 16, 17, 13, 11, 3, 0, 7, 1, 9, 12, 5, 14, 4, 2, 15, 6], ![8, 10, 14, 17, 15, 11, 3, 0, 7, 1, 9, 12, 5, 2, 13, 16, 4, 6]]
/-- The other direction of a new border. -/
def rT : Fin 18 → Fin 18 := ![0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16]
/-- An old side that starts at the same country. -/
def vT : Fin 3 → Fin 18 → Fin 6 := ![![0, 1, 2, 3, 4, 5, 0, 3, 1, 3, 1, 5, 2, 5, 2, 4, 0, 4], ![0, 1, 2, 3, 4, 5, 0, 3, 1, 3, 2, 3, 2, 5, 2, 4, 0, 4], ![0, 1, 2, 3, 4, 5, 0, 3, 1, 3, 2, 3, 2, 5, 0, 5, 0, 4]]
def su : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]
/-- The ends of the six new borders. -/
def cA : Fin 3 → Fin 6 → Fin 6 := ![![0, 1, 1, 2, 2, 0], ![0, 1, 2, 2, 2, 0], ![0, 1, 2, 2, 0, 0]]
def cB : Fin 3 → Fin 6 → Fin 6 := ![![3, 3, 5, 5, 4, 4], ![3, 3, 3, 5, 4, 4], ![3, 3, 3, 5, 5, 4]]
def con : Fin 3 → Fin 18 → List Bool := ![![[], [false, true, false, true, false], [false, false, true, false, false, true, false, false], [false, false, true, false], [false, false, true, false, false, true, false, true, false], [false, true, false, false], [false, false, true], [false, false], [false], [false, true], [false, true, false], [false, true, false, true], [false, true, false, true, false, false], [false, true, false, true, false, false, true], [false, false, true, false, false, true, false, true], [false, false, true, false, false, true, false], [false, false, true, false, false, true], [false, false, true, false, false]],
  ![[], [false, true, false], [false, false, true, false, false, true, false, false], [false, false, true, false], [false, false, true, false, false, true, false, true, false], [false, true, false, false, true, false, false], [false, false, true], [false, false], [false], [false, true], [false, true, false, false], [false, true, false, false, true], [false, true, false, false, true, false], [false, true, false, false, true, false, true], [false, false, true, false, false, true, false, true], [false, false, true, false, false, true, false], [false, false, true, false, false, true], [false, false, true, false, false]],
  ![[], [false, true, false], [false, true, false, false, true, false, true, false], [false, false, true, false], [false, false, true, false, false, true, false], [false, true, false, false, true, false, false], [false, false, true], [false, false], [false], [false, true], [false, true, false, false], [false, true, false, false, true], [false, true, false, false, true, false], [false, true, false, false, true, false, true], [false, false, true, false, false, true, false, false, true], [false, false, true, false, false, true, false, false], [false, false, true, false, false, true], [false, false, true, false, false]]]

def old (k : Fin 6) : Fin 18 := ⟨k, by omega⟩
def new (k : Fin 12) : Fin 18 := ⟨k + 6, by omega⟩
def run (s : Fin 3) : List Bool → Fin 18 → Fin 18
  | [], k => k
  | b :: l, k => run s l (if b then rT k else nT s k)
def pT (s : Fin 3) (k : Fin 18) : Fin 18 := if k.1 < 6 then k else nT s (rT k)

theorem nT3 : ∀ s k, nT s (nT s (nT s k)) = k := by decide
theorem nT_ne : ∀ s k, nT s k ≠ k := by decide
theorem rT_sq : ∀ k, rT (rT k) = k := by decide
theorem rT_old : ∀ k, rT (old k) = old k := by decide
theorem rT_new : ∀ k, ∃ l, rT (new k) = new l := by decide
theorem rT_ne : ∀ k, rT (new k) ≠ new k := by decide
theorem vT_old : ∀ s k, vT s (old k) = k := by decide
theorem vT_nold : ∀ s k, vT s (nT s (old k)) = su k := by decide
theorem vT_nnew : ∀ s k, vT s (nT s (new k)) = vT s (rT (new k)) := by decide
theorem con_run : ∀ s k, run s (con s k) 0 = k := by decide
theorem pT4 : ∀ s k, pT s (pT s (pT s (pT s k))) = old (vT s k) := by decide
theorem cA_new : ∀ s k, ∃ l, vT s (new l) = cA s k ∧ vT s (nT s (new l)) = cB s k := by decide
theorem cases18 (k : Fin 18) : (∃ i, k = old i) ∨ ∃ i, k = new i := by
  by_cases h : k.1 < 6
  · exact .inl ⟨⟨k, h⟩, rfl⟩
  · exact .inr ⟨⟨k - 6, by omega⟩, by ext; simp [new]; omega⟩

end TubeTab

open TubeTab
namespace Darts
variable {D : Type} (E : Darts D)

/-- The six old sides. -/
def osix (a b : D) : Fin 6 → D := ![a, E.nxt a, E.nxt (E.nxt a), b, E.nxt b, E.nxt (E.nxt b)]

theorem osix_nxt (a b k) : E.nxt (E.osix a b k) = E.osix a b (su k) := by
  fin_cases k <;> simp [osix, su, E.nxt3]

variable (o : Fin 6 → D)

def temb (k : Fin 18) : D ⊕ Fin 12 := if h : k.1 < 6 then .inl (o ⟨k, h⟩) else .inr ⟨k - 6, by omega⟩

@[simp] theorem temb_old (k) : temb o (old k) = .inl (o k) := by simp [temb, old]
@[simp] theorem temb_new (k) : temb o (new k) = .inr k := by simp [temb, new]

open Classical in
noncomputable def tnxt (s : Fin 3) : D ⊕ Fin 12 → D ⊕ Fin 12
  | .inl x => if h : ∃ k, o k = x then temb o (nT s (old h.choose)) else .inl (E.nxt x)
  | .inr k => temb o (nT s (new k))

def trev : D ⊕ Fin 12 → D ⊕ Fin 12
  | .inl x => .inl (E.rev x)
  | .inr k => temb o (rT (new k))

section
variable {E o} (ho : Injective o) (hn : ∀ k, E.nxt (o k) = o (su k)) (s : Fin 3)

include ho in
theorem tnxt_emb (k) : E.tnxt o s (temb o k) = temb o (nT s k) := by
  rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [temb_old, tnxt]
    have h : ∃ k, o k = o i := ⟨i, rfl⟩
    rw [dif_pos h, ho h.choose_spec]
  · rw [temb_new, tnxt]

theorem tnxt_out {x : D} (h : ∀ k, o k ≠ x) : E.tnxt o s (.inl x) = .inl (E.nxt x) := by
  rw [tnxt, dif_neg (by simpa using h)]

theorem trev_new (k) : E.trev o (temb o (new k)) = temb o (rT (new k)) := by rw [temb_new, trev]

include ho in
theorem temb_inj : Injective (temb o) := by
  intro k l h
  rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases cases18 l with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [temb_old, temb_new] at h
  · rw [ho (Sum.inl.inj h)]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [Sum.inr.inj h]

theorem tube_cases (o : Fin 6 → D) (x : D ⊕ Fin 12) : (∃ k, x = temb o k) ∨ ∃ y, x = .inl y ∧ ∀ k, o k ≠ y := by
  rcases x with x | k
  · by_cases h : ∃ k, o k = x
    · obtain ⟨k, rfl⟩ := h; exact .inl ⟨old k, by simp⟩
    · exact .inr ⟨x, rfl, by simpa using h⟩
  · exact .inl ⟨new k, by simp⟩

include hn in
theorem out_tnxt {x : D} (h : ∀ k, o k ≠ x) : ∀ k, o k ≠ E.nxt x := by
  intro k e
  have hs : ∀ k, su (su (su k)) = k := by decide
  exact h (su (su k)) (E.nxt_inj (by rw [hn, hs, e]))

include hn ho in
theorem run_const {C : Sort*} (g : D ⊕ Fin 12 → C) (h1 : ∀ x, g (E.tnxt o s x) = g x)
    (h2 : ∀ x, g (E.trev o x) = g x) (k : Fin 18) : g (temb o k) = g (temb o 0) := by
  have key : ∀ (l : List Bool) k, g (temb o (run s l k)) = g (temb o k) := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons b l ih =>
      intro k
      rw [run, ih]
      cases b
      · rw [if_neg (by simp), ← tnxt_emb ho s, h1]
      · rw [if_pos rfl]
        rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [rT_old]
        · rw [← trev_new, h2]
  rw [← key (con s k) 0, con_run]

/-- The map with the tube. -/
noncomputable def tube (ht : ∀ d, E.tw d = false) : Darts (D ⊕ Fin 12) where
  nxt := E.tnxt o s
  nxt3 := fun x => by
    rcases tube_cases o x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
    · rw [tnxt_emb ho, tnxt_emb ho, tnxt_emb ho, nT3]
    · rw [tnxt_out s h, tnxt_out s (out_tnxt hn h), tnxt_out s (out_tnxt hn (out_tnxt hn h)), E.nxt3]
  nxt_ne := fun x => by
    rcases tube_cases o x with ⟨k, rfl⟩ | ⟨y, rfl, h⟩
    · rw [tnxt_emb ho]; exact fun e => nT_ne s k (temb_inj ho e)
    · rw [tnxt_out s h]; exact fun e => E.nxt_ne y (Sum.inl.inj e)
  rev := E.trev o
  rev_rev := fun x => by
    rcases x with x | k
    · simp [trev, E.rev_rev]
    · obtain ⟨l, hl⟩ := rT_new k
      rw [trev, hl, trev_new, ← hl, rT_sq, temb_new]
  rev_ne := fun x => by
    rcases x with x | k
    · simp [trev, E.rev_ne]
    · rw [trev, ← temb_new o k]; exact fun e => rT_ne k (temb_inj ho e)
  tw := fun _ => false
  tw_rev := fun _ => rfl
  root := .inl E.root
  conn := fun g h1 h2 => by
    have rc := run_const ho hn s g h1 h2
    have h := E.conn (fun d => g (.inl d)) (fun d => by
      by_cases k : ∃ k, o k = d
      · obtain ⟨k, rfl⟩ := k
        change g (.inl (E.nxt (o k))) = g (.inl (o k))
        rw [hn, ← temb_old, ← temb_old, rc, rc (old k)]
      · have := h1 (.inl d); rwa [tnxt_out s (by simpa using k)] at this) (fun d => h2 (.inl d))
    rintro (d | k)
    · exact h d
    · rw [← temb_new o k, rc]; exact h (o 0)

variable (ht : ∀ d, E.tw d = false)
@[simp] theorem tube_nxt (x) : (tube ho hn s ht).nxt x = E.tnxt o s x := rfl
@[simp] theorem tube_rev (x) : (tube ho hn s ht).rev x = E.trev o x := rfl

variable {K : Type} {vt : D → K}

def tvt (o : Fin 6 → D) (s : Fin 3) (vt : D → K) : D ⊕ Fin 12 → K :=
  Sum.elim vt fun k => vt (o (vT s (new k)))

omit ho in
theorem tvt_emb (k) : tvt o s vt (temb o k) = vt (o (vT s k)) := by
  rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [tvt, vT_old]

include ho hn in
theorem tvt_nxt (x : D) : tvt o s vt (E.tnxt o s (.inl x)) = vt (E.nxt x) := by
  by_cases k : ∃ k, o k = x
  · obtain ⟨k, rfl⟩ := k
    rw [← temb_old, tnxt_emb ho, tvt_emb, vT_nold, hn]
  · rw [tnxt_out s (by simpa using k)]; rfl

theorem tube_tw (T : Tw E vt) : Tw (tube ho hn s ht) (tvt o s vt) := by
  refine ⟨fun _ => rfl, fun x => ?_, fun k => ?_, fun g hg => ?_⟩
  · rw [tube_nxt, tube_rev]
    rcases x with x | k
    · rw [tvt_nxt ho hn, ← T.hv]; rfl
    · rw [← temb_new o k, trev_new, tnxt_emb ho, tvt_emb, tvt_emb, vT_nnew]
  · obtain ⟨x, rfl⟩ := T.sur k; exact ⟨.inl x, rfl⟩
  · simp only [tube_nxt, tube_rev] at hg
    have p1 : ∀ k, g (temb o k) = g (temb o (pT s k)) := by
      intro k
      rcases cases18 k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [pT, if_pos (by simp [old])]
      · obtain ⟨l, hl⟩ := rT_new i
        have := hg (temb o (rT (new i)))
        rw [pT, if_neg (by simp [new]), ← tnxt_emb ho, ← this, hl, trev_new, ← hl, rT_sq]
    have cr : ∀ k, g (temb o k) = g (.inl (o (vT s k))) := by
      intro k
      rw [p1, p1, p1, p1, pT4, temb_old]
    have hh : ∀ x, g (.inl (E.rev x)) = g (.inl (E.nxt x)) := by
      intro x
      rw [show (.inl (E.rev x) : D ⊕ Fin 12) = E.trev o (.inl x) from rfl, hg]
      by_cases k : ∃ k, o k = x
      · obtain ⟨k, rfl⟩ := k
        rw [← temb_old, tnxt_emb ho, cr, vT_nold, hn]
      · rw [tnxt_out s (by simpa using k)]
    have star : ∀ x, ∃ y, tvt o s vt x = vt y ∧ g x = g (.inl y) := by
      rintro (x | k)
      · exact ⟨x, rfl, rfl⟩
      · exact ⟨o (vT s (new k)), rfl, by rw [← temb_new o k, cr]⟩
    intro x x' e
    obtain ⟨y, e1, e2⟩ := star x
    obtain ⟨y', e1', e2'⟩ := star x'
    rw [e2, e2']
    exact T.sep (fun d => g (.inl d)) hh y y' (by rw [← e1, ← e1', e])

theorem tube_ends (x : D) : ends (tube ho hn s ht) (tvt o s vt) (.inl x) = ends E vt x := by
  simp only [ends, tube_nxt, tvt_nxt ho hn]; rfl

/-- The six new borders. -/
theorem tube_new (k : Fin 6) : ∃ y, ends (tube ho hn s ht) (tvt o s vt) y = (vt (o (cA s k)), vt (o (cB s k))) := by
  obtain ⟨l, h1, h2⟩ := cA_new s k
  exact ⟨temb o (new l), by simp only [ends, tube_nxt, tnxt_emb ho, tvt_emb, h1, h2]⟩

end
end Darts
end HeawoodEmpire
