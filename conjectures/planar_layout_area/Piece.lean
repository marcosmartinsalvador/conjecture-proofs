import conjectures.planar_layout_area.Shell
import conjectures.planar_layout_area.Wrap

/-! The net of pieces: every edge between different places is cut in pieces, one at each place that it visits. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

variable {N P : Type*}

/-- the edge joins different places -/
def Crs (G : SimpleGraph N) (pl : N → P) (e : Sym2 N) : Prop := ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ pl u ≠ pl v

/-- Routes: `Us e p q` says that the edge `e` goes from the place `p` to the place `q`. -/
structure Rts (G : SimpleGraph N) (pl : N → P) (Us : Sym2 N → P → P → Prop) : Prop where
  symm : ∀ e p q, Us e p q → Us e q p
  ne : ∀ e p q, Us e p q → p ≠ q
  crs : ∀ e p q, Us e p q → Crs G pl e
  conn : ∀ u v, G.Adj u v → pl u ≠ pl v → Relation.ReflTransGen (Us s(u, v)) (pl u) (pl v)

/-- nodes, and pieces of edges -/
abbrev Pc (N P : Type*) := N ⊕ (Sym2 N × P)

def pcAdj (G : SimpleGraph N) (pl : N → P) (Us : Sym2 N → P → P → Prop) : Pc N P → Pc N P → Prop
  | .inl u, .inl v => G.Adj u v ∧ pl u = pl v
  | .inl u, .inr x => Crs G pl x.1 ∧ u ∈ x.1 ∧ pl u = x.2
  | .inr x, .inl u => Crs G pl x.1 ∧ u ∈ x.1 ∧ pl u = x.2
  | .inr x, .inr y => x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (Us x.1 x.2 y.2 ∨ Us x.1 y.2 x.2)

def pcLab : Pc N P → Pc N P → Sym2 N
  | .inl u, .inl v => s(u, v)
  | .inl _, .inr x => x.1
  | .inr x, .inl _ => x.1
  | .inr x, .inr y => if x.1 = y.1 then x.1 else Classical.choice ⟨x.1⟩

theorem pcLab_comm (a b : Pc N P) : pcLab a b = pcLab b a := by
  cases a <;> cases b
  · exact Sym2.eq_swap
  · rfl
  · rfl
  · simp only [pcLab]
    split_ifs with h1 h2 h2
    · exact h1
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- the net of pieces -/
def pcs (G : SimpleGraph N) (pl : N → P) (Us : Sym2 N → P → P → Prop) : Net (Pc N P) (Sym2 N) where
  gr :=
    { Adj := pcAdj G pl Us
      symm := ⟨by
        intro a b h
        cases a <;> cases b
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h
        · exact h
        · obtain ⟨h1, h2, h3⟩ := h
          exact ⟨h1.symm, h2.symm, by rw [← h1]; exact h3.symm⟩⟩
      loopless := ⟨by
        intro a h
        cases a
        · exact G.loopless.irrefl _ h.1
        · exact h.2.1 rfl⟩ }
  lab := Sym2.lift ⟨pcLab, pcLab_comm⟩

variable {G : SimpleGraph N} {pl : N → P} {Us : Sym2 N → P → P → Prop}

theorem pcs_adj {a b : Pc N P} : (pcs G pl Us).Adj a b ↔ pcAdj G pl Us a b := Iff.rfl

theorem pcs_lab (a b : Pc N P) : (pcs G pl Us).lab s(a, b) = pcLab a b := rfl

theorem pcs_ll {u v : N} (h : G.Adj u v) (h' : pl u = pl v) : (pcs G pl Us).Adj (.inl u) (.inl v) := ⟨h, h'⟩

theorem pcs_lr {u v : N} (h : G.Adj u v) (h' : pl u ≠ pl v) : (pcs G pl Us).Adj (.inl u) (.inr (s(u, v), pl u)) := ⟨⟨u, v, rfl, h, h'⟩, Sym2.mem_mk_left _ _, rfl⟩

theorem pcs_lr' {u v : N} (h : G.Adj u v) (h' : pl u ≠ pl v) : (pcs G pl Us).Adj (.inl v) (.inr (s(u, v), pl v)) := ⟨⟨u, v, rfl, h, h'⟩, Sym2.mem_mk_right _ _, rfl⟩

theorem pcs_rr (R : Rts G pl Us) {e : Sym2 N} {p q : P} (h : Us e p q) : (pcs G pl Us).Adj (.inr (e, p)) (.inr (e, q)) := ⟨rfl, R.ne _ _ _ h, Or.inl h⟩

theorem pcs_lab_rr (e : Sym2 N) (p q : P) : (pcs G pl Us).lab s(.inr (e, p), .inr (e, q)) = e := by
  rw [pcs_lab]; simp [pcLab]

/-- the other end of an edge that joins different places -/
theorem Crs.other {e : Sym2 N} (h : Crs G pl e) {u : N} (hu : u ∈ e) : ∃ v, e = s(u, v) ∧ G.Adj u v ∧ pl u ≠ pl v := by
  obtain ⟨a, b, rfl, h1, h2⟩ := h
  rcases Sym2.mem_iff.1 hu with rfl | rfl
  · exact ⟨b, rfl, h1, h2⟩
  · exact ⟨a, Sym2.eq_swap, h1.symm, h2.symm⟩

variable [Fintype N] [Fintype P]

/-- all nodes and pieces at the places in `T` -/
def pcSet (pl : N → P) (T : Finset P) : Finset (Pc N P) := Finset.univ.filter fun x => match x with
  | .inl u => pl u ∈ T
  | .inr y => y.2 ∈ T

theorem mem_pcSet_l {T : Finset P} {u : N} : (.inl u : Pc N P) ∈ pcSet pl T ↔ pl u ∈ T := by simp [pcSet]

theorem mem_pcSet_r {T : Finset P} {y : Sym2 N × P} : (.inr y : Pc N P) ∈ pcSet pl T ↔ y.2 ∈ T := by simp [pcSet]

end PlanarLayout
