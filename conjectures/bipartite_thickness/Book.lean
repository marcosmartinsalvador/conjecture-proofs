import conjectures.bipartite_thickness.Layout

namespace BT

def Covers (L : ℕ → Drawing) (m n k : ℕ) :=
  (∀ i < k, (L i).Valid m n) ∧
  ∀ x < m, ∀ y < n, ∃ i < k, ∃ p, (L i).edge x y p

theorem Covers.partition {L : ℕ → Drawing} {m n k N : ℕ}
    (h : Covers L m N k) (hn : n ≤ N) : Partition m n k := by
  have he : ∀ x : Fin m, ∀ y : Fin n,
      ∃ t : Fin k × Bool, (L t.1.val).edge x.val y.val t.2 := by
    intro x y
    obtain ⟨i,hi,p,hp⟩ := h.2 x x.isLt y (lt_of_lt_of_le y.isLt hn)
    exact ⟨(⟨i,hi⟩,p),hp⟩
  choose f hf using he
  refine ⟨L,f,?_,hf⟩
  intro i hi
  obtain ⟨a,b,c,d⟩ := h.1 i hi
  exact ⟨a,b,fun y hy w hw => c y (by omega) w (by omega),
    fun x hx y hy z hz w hw => d x hx y (by omega) z hz w (by omega)⟩

theorem Noncross.flip {a b c d : Pos} (ha : a.2 > 0) (hc : c.2 > 0)
    (hb : b.2 = 0) (hd : d.2 = 0) (h : Noncross a b c d) : Noncross c d a b := by
  simp only [Noncross, Between, Before, Prod.ext_iff] at h ⊢
  omega

/-- A path row occupies a slot between consecutive columns. On the first
page nothing on that page begins inside the short edge to its left. -/
theorem short_left {a c : Pos} {v : ℕ} (ha : a.2 > 0) (_hc : c.2 > 0)
    (sep : a.1 = c.1 → a.2 ≤ c.2 ∨ v = a.1) :
    Noncross a (a.1,0) c (v,0) := by
  simp [Noncross,Between,Before,Prod.ext_iff]
  omega

theorem short_right {a c : Pos} {w v N : ℕ} (ha : a.2 > 0) (hc : c.2 > 0)
    (hw : w = a.1+1 ∨ (a.1+1 = N ∧ w = 0)) (cv : c.1 < N) (vv : v < N)
    (sep : a.1 = c.1 → c.2 ≤ a.2 ∨ v = w) :
    Noncross a (w,0) c (v,0) := by
  simp [Noncross,Between,Before,Prod.ext_iff]
  omega

/-- A spoke from a fan centre to a column of its sector does not cross
a spoke with both ends outside the sector's interior. -/
theorem sector {a c : Pos} {v w e : ℕ} (ha : a.2 > 0) (hc : c.2 > 0)
    (h : (a.1 < e ∧ a.1 ≤ v ∧ v ≤ e ∧ (c.1 < a.1 ∨ e ≤ c.1) ∧
        (w ≤ a.1 ∨ e ≤ w)) ∨
      (e < a.1 ∧ (a.1 ≤ v ∨ v ≤ e) ∧ e ≤ c.1 ∧ c.1 < a.1 ∧ e ≤ w ∧ w ≤ a.1)) :
    Noncross a (v,0) c (w,0) := by
  simp [Noncross,Between,Before,Prod.ext_iff]
  omega

end BT
