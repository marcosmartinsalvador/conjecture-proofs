import conjectures.oberwolfach_many.Cones
import conjectures.oberwolfach_many.Finite

namespace Ober

/-- A proof tree either accounts for a cell directly or partitions it
on the value of one multiplier. The family at a leaf is a proved theorem. -/
inductive Tree
  | empty
  | small
  | single (t u : ℕ)
  | leaf {a b c d : Form} (proof : Family a b c d) (counts : Cone)
  | cut (i : ℕ) (lo hi : Tree)

namespace Cone

def fixed (p : Form) := p = Form.const p.e

def singleton (q : Cone) := fixed q.a ∧ fixed q.b ∧ fixed q.c ∧ fixed q.d

instance (q : Cone) : Decidable q.singleton := by unfold singleton fixed; infer_instance

def check : Tree → Cone → Bool
  | .empty, q => decide (q.a = Form.const q.a.e ∧ q.a.e < 3)
  | .small, q => decide (q.singleton ∧ q.a.e+q.b.e+q.c.e+q.d.e ≤ 45)
  | .single t u, q => decide q.singleton && certify q.a.e q.b.e q.c.e q.d.e t u
  | @Tree.leaf a b c d _ z, q => ((Cone.mk a b c d).compose z).rows.isPerm q.rows
  | .cut i l r, q =>
    check l (q.compose (branch i false)) && check r (q.compose (branch i true))

theorem fixed_dot {p v : Form} (hp : fixed p) (e : v.e = 1) : p.dot v = p.e := by
  exact (congrArg (fun w : Form => w.dot v) hp).trans (Form.dot_const e _)

theorem check_sound {q : Cone} (t : Tree) (h : check t q = true) : Covered q := by
  induction t generalizing q with
  | empty =>
    rw [check,decide_eq_true_eq] at h
    intro v e l
    change 3 ≤ q.a.dot v at l
    rw [fixed_dot h.1 e] at l
    exact (Nat.not_lt.mpr l h.2).elim
  | small =>
    rw [check,decide_eq_true_eq] at h
    obtain ⟨⟨a,b,c,d⟩,le⟩ := h
    intro v e
    simp only [Ordered,point,fixed_dot a e,fixed_dot b e,fixed_dot c e,fixed_dot d e]
    exact fun ha hb hc hd => finite _ (Nat.zero_le _) le _ _ _ _ ha hb hc hd rfl
  | single t u =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨a,b,c,d⟩,cert⟩ := h
    intro v e
    simp only [Ordered,point,fixed_dot a e,fixed_dot b e,fixed_dot c e,fixed_dot d e]
    exact fun ha _ _ _ _ => certify_sound ha cert
  | @leaf a b c d proof z =>
    exact lift_family (w:=⟨a,b,c,d⟩) (u:=z) proof h
  | cut i l r ih jh =>
    rw [check,Bool.and_eq_true] at h
    exact split i (ih h.1) (jh h.2)

end Cone
end Ober
