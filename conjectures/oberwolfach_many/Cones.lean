import conjectures.oberwolfach_many.Reorder

namespace Ober

/-- Four affine functions, used both to describe cells and to
give the four loop counts as functions of the free variables. -/
structure Cone where
  a : Form
  b : Form
  c : Form
  d : Form

namespace Cone

def rows (q : Cone) := [q.a,q.b,q.c,q.d]

def point (q : Cone) (v : Form) : Form :=
  ⟨q.a.dot v,q.b.dot v,q.c.dot v,q.d.dot v,1⟩

def expand (q : Cone) (r : Form) :=
  ((((q.a.mul r.a).add (q.b.mul r.b)).add (q.c.mul r.c)).add (q.d.mul r.d)).add
    (Form.const r.e)

def compose (q u : Cone) : Cone :=
  ⟨u.expand q.a,u.expand q.b,u.expand q.c,u.expand q.d⟩

def Ordered (p : Form) :=
  3 ≤ p.a → p.a ≤ p.b → p.b ≤ p.c → p.c ≤ p.d →
    ¬ (p.a = 3 ∧ p.b = 3 ∧ p.c = 3 ∧ p.d = 3) → OP p.a p.b p.c p.d

def Covered (q : Cone) := ∀ v : Form, v.e = 1 → Ordered (q.point v)

variable {v : Form} {q w u : Cone}

theorem dot_expand (h : v.e = 1) (r : Form) :
    (q.expand r).dot v = r.dot (q.point v) := by
  simp only [expand,Form.dot_add,Form.dot_mul,Form.dot_const h,point]
  simp only [Form.dot,Nat.mul_one]
  rw [Nat.mul_comm _ r.a,Nat.mul_comm _ r.b,Nat.mul_comm _ r.c,Nat.mul_comm _ r.d]

theorem point_compose (h : v.e = 1) :
    (q.compose u).point v = q.point (u.point v) := by
  simp only [compose,point,dot_expand h]

theorem lift_family (hf : Family w.a w.b w.c w.d)
    (test : (w.compose u).rows.isPerm q.rows = true) : Covered q := by
  intro v hv _ _ _ _ _
  have p := (List.isPerm_iff.mp test).map (fun r => Form.dot r v)
  simp only [rows,compose,List.map_cons,List.map_nil,dot_expand hv] at p
  exact (hf (u.point v) rfl).reorder p

/-- Remove a variable or advance it by one. -/
def axis (i j : ℕ) (step : Bool) :=
  if j = i then if step then (Form.unit j).add (Form.const 1) else Form.zero
  else Form.unit j

def branch (i : ℕ) (step : Bool) : Cone :=
  ⟨axis i 0 step,axis i 1 step,axis i 2 step,axis i 3 step⟩

theorem split (i : ℕ) (lo : Covered (q.compose (branch i false)))
    (hi : Covered (q.compose (branch i true))) : Covered q := by
  intro v he
  suffices ∃ (s : Bool) (z : Form), z.e = 1 ∧ (branch i s).point z = v by
    obtain ⟨s,z,hz,rfl⟩ := this
    have t : Covered (q.compose (branch i s)) := by cases s <;> assumption
    simpa only [point_compose hz] using t z hz
  let z : Form := ⟨if i = 0 then v.a-1 else v.a,if i = 1 then v.b-1 else v.b,
    if i = 2 then v.c-1 else v.c,if i = 3 then v.d-1 else v.d,1⟩
  refine ⟨decide (0 < v.get i), z, rfl, ?_⟩
  have one (j : ℕ) (hj : j < 4) :
      (axis i j (decide (0 < v.get i))).dot z = v.get j := by
    unfold axis
    by_cases h : j = i
    · subst i
      rw [ite_eq_left rfl]
      split
      · rename_i h
        rw [decide_eq_true_eq] at h
        rw [Form.dot_add,Form.dot_const (v:=z) rfl,Form.dot_unit]
        simp only [z,Form.get] at *

        split_ifs at * <;> omega
      rename_i h
      rw [decide_eq_true_eq] at h
      simp only [Form.dot_zero]; omega
    rw [ite_eq_right h,Form.dot_unit]
    simp only [z,Form.get]
    split_ifs <;> omega
  simp only [point,branch,one 0 (by decide),one 1 (by decide),one 2 (by decide),
    one 3 (by decide)]
  simp [Form.get]; rw [← he]

end Cone
end Ober
