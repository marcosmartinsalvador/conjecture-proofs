import conjectures.oberwolfach_many.Residues

namespace Ober.Cone

/-- The three regions in Section 5, with the primitive rays as columns. -/
def far : Cone :=
  ⟨⟨1,0,0,0,0⟩,⟨1,1,0,0,0⟩,⟨2,1,1,0,0⟩,⟨2,1,1,1,0⟩⟩

def middle : Cone :=
  ⟨⟨1,0,1,0,0⟩,⟨1,1,2,0,0⟩,⟨2,1,2,0,0⟩,⟨2,1,2,1,0⟩⟩

def near : Cone :=
  ⟨⟨1,1,1,0,0⟩,⟨1,2,1,0,0⟩,⟨1,2,2,0,0⟩,⟨1,2,2,1,0⟩⟩

theorem sufficient (hf : Covered far) (hm : Covered middle) (hn : Covered near)
    (n : ℕ) : GoodOrder n := by
  intro a b c d ha hb hc hd _ ne
  suffices Ordered ⟨a,b,c,d,1⟩ from this ha hb hc hd ne
  by_cases f : a+b ≤ c
  · have eq : far.point ⟨a,b-a,c-a-b,d-c,1⟩ = ⟨a,b,c,d,1⟩ := by
      simp [point,far,Form.dot]; omega
    rw [← eq]; exact hf _ rfl
  by_cases m : 2*a ≤ c
  · have eq : middle.point ⟨c-b,c-2*a,a+b-c,d-c,1⟩ = ⟨a,b,c,d,1⟩ := by
      simp [point,middle,Form.dot]; omega
    rw [← eq]; exact hm _ rfl
  have eq : near.point ⟨2*a-c,b-a,c-b,d-c,1⟩ = ⟨a,b,c,d,1⟩ := by
    simp [point,near,Form.dot]; omega
  rw [← eq]; exact hn _ rfl

end Ober.Cone
