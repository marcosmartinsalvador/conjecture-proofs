import conjectures.oberwolfach_3_4.Transport
import conjectures.oberwolfach_3_4.Impossibility
import conjectures.oberwolfach_3_4.Orbits

/-! The two lists without a plan. -/

namespace Ober

theorem not_four_threes : ¬ OP [3,3,3,3] :=
  Twelve.exclude Twelve.reps Twelve.orbits Twelve.search

theorem same_table {l : List ℕ} (hl : l.length = 3) {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l)
    (ne : x ≠ y) : (x,y) ∈ circle l := by
  match l, hl with
  | [a,b,c], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    simp only [circle, path, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    grind

/-- Of three diners at one table, two sat together the night before. -/
theorem not_two_threes : ¬ OP [3,3] := by
  rintro ⟨days,_,len,seats,_,nd,_⟩
  change days.length = 2 at len
  obtain ⟨S,T,rfl⟩ := List.length_eq_two.mp len
  have hS := seats S (by simp)
  have hT := seats T (by simp)
  have two {V : Night} (h : Seating [3,3] V) :
      ∃ A B, V = [A,B] ∧ A.length = 3 ∧ B.length = 3 := by
    obtain ⟨h,_⟩ := h
    match V with
    | [A,B] => simp at h; exact ⟨A,B,rfl,h.1,h.2⟩
    | [] | [_] | _::_::_::_ => simp at h
  obtain ⟨A,B,rfl,hA,hB⟩ := two hS
  obtain ⟨C,D,rfl,hC,hD⟩ := two hT
  have ndT : [C,D].flatten.Nodup := hT.2.nodup_iff.mpr List.nodup_range
  have there {x : ℕ} (hx : x ∈ C) : x ∈ A ∨ x ∈ B := by
    have : x ∈ [A,B].flatten :=
      hS.2.mem_iff.mpr (hT.2.mem_iff.mp (by simp [hx]))
    simpa using this
  have apart {x y : ℕ} (h : (x,y) ∈ sides [A,B]) (h' : (x,y) ∈ circle C) : False := by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil] at nd
    exact (List.nodup_append.mp nd).2.2 _ h _ (by simp [sides, h']) rfl
  match C, hC with
  | [x,y,z], hC =>
    have d : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      simp at ndT; grind
    have clash {u v : ℕ} (hu : u ∈ [x,y,z]) (hv : v ∈ [x,y,z]) (ne : u ≠ v)
        (h : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) : False := by
      refine apart ?_ (same_table hC hu hv ne)
      rcases h with ⟨p,q⟩|⟨p,q⟩
      · simp [sides, same_table hA p q ne]
      · simp [sides, same_table hB p q ne]
    have hx := there (x:=x) (by simp)
    have hy := there (x:=y) (by simp)
    have hz := there (x:=z) (by simp)
    have c₁ := clash (u:=x) (v:=y) (by simp) (by simp) d.1
    have c₂ := clash (u:=x) (v:=z) (by simp) (by simp) d.2.1
    have c₃ := clash (u:=y) (v:=z) (by simp) (by simp) d.2.2
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
      first
      | exact c₁ (.inl ⟨hx,hy⟩) | exact c₁ (.inr ⟨hx,hy⟩)
      | exact c₂ (.inl ⟨hx,hz⟩) | exact c₂ (.inr ⟨hx,hz⟩)
      | exact c₃ (.inl ⟨hy,hz⟩) | exact c₃ (.inr ⟨hy,hz⟩)

end Ober
