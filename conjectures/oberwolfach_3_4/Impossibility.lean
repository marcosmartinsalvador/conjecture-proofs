import conjectures.oberwolfach_3_4.Symmetry

namespace Ober.Twelve

def Apart (S T : Night) := ∀ a, a ∈ sides S → a ∉ sides T

theorem apart_list (l : List Night) (h : (l.flatMap sides).Nodup) : l.Pairwise Apart := by
  induction l with
  | nil => exact .nil
  | cons s l ih =>
    rw [List.flatMap_cons,List.nodup_append] at h
    apply List.Pairwise.cons _ (ih h.2.1)
    intro t ht a ha hb
    exact h.2.2 _ ha _ (List.mem_flatMap.mpr ⟨_,ht,hb⟩) rfl

theorem candidate {f : ℕ → ℕ} {S T : Night} (hf : Permutes f) (hs : Good S) (ht : Good T)
    (e : arcs 12 (rename f S) = first) (h : Apart S T) :
    arcs 12 (rename f T) ∈ candidates := by
  apply mem_candidates (hf.good ht)
  rw [← e]
  exact disjoint_map hf ht hs fun a ha hb => h a hb ha

theorem pair_normalize {R : List ℕ} (cover : Reduces R candidates)
    {S T : Night} (hs : Good S) (ht : Good T) (sep : Apart S T) :
    ∃ f, Permutes f ∧ arcs 12 (rename f S) = first ∧ arcs 12 (rename f T) ∈ R := by
  obtain ⟨f,hf,eq⟩ := normalize hs
  have e : arcs 12 (rename f S) = first := by rw [eq]; rfl
  obtain ⟨g,hg,h₁,h₂⟩ := cover _ (candidate hf hs ht e sep)
  have he (V : Night) : rename (g ∘ f) V = rename g (rename f V) := by
    simp [rename,List.map_map,Function.comp_def]
  refine ⟨g ∘ f,?_,?_,?_⟩
  · unfold Permutes
    rw [← List.map_map]
    exact (hf.map g).trans hg
  · rw [he,← transform_eq (hf.good hs) hg,e,h₁]
  · rwa [he,← transform_eq (hf.good ht) hg]

theorem exclude (R : List ℕ) (cover : Reduces R candidates)
    (test : ∀ v ∈ R, noTriple (neighbors v candidates) = true) : ¬ OP [3,3,3,3] := by
  rintro ⟨days,_,hn,hd,_,nd,_⟩
  change days.length = 5 at hn
  obtain ⟨S,T,A,B,C,rfl⟩ : ∃ S T A B C, days = [S,T,A,B,C] := by
    match days with
    | [s,t,a,b,c] => exact ⟨_,_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hn
  have apart := apart_list _ nd
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq] at apart
  obtain ⟨⟨st,sa,sb,sc⟩,⟨ta,tb,tc⟩,⟨ab,ac⟩,bc,_⟩ := apart
  have hs : Good S := hd S (by simp)
  have ht : Good T := hd T (by simp)
  have ha : Good A := hd A (by simp)
  have hb : Good B := hd B (by simp)
  have hc : Good C := hd C (by simp)
  obtain ⟨f,hf,eq,rep⟩ := pair_normalize cover hs ht st
  have near {V : Night} (hv : Good V) (sv : Apart S V) (tv : Apart T V) :
      arcs 12 (rename f V) ∈ neighbors (arcs 12 (rename f T)) candidates :=
    List.mem_filter.mpr ⟨candidate hf hs hv eq sv,disjoint_map hf ht hv tv⟩
  exact noTriple_sound (test _ rep) (near ha sa ta) (near hb sb tb) (near hc sc tc)
    (disjoint_map hf ha hb ab) (disjoint_map hf ha hc ac) (disjoint_map hf hb hc bc)

end Ober.Twelve
