import conjectures.bipartite_thickness.Euler
import conjectures.bipartite_thickness.Geometric
import conjectures.bipartite_thickness.Upper

namespace BT
open Finset
variable {m n k : ℕ}

theorem Layers.swap (h : Layers m n k) : Layers n m k := by
  obtain ⟨colour,hc⟩ := h
  refine ⟨fun e => colour e.swap, fun i => ?_⟩
  let A := univ.filter (fun e => colour e = i)
  have old : ∀ e ∈ univ.filter (fun e : Fin n × Fin m => colour e.swap = i),
      e.swap ∈ A := by simp [A]
  obtain ⟨row,col,arc,ir,ic,ne,draw,apart⟩ := hc i
  have inside {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 1-t ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨l,r⟩ := ht
    exact ⟨by linarith, by linarith⟩
  have rev : Set.MapsTo (fun t : ℝ => 1-t) (Set.Icc 0 1) (Set.Icc 0 1) := by
    rintro t ⟨l,r⟩
    exact ⟨by dsimp; linarith,by dsimp; linarith⟩
  refine ⟨col,row,fun e t => arc e.swap (1-t),ic,ir,fun x y => (ne y x).symm,?_,?_⟩
  · intro e he
    obtain ⟨cont,inj,h0,h1,off⟩ := draw _ (old e he)
    refine ⟨cont.comp (continuous_const.sub continuous_id).continuousOn rev,
      ?_,by simpa using h1,by simpa using h0,?_⟩
    · intro t ht u hu eq
      have heq : 1-t = 1-u := inj (rev ht) (rev hu) eq
      linarith
    · intro t ht
      exact (off _ (inside ht)).symm
  · intro e he f hf hne t ht u hu
    exact apart _ (old e he) _ (old f hf) (fun h => hne (Prod.swap_injective h))
      _ (inside ht) _ (inside hu)

theorem ceiling (hn : 3 ≤ m+n) : bound m n ≤ k ↔ m*n ≤ k*(2*(m+n-2)) := by
  have hd : 0 < 2*(m+n-2) := by omega
  unfold bound
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul k]
  omega

theorem upper (hm : 0 < m) (hn : 0 < n) (hs : 3 ≤ m+n)
    (h : m*n ≤ k*(2*(m+n-2))) : Layers m n k := by
  rcases le_total m n with he|he
  · exact (layouts m n k hm he hs h).layers
  · rw [Nat.mul_comm m n, Nat.add_comm m n] at h
    exact (layouts n m k hn he (by omega) h).layers.swap

theorem lower (hs : 3 ≤ m+n) (h : Layers m n k) :
    bound m n ≤ k := by
  obtain ⟨colour,hc⟩ := h
  let f := fun i => (univ.filter (fun e => colour e = i)).card
  have he : ∑ i, f i = m*n := by
    simpa [f,Fintype.card_prod] using sum_card_fiberwise_eq_card_filter univ univ colour
  have le := sum_le_card_nsmul univ f (2*(m+n-2))
    (fun i _ => plane_bound hs (hc i))
  rw [he,card_univ,Fintype.card_fin,smul_eq_mul] at le
  exact (ceiling hs).mpr le

end BT

theorem result : Claim := by
  intro m n hm hn hs
  exact ⟨BT.upper hm hn hs ((BT.ceiling hs).mp le_rfl),
    fun _ => BT.lower hs⟩
