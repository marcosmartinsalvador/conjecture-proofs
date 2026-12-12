import conjectures.bipartite_thickness.OneExtra
import conjectures.bipartite_thickness.Realize
import conjectures.bipartite_thickness.Assembly

open BT

theorem BT.twoRows {m n k : ℕ} (hm : m ≤ 2*k) : Partition m n k := by
  let L : ℕ → Drawing := fun i =>
    ⟨fun x => (0,x+1), id, fun x _ p => x/2 = i ∧ p = decide (x%2 = 0)⟩
  have hc : Covers L m n k := by
    constructor
    · intro i _
      refine ⟨fun _ _ => Nat.succ_pos _,?_,fun _ _ _ _ h => h,?_⟩
      · intro x _ z _ e
        exact Nat.succ.inj (congrArg Prod.snd e)
      · rintro x _ y _ z _ w _ p ⟨hx,rfl⟩ ⟨hz,h⟩
        simp at h
        have : x = z := by omega
        exact Or.inl (by rw [this])
    · exact fun x hx _ _ => ⟨x/2, by omega, _, rfl, rfl⟩
  exact hc.partition le_rfl

theorem BT.layouts : LayoutClaim := by
  intro m n k _ hmn hn bound
  by_cases hm : m ≤ 2*k
  · exact twoRows hm
  by_cases ne : m = 2*k+1
  · obtain ⟨a,b,d,s,N,em,en,H⟩ := enlarge hmn (by omega) bound hn
    have he : a = 1 := by omega
    have hc := H.cap
    have hs := H.slack
    rw [he,Nat.one_mul,show s = 0 by omega,add_zero] at hc
    have ht : N = k*(2*d+2) := by rw [H.cols,hc]; ring
    rw [ne]
    exact (Theta.cover ht H.hd H.hk).partition en
  obtain ⟨a,N,em,en,h⟩ := fanResult m n k hn hmn bound (by omega)
  obtain ⟨L,hL⟩ := h.realize
  rw [em]
  exact hL.partition en
