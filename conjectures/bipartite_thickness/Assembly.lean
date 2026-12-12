import conjectures.bipartite_thickness.Split

open BT

theorem BT.fans {k a b d s N : ℕ} (H : Params k a b d s N) (ha : 2 ≤ a) :
    Fans k a N := by
  choose W hw using H.row
  refine ⟨by have := H.size; have := H.hk; omega,
    b%2 = 1, home k b, fun x => (W x).active,
    fun x => (W x).arc k a b d x, fun x => (W x).busy k b,
    fun _ h => home_lt h, ?_, ?_, ?_, ?_, fun _ h => hub H ha W hw h,
    fun x hx => (hw x).paired H ha hx⟩
  · intro q z lt hz he
    have hh := home_side hz lt he
    exact ⟨hh.1,hh.2.1⟩
  · intro x hx q _ hq
    exact ⟨(hw x).good H hx hq, Cut.mem_busy.mpr ⟨q,hq,rfl⟩⟩
  · intro x hx q _ z _ l r
    exact (hw x).injective H ha hx l r
  · intro q _ x z lt za l r
    exact apart H ha (hw x) (hw z) lt za l r

theorem fanResult : FanClaim := by
  intro m n k hn hmn bound hm
  obtain ⟨a,b,d,s,N,em,en,H⟩ := enlarge hmn (by omega) bound hn
  exact ⟨a,N,em,en,fans H (by omega)⟩
