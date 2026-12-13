import conjectures.oberwolfach_three.Seating

namespace Ober.Layout

def rate (g : Layout) (d : ℕ) :=
  if d ≤ g.t then 0 else if g.m ≤ d+g.t then 8 else 4

def outer (g : Layout) (d : ℕ) :=
  d ≤ g.t ∨ g.m ≤ d+g.t ∨ (g.t+8 < d ∧ d+g.t+8 < g.m)

/-- The base equation and the coefficient of r, allowing one wrap. -/
def stable (g : Layout) (x y d k : ℕ) :=
  (y == x+d && g.speed y == g.speed x+k) ||
  (y+g.m == x+d && g.speed y+8 == g.speed x+k)

variable {g : Layout} {r i j d x y k : ℕ} {S T : Night} {t w : Tile} {p q : Duo}

theorem stable_gap (h : g.stable x y d k = true) (hx : x < g.m) (hy : y < g.m)
    (hd : d+k*r < g.M r) : gap (g.M r) (g.col r x) (g.col r y) = d+k*r := by
  simp only [stable,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  have v := col_lt hx r
  have u := col_lt hy r
  rcases h with ⟨eq,h⟩|⟨eq,h⟩
  · have e : g.col r y = g.col r x + (d+k*r) := by
      unfold col
      rw [h,Nat.add_mul]
      omega
    unfold gap; split <;> omega
  · have e : g.col r y + g.M r = g.col r x + (d+k*r) := by
      have hh := congrArg (· * r) h
      simp only [Nat.add_mul] at hh
      unfold col M
      omega
    unfold gap; split <;> omega

/-- Only required when a pair is used on one of the two half-periods. -/
def anti (g : Layout) (x : ℕ) :=
  let check := fun u => g.stable u (addCol g.m (g.m/2) u) (g.m/2) 4
  if x < g.m then check x else if x < 2*g.m then check (x-g.m) else true

theorem anti_spin (ok : g.OK) (ha : g.anti x = true) (r : ℕ) :
    spin (g.M r) (g.M r/2) (g.put r x) = g.put r (spin g.m (g.m/2) x) := by
  have m : 0 < g.m := by unfold OK at ok; omega
  have hm : g.M r / 2 = g.m/2+4*r := by unfold M; omega
  have base (i u : ℕ) (hu : u < g.m)
      (hs : g.stable u (addCol g.m (g.m/2) u) (g.m/2) 4 = true) :
      spin (g.M r) (g.M r/2) (g.put r (seat g.m i u)) =
        g.put r (spin g.m (g.m/2) (seat g.m i u)) := by
    have hv : addCol g.m (g.m/2) u < g.m := by unfold addCol; split <;> omega
    have hc := col_lt hu r
    have hc' := col_lt hv r
    have h := stable_gap hs hu hv (r:=r) (by unfold M; omega)
    rw [put_seat hu,col_spin (by omega) hc,col_spin (by omega) hu,put_seat hv]
    congr 1
    unfold gap at h
    generalize g.col r (addCol g.m (g.m/2) u) = v at *
    unfold addCol
    split_ifs at * <;> omega
  simp only [anti] at ha
  split at ha
  · exact base 0 _ (by assumption) ha
  split at ha
  · have f := base 1 (x-g.m) (by omega) ha
    rwa [show seat g.m 1 (x-g.m) = x by simp [seat]; omega] at f
  · have l : 2*g.M r ≤ g.put r x := by unfold put M; split_ifs; omega
    rw [show spin g.m (g.m/2) x = x by unfold spin; split_ifs; omega]
    unfold spin; split_ifs <;> omega

def Ends (g : Layout) (r : ℕ) (S T : Night) :=
  ∀ i j d, Required g.n g.m i j d → g.outer d →
    Represents (g.M r) S T i j (d+g.rate d*r)

theorem reduce_outer (h : g.OK) (hr : Required (g.N r) (g.M r) i j d)
    (lo : ¬ (j < 2 ∧ g.t < d ∧ d ≤ g.D r))
    (hi : ¬ (j < 2 ∧ g.t < g.M r-d ∧ g.M r-d ≤ g.D r)) :
    ∃ z, Required g.n g.m i j z ∧ g.outer z ∧ d = z+g.rate z*r := by
  unfold OK at h
  unfold Required N M at hr
  unfold D at lo hi
  unfold M at hi
  by_cases a : d ≤ g.t
  · refine ⟨d, ?_, Or.inl a, by simp [rate,a]⟩
    unfold Required; split_ifs at * <;> omega
  by_cases b : g.m+8*r ≤ d+g.t
  · refine ⟨d-8*r, ?_, by unfold outer; omega, ?_⟩
    · unfold Required; split_ifs at * <;> omega
    · unfold rate; split_ifs <;> omega
  refine ⟨d-4*r, ?_, ?_, ?_⟩
  · unfold Required; split_ifs at * <;> omega
  · unfold outer; split_ifs at * <;> omega
  · unfold rate; split_ifs at * <;> omega

theorem complete (h : g.OK) (hc : Complement t w)
    (fp : Fills t p 0 (r+2)) (fq : Fills w q 0 (r+2))
    (ps : g.Contains false r p S) (qs : g.Contains true r q S)
    (pt : g.Contains false r p T) (qt : g.Contains true r q T)
    (he : g.Ends r S T) : Complete (g.N r) (g.M r) S T := by
  intro i j d req
  have hi := req.1
  by_cases l : j < 2 ∧ g.t < d ∧ d ≤ g.D r
  · obtain ⟨x,hx,y,hy,eq,hh⟩ := middle h hc fp fq ps qs pt qt hi l.1 l.2.1 l.2.2
    rw [Represents,ite_eq_left l.1]
    exact ⟨x,hx,y,hy,by unfold gap; split <;> omega,hh⟩
  by_cases u : j < 2 ∧ g.t < g.M r-d ∧ g.M r-d ≤ g.D r
  · obtain ⟨x,hx,y,hy,eq,hh⟩ := middle h hc fp fq ps qs pt qt u.1 hi u.2.1 u.2.2
    rw [Represents,ite_eq_left u.1]
    exact ⟨y,hy,x,hx,by unfold gap; split <;> omega,hh.flip⟩
  obtain ⟨z,hz,ho,eq⟩ := reduce_outer h req l u
  rw [eq]
  exact he _ _ _ hz ho

end Ober.Layout
