import conjectures.bipartite_thickness.Circle

namespace BT

/-- Each gap has three groups in order. Centres on page false come
first, the two-edge paths next, and centres on page true last. -/
def Tie (m r : ℕ) (u : Pos) :=
  u.2 = r+1 ∨ u.2 = m+r+1 ∨ u.2 = 2*m+r+1

def centre (m r g : ℕ) (p : Bool) : Pos := (g, if p then 2*m+r+1 else r+1)

def Short (N : ℕ) (p : Bool) (g v : ℕ) :=
  if p then v = g else v = g+1 ∨ (g+1 = N ∧ v = 0)

/-- At each layer i, core i r g y p allows a spoke from row r, in
slot g on page p, to column y. -/
abbrev Core := ℕ → ℕ → ℕ → ℕ → Bool → Prop

def Allowed (m N : ℕ) (col : ℕ → ℕ) (core : Core) (i r : ℕ) (u : Pos) (y : ℕ) (p : Bool) :=
  (u = centre m r u.1 p ∧ core i r u.1 y p) ∨
  (u.2 = m+r+1 ∧ Short N p u.1 (col y))

def Compatible (m N k : ℕ) (col : ℕ → ℕ → ℕ) (core : Core) :=
  ∀ i < k, ∀ r < m, ∀ s < m, r ≠ s →
  ∀ y < N, ∀ w < N, ∀ g h p, core i r g y p → core i s h w p →
    Noncross (centre m r g p) (col i y,0) (centre m s h p) (col i w,0)

def Placed (m N k : ℕ) (col : ℕ → ℕ → ℕ) (core : Core) (r : ℕ) :=
  ∃ pos : ℕ → Pos, (∀ i < k, (pos i).1 < N ∧ Tie m r (pos i)) ∧
  ∀ y < N, ∃ i < k, ∃ p, Allowed m N (col i) core i r (pos i) y p

variable {m N k i r s y w : ℕ} {u v : Pos} {p : Bool} {core : Core}
    {col : ℕ → ℕ → ℕ}

theorem Tie.pos (h : Tie m r u) : u.2 > 0 := by unfold Tie at h; omega

theorem short_edge (hr : r < m) (hs : s < m) (hu : u.2 = m+r+1)
    (hy : col i y < N) (hv : v.1 < N) (ht : Tie m s v) (hw : col i w < N)
    (e : Short N p u.1 (col i y)) (f : Allowed m N (col i) core i s v w p) :
    Noncross u (col i y,0) v (col i w,0) := by
  have up : u.2 > 0 := by omega
  have vp := ht.pos
  cases p
  · apply short_right up vp (show col i y = u.1+1 ∨ (u.1+1 = N ∧ col i y = 0) from e) hv hw
    intro he
    rcases f with ⟨eq,_⟩|⟨_,ef⟩
    · have h : v.2 = s+1 := congrArg Prod.snd eq
      omega
    · simp [Short] at e ef
      omega
  · have he : col i y = u.1 := e
    rw [he]
    apply short_left up vp
    intro h
    rcases f with ⟨eq,_⟩|⟨_,ef⟩
    · have h : v.2 = 2*m+s+1 := congrArg Prod.snd eq
      exact Or.inl (by omega)
    · exact Or.inr ((show col i w = v.1 from ef).trans h.symm)

theorem from_slots (hc : Compatible m N k col core)
    (lt : ∀ i < k, ∀ y < N, col i y < N)
    (inj : ∀ i < k, ∀ y < N, ∀ w < N, col i y = col i w → y = w)
    (all : ∀ r < m, Placed m N k col core r) :
    ∃ L, Covers L m N k := by
  classical
  choose! loc good cover using all
  let L : ℕ → Drawing := fun i =>
    ⟨fun r => loc r i, col i, fun r => Allowed m N (col i) core i r (loc r i)⟩
  refine ⟨L,?_,cover⟩
  intro i hi
  refine ⟨fun r hr => (good r hr i hi).2.pos,?_,inj i hi,?_⟩
  · intro r hr s hs e
    have tie1 := (good r hr i hi).2
    have tie2 := (good s hs i hi).2
    change loc r i = loc s i at e
    unfold Tie at *
    rw [e] at tie1
    omega
  · intro r hr y hy s hs w hw p e f
    by_cases h : r = s
    · subst r; exact Or.inl rfl
    obtain ⟨ug,ut⟩ := good r hr i hi
    obtain ⟨vg,vt⟩ := good s hs i hi
    have e' : Allowed m N (col i) core i r (loc r i) y p := e
    have f' : Allowed m N (col i) core i s (loc s i) w p := f
    change Noncross (loc r i) (col i y,0) (loc s i) (col i w,0)
    rcases e' with ⟨ue,ec⟩|⟨ue,es⟩
    · rcases f' with ⟨ve,fc⟩|⟨ve,fs⟩
      · rw [ue,ve]
        exact hc i hi r hr s hs h y hy w hw _ _ p ec fc
      · exact Noncross.flip vt.pos ut.pos rfl rfl
          (short_edge hs hr ve (lt i hi w hw) ug ut (lt i hi y hy) fs e)
    · exact short_edge hr hs ue (lt i hi y hy) vg vt (lt i hi w hw) es f'

end BT
