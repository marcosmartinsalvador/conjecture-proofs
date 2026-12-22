import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

namespace Ober

/-- An affine coordinate in the number of layers k and the layer index i. -/
structure Form where
  s : ℤ
  v : ℤ
  b : ℤ
deriving DecidableEq, Repr

def modulus (m k : ℕ) : ℕ := m + 8*k

namespace Form

def val (f : Form) (k i : ℕ) : ℤ := f.s*k + f.v*i + f.b
def const (d : ℕ) : Form := ⟨0,0,d⟩
def atStep (f : Form) (i : ℕ) : Form := ⟨f.s,f.v,f.b+f.v*i⟩
def first (f : Form) (i : ℕ) : Form := ⟨f.s,0,f.b+f.v*i⟩
def last (f : Form) (i : ℕ) : Form := ⟨f.s+f.v,0,f.b-f.v*(i+1)⟩
def sub (p q : Form) : Form := ⟨p.s-q.s,p.v-q.v,p.b-q.b⟩
def plus (f : Form) (d : ℕ) : Form := ⟨f.s,f.v,f.b+d⟩
def same (m : ℕ) (f g : Form) : Bool :=
  let q := (g.s-f.s)/8
  decide (g.s-f.s=8*q ∧ g.v=f.v ∧ g.b-f.b=(m:ℤ)*q)

theorem same_sound {m : ℕ} {f g : Form} (h : same m f g = true) (k i : ℕ) :
    f.val k i ≡ g.val k i [ZMOD modulus m k] := by
  simp only [same,decide_eq_true_eq] at h
  generalize (g.s-f.s)/8 = q at h
  obtain ⟨hs,hv,hb⟩ := h
  refine Int.modEq_iff_dvd.mpr ⟨q,?_⟩
  have a : g.s = f.s+8*q := by omega
  have b : g.b = f.b+(m:ℤ)*q := by omega
  simp only [val,modulus,a,hv,b,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

@[simp] theorem val_const (d k i) : (const d).val k i = d := by simp [const,val]
theorem val_step (f : Form) (k i j : ℕ) :
    (f.atStep i).val k j = f.val k (j+i) := by
  simp only [val,atStep,Nat.cast_add]; ring
theorem val_sub (f g : Form) (k j : ℕ) :
    (f.sub g).val k j = f.val k j - g.val k j := by unfold val sub; dsimp; ring
theorem val_plus (f : Form) (d k j : ℕ) :
    (f.plus d).val k j = f.val k j + d := by simp [plus,val,add_assoc]

def count (f : Form) (k : ℕ) := if f.v=0 then 1 else k
def forward (f : Form) : Form :=
  if f.v<0 then ⟨f.s+f.v,-f.v,f.b-f.v⟩ else f

theorem unreverse (f : Form) (k i : ℕ) (h : i < f.forward.count k) :
    ∃ j < f.count k, (f.forward).val k i = f.val k j := by
  unfold forward at *
  split at h
  · rename_i hn
    rw [ite_eq_left hn]
    simp only [count,ite_eq_right (show -f.v ≠ 0 by omega)] at h
    refine ⟨k-1-i,by rw [count,ite_eq_right (by omega)]; omega,?_⟩
    have e : ((k-1-i : ℕ) : ℤ) = k-1-(i:ℤ) := by omega
    simp only [val,e]
    ring
  · rename_i hn
    rw [ite_eq_right hn]
    exact ⟨i,h,rfl⟩

def span (f : Form) (d : ℕ) := if f.v=0 then 1 else d/f.v.toNat
def exitAt (f : Form) (d j : ℕ) : Form :=
  if f.v=0 then f.plus d else ⟨f.s+f.v,0,f.b+f.v*j⟩

end Form

namespace Inventory
open Form

/-- A speed-zero entry is a singleton. -/
def Occurs (m k : ℕ) (L : List Form) (x : ℤ) :=
  ∃ f ∈ L, ∃ i < f.count k, f.val k i ≡ x [ZMOD modulus m k]

def starts (m d : ℕ) (L : List Form) (q : Form) :=
  L.any fun f => (List.range (f.span d)).any fun j => same m (f.first j) q

def closes (m d : ℕ) (L : List Form) (f : Form) :=
  decide (f.span d ≤ 4 ∧ (f.v=0 ∨ f.v*(f.span d : ℤ)=d)) &&
  (List.range (f.span d)).all (fun i => starts m d L (f.exitAt d i))

def seeds (m : ℕ) (L : List Form) (x : ℕ) :=
  L.any fun f => (List.range 4).any fun i =>
    same m (f.first i) (const x) || same m (f.last i) (const x)

def small (m k : ℕ) (L : List Form) :=
  let a := L.flatMap fun f => (List.range (f.count k)).map fun i =>
    f.val k i % (modulus m k : ℤ)
  (List.range (modulus m k)).all fun x => a.contains (x:ℤ)

def check (m d : ℕ) (L : List Form) :=
  let F := L.map forward
  decide (0<d) && F.all (closes m d F) &&
    (List.range d).all (seeds m F) &&
    (List.range 4).all fun k => small m k F

variable {m d k x : ℕ} {L : List Form}

theorem seed_sound (h : seeds m L x = true) (hk : 4 ≤ k) :
    Occurs m k L x := by
  simp only [seeds,List.any_eq_true,List.mem_range,Bool.or_eq_true] at h
  obtain ⟨f,hf,i,hi,h⟩ := h
  refine ⟨f,hf,?_⟩
  by_cases hv : f.v=0
  · refine ⟨0,by simp [count,hv],?_⟩
    rcases h with h|h <;> simpa [first,last,val,const,hv] using same_sound h k 0
  rcases h with h|h
  · refine ⟨i,by rw [count,ite_eq_right hv]; omega,?_⟩
    have e : f.val k i = (f.first i).val k 0 := by simp only [val,first]; ring
    rw [e,← val_const x k 0]
    exact same_sound h k 0
  · refine ⟨k-1-i,by rw [count,ite_eq_right hv]; omega,?_⟩
    have e : f.val k (k-1-i) = (f.last i).val k 0 := by
      have ei : ((k-1-i:ℕ):ℤ) = k-1-(i:ℤ) := by omega
      simp only [last,val,ei]; ring
    rw [e,← val_const x k 0]
    exact same_sound h k 0

theorem start_sound {p : Form} (h : starts m d L p = true)
    (hc : ∀ f ∈ L, closes m d L f = true) (hk : 4 ≤ k) :
    Occurs m k L (p.val k 0) := by
  simp only [starts,List.any_eq_true,List.mem_range] at h
  obtain ⟨f,hf,i,hi,he⟩ := h
  have h := hc f hf
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq] at h
  have bound := h.1.1
  refine ⟨f,hf,i,?_,?_⟩
  · by_cases hv : f.v=0
    · simpa [count,span,hv] using hi
    rw [count,ite_eq_right hv]; omega
  have e : f.val k i = (f.first i).val k 0 := by simp only [val,first]; ring
  rw [e]
  exact same_sound he k 0

theorem advance (hc : ∀ f ∈ L, closes m d L f = true)
    (hk : 4 ≤ k) (x : ℤ) (hx : Occurs m k L x) : Occurs m k L (x+d) := by
  obtain ⟨f,hf,i,hi,hx⟩ := hx
  have h := hc f hf
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  have jump (j : ℕ) (hj : j<f.span d)
      (e : (f.exitAt d j).val k 0 = f.val k i + d) : Occurs m k L (x+d) := by
    obtain ⟨p,hp,u,hu,t⟩ := start_sound (h.2 j hj) hc hk
    rw [e] at t
    exact ⟨p,hp,u,hu,t.trans (hx.add (Int.ModEq.refl _))⟩
  by_cases hv : f.v=0
  · exact jump 0 (by simp [span,hv]) (by simp [exitAt,hv,plus,val,add_assoc])
  have speed := h.1.2.resolve_left hv
  rw [count,ite_eq_right hv] at hi
  by_cases t : i+f.span d < k
  · refine ⟨f,hf,i+f.span d,by rw [count,ite_eq_right hv]; exact t,?_⟩
    have e : f.val k (i+f.span d) = f.val k i + d := by
      simp only [val,Nat.cast_add,mul_add,speed]; ring
    rw [e]; exact hx.add (Int.ModEq.refl _)
  apply jump (i+f.span d-k) (by omega)
  have e : ((i+f.span d-k:ℕ):ℤ) = (i:ℤ) + (f.span d:ℤ) - k := by omega
  rw [exitAt,ite_eq_right hv]
  simp only [val,e,mul_sub,mul_add,speed]
  ring

theorem small_sound (h : small m k L = true) (hx : x < modulus m k) :
    Occurs m k L x := by
  simp only [small,List.all_eq_true,List.mem_range,List.contains_iff_mem,
    List.mem_flatMap,List.mem_map] at h
  obtain ⟨f,hf,i,hi,he⟩ := h x hx
  exact ⟨f,hf,i,hi,he.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm⟩

theorem sound (h : check m d L = true) (hx : x < modulus m k) :
    Occurs m k L x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨hd,hc⟩,hs⟩,ht⟩ := h
  suffices Occurs m k (L.map forward) x by
    obtain ⟨p,hp,i,hi,t⟩ := this
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,hj,e⟩ := unreverse f k i hi
    exact ⟨f,hf,j,hj,e ▸ t⟩
  by_cases hk : k<4
  · exact small_sound (ht k hk) hx
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x<d
    · exact seed_sound (hs x h) (by omega)
    have t := advance hc (by omega : 4 ≤ k) _ (ih (x-d) (by omega) (by omega))
    rwa [show ((x-d:ℕ):ℤ) + d = x by omega] at t

end Inventory
end Ober
