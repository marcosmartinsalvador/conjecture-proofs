import conjectures.oberwolfach_three.Assembly
import conjectures.oberwolfach_three.Induction

namespace Ober

theorem Counts.dot_add (x y z : Counts) : x.dot (y.add z) = x.dot y + x.dot z := by
  simp only [dot,add,Nat.mul_add]; omega

theorem Counts.dot_scale (x y : Counts) (k : ℕ) : x.dot (y.scale k) = x.dot y * k := by
  simp only [dot,scale,Nat.add_mul,Nat.mul_assoc]

def CanGrow (s : Bool) (a b c : ℕ) (x y z : Counts) :=
  ∀ r d, Allowed s r d → OP (a+8*x.dot d) (b+8*y.dot d) (c+8*z.dot d)

def same (x y : Counts) :=
  x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d && x.e == y.e

theorem same_eq {x y : Counts} (h : same x y = true) : x = y := by
  cases x; cases y
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h; grind

def agrees (F : Frame) (x y z : Counts) :=
  match Frame.counts F with
  | [i,j,k] => same i x && same j y && same k z
  | _ => false

theorem agrees_eq {F : Frame} {x y z : Counts} (h : agrees F x y z = true) :
    Frame.counts F = [x,y,z] := by
  unfold agrees at h
  split at h
  · rename_i e
    rw [e]
    simp only [Bool.and_eq_true] at h
    rw [same_eq h.1.1,same_eq h.1.2,same_eq h.2]
  · contradiction

/-- All four paths are used once. -/
def unitSum (x y z : Counts) :=
  let w := (x.add y).add z
  w.a == 1 && w.b == 1 && w.c == 1 && w.d == 1

variable {x y z d : Counts} {s : Bool} {a b c r u v : ℕ}

theorem unit_sum (h : unitSum x y z = true) (hd : Allowed s r d) :
    x.dot d + y.dot d + z.dot d = 2*r := by
  simp only [unitSum,Counts.add,Bool.and_eq_true,beq_iff_eq] at h
  have eq (w : Counts) : w.dot d = d.dot w := by simp only [Counts.dot,Nat.mul_comm]
  rw [eq x,eq y,eq z,← Counts.dot_add,← Counts.dot_add]
  simp only [Counts.dot,Counts.add,h.1.1.1,h.1.1.2,h.1.2,h.2,hd.2.2.1,Nat.mul_one,Nat.zero_mul]
  obtain ⟨_,_,_,_⟩ := hd
  omega

def certifyFrame (s : Bool) (a b c : ℕ) (x y z : Counts) (t w : Tile)
    (q l : ℕ) (B C : Frame) (bag : ℕ) :=
  let g : Layout := ⟨a+b+c,(a+b+c-1)/2,q,l⟩
  let L := weights s t w
  decide (3 ≤ a) && (x.dot L == a && y.dot L == b && z.dot L == c) &&
    unitSum x y z && agrees B x y z && agrees C x y z && g.ready s t w B C bag

theorem family {t w : Tile} (hc : Complement t w) (q l : ℕ) (B C : Frame) (bag : ℕ)
    (ok : certifyFrame s a b c x y z t w q l B C bag = true) : CanGrow s a b c x y z := by
  simp only [certifyFrame,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ha,⟨⟨wa,wb⟩,wc⟩⟩,unit⟩,eB⟩,eC⟩,ready⟩ := ok
  intro r d hd
  have := unit_sum unit hd
  apply Layout.assemble hc ready hd (by omega)
  · unfold Layout.N; dsimp; omega
  · rw [agrees_eq eB]
    simp [Counts.dot_add,Counts.dot_scale,wa,wb,wc,Nat.mul_comm]
  · rw [agrees_eq eC]
    simp [Counts.dot_add,Counts.dot_scale,wa,wb,wc,Nat.mul_comm]

theorem Allowed.add {s : Bool} {i j : ℕ} {d e : Counts}
    (h : Allowed s i d) (k : Allowed s j e) : Allowed s (i+j) (d.add e) := by
  unfold Allowed Counts.add at *
  dsimp; constructor
  · omega
  · refine ⟨by omega,by omega,?_⟩
    intro hs; have := h.2.2.2 hs; have := k.2.2.2 hs; omega

def Step (s : Bool) (x y z : Counts) (r u v : ℕ) :=
  ∃ d, Allowed s r d ∧ x.dot d = u ∧ y.dot d = v ∧ z.dot d = 2*r-u-v

def options : List Counts :=
  [⟨1,0,1,0,0⟩,⟨1,0,0,1,0⟩,⟨0,1,1,0,0⟩,⟨0,1,0,1,0⟩,⟨1,1,1,1,0⟩,
   ⟨2,0,2,0,0⟩,⟨2,0,0,2,0⟩,⟨0,2,2,0,0⟩,⟨0,2,0,2,0⟩]

def stepOK (s : Bool) (x y z : Counts) (r u v : ℕ) :=
  options.any fun d => decide (Allowed s r d) &&
    x.dot d == u && y.dot d == v && z.dot d == 2*r-u-v

theorem stepOK_sound (h : stepOK s x y z r u v = true) : Step s x y z r u v := by
  simp only [stepOK,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨d,_,⟨⟨⟨h,i⟩,j⟩,k⟩⟩ := h
  exact ⟨d,h,i,j,k⟩

def room (s : Bool) (x y z : Counts) (a b : ℕ) :=
  if b < 20 then stepOK s x y z 2 0 0
  else stepOK s x y z 1 0 0 && stepOK s x y z 1 0 1 &&
    (decide (a < 20) || (stepOK s x y z 1 1 0 && stepOK s x y z 1 1 1))

theorem room_sound (h : room s x y z a b = true) (hab : a ≤ b) (hu : u ≤ r) (hv : v ≤ r)
    (ha : a < 20 → u = 0) (hb : b < 20 → v = 0 ∧ r%2 = 0) : Step s x y z r u v := by
  induction r using Nat.strongRecOn generalizing u v with
  | ind r ih =>
    by_cases hr : r = 0
    · refine ⟨⟨0,0,0,0,0⟩,by simp [Allowed,hr],?_⟩
      simp only [Counts.dot,Nat.mul_zero]; omega
    unfold room at h
    split at h
    · rename_i small
      obtain ⟨e,he⟩ := hb small
      have f := ha (by omega)
      obtain ⟨p,hp,xp,yp,zp⟩ := stepOK_sound h
      obtain ⟨d,hd,xd,yd,zd⟩ := ih (r-2) (by omega) (u:=0) (v:=0) (by omega) (by omega)
        (by omega) (by omega)
      have hh := hp.add hd
      rw [show 2+(r-2) = r by omega] at hh
      refine ⟨_,hh,?_⟩
      simp only [Counts.dot_add]; omega
    · rename_i big
      let i := if u = 0 then 0 else 1
      let j := if v = 0 then 0 else 1
      have one : Step s x y z 1 i j := by
        simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
        apply stepOK_sound
        unfold i j
        split_ifs
        · exact h.1.1
        · exact h.1.2
        · exact (h.2.resolve_left (by omega)).1
        · exact (h.2.resolve_left (by omega)).2
      have ar : i ≤ 1 ∧ j ≤ 1 ∧ i ≤ u ∧ j ≤ v ∧ u-i < r ∧ v-j < r := by
        unfold i j; split_ifs <;> omega
      obtain ⟨p,hp,xp,yp,zp⟩ := one
      obtain ⟨d,hd,xd,yd,zd⟩ := ih (r-1) (by omega) (u:=u-i) (v:=v-j) (by omega)
        (by omega) (by omega) (by omega)
      have hh := hp.add hd
      rw [show 1+(r-1) = r by omega] at hh
      refine ⟨_,hh,?_⟩
      simp only [Counts.dot_add]; omega

def reaches (s : Bool) (A B C : ℕ) (x y z : Counts) (r : ℕ) (d : Counts) (a b c : ℕ) :=
  decide (Allowed s r d ∧ a ≤ b) && (A+8*x.dot d == a && B+8*y.dot d == b &&
    C+8*z.dot d == c) && room s x y z a b

theorem realize {A B C : ℕ} (f : CanGrow s A B C x y z) (r : ℕ) (d : Counts)
    (h : reaches s A B C x y z r d a b c = true) : Region a b c := by
  simp only [reaches,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hab⟩,⟨⟨ha,hb⟩,hc⟩⟩,hr⟩ := h
  intro l i j hi hj hu hv
  obtain ⟨p,hp,ex,ey,ez⟩ := room_sound hr hab hi hj hu hv
  have w := f _ _ (hd.add hp)
  simp only [Counts.dot_add,ex,ey,ez,Nat.mul_add,← Nat.add_assoc,ha,hb,hc] at w
  exact w

end Ober
