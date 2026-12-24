import conjectures.oberwolfach_3_4.Design
import conjectures.oberwolfach_3_4.SeedSound

namespace Ober

def spots : List ℕ → ℕ
  | [] => 0
  | a::l => 2^a ||| spots l

def designOK (n : ℕ) (B : List (List ℕ)) : Bool :=
  B.all (fun b => b.all fun a => Nat.blt a n) && (List.range n).all fun i =>
    let L := (B.filter fun b => b.elem i).flatMap (·.erase i)
    Nat.beq (L.length+1) n && Nat.beq (spots L ||| 2^i) (full n)

theorem mem_spots {l : List ℕ} {i : ℕ} (h : (spots l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => simp [spots] at h
  | cons a l ih =>
    rw [spots, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · simp [Nat.testBit_two_pow] at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem design_sound {n : ℕ} {B : List (List ℕ)} (h : designOK n B = true) :
    Blocks (List.range n) B ∧ ∀ b ∈ B, b.Nodup := by
  simp only [designOK, Bool.and_eq_true, List.all_eq_true, beq_iff, List.mem_range,
    Nat.blt_eq] at h
  obtain ⟨sub,h⟩ := h
  have hB : Blocks (List.range n) B := by
    intro i hi
    have hi := List.mem_range.mp hi
    obtain ⟨len,bits⟩ := h i hi
    have e : (B.filter fun b => b.elem i) = B.filter (i ∈ ·) := by
      apply List.filter_congr; intro b _; simp
    rw [e] at len bits
    symm
    apply ((List.nodup_range.erase i).subperm ?_).perm_of_length_le
    · rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]; omega
    · intro j hj
      rw [List.nodup_range.mem_erase_iff, List.mem_range] at hj
      have b := congrArg (fun m : ℕ => m.testBit j) bits
      simp only [Nat.testBit_or, bit_full, hj.2, decide_true, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq] at b
      exact mem_spots (b.resolve_right (Ne.symm hj.1))
  exact ⟨hB,fun b hb => hB.nodup List.nodup_range
    (fun c hc a ha => List.mem_range.mpr (sub c hc a ha)) hb⟩

def PlainTo (n : ℕ) : Prop := ∀ k, 4 ≤ k → k < n → Plain k
/-- `Mixed (k-1)` has `k` groups in all. -/
def MixedTo (n : ℕ) : Prop := ∀ k, 5 ≤ k → k < n → Mixed (k-1)

theorem plain_step {n : ℕ} {B : List (List ℕ)} (hB : Blocks (List.range n) B)
    (nd : ∀ b ∈ B, b.Nodup) (size : ∀ b ∈ B, 4 ≤ b.length ∧ b.length < n) (ih : PlainTo n) :
    Plain n :=
  Frame.join hB fun b hb => frame_all (nd b hb) (ih _ (size b hb).1 (size b hb).2)

theorem mixed_step {n : ℕ} (hn : 0 < n) {B : List (List ℕ)} (hB : Blocks (List.range n) B)
    (nd : ∀ b ∈ B, b.Nodup) (size : ∀ b ∈ B, 4 ≤ b.length ∧ b.length < n)
    (last : ∀ b ∈ B, n-1 ∈ b → 5 ≤ b.length)
    (ih : PlainTo n) (jh : MixedTo n) : Mixed (n-1) := by
  unfold Mixed
  rw [Nat.sub_add_cancel hn]
  refine Frame.join hB fun b hb => ?_
  by_cases m : n-1 ∈ b
  · exact frame_mixed (nd b hb) m (jh _ (last b hb m) (size b hb).2)
  · exact frame_plain (nd b hb) m (ih _ (size b hb).1 (size b hb).2)

def sizesOK (n : ℕ) (B : List (List ℕ)) : Bool :=
  B.all fun b => Nat.ble 4 b.length && Nat.blt b.length n

def lastOK (n : ℕ) (B : List (List ℕ)) : Bool :=
  B.all fun b => !b.elem (n-1) || Nat.ble 5 b.length

theorem plain_design {n : ℕ} (B : List (List ℕ))
    (h : (designOK n B && sizesOK n B) = true) (ih : PlainTo n) : Plain n := by
  rw [Bool.and_eq_true] at h
  obtain ⟨hB,nd⟩ := design_sound h.1
  refine plain_step hB nd ?_ ih
  simpa [sizesOK] using h.2

theorem both_design {n : ℕ} (B : List (List ℕ))
    (h : (designOK n B && sizesOK n B && lastOK n B && Nat.blt 0 n) = true)
    (ih : PlainTo n) (jh : MixedTo n) : Plain n ∧ Mixed (n-1) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h,hs⟩,hl⟩,hn⟩ := h
  obtain ⟨hB,nd⟩ := design_sound h
  have hs : ∀ b ∈ B, 4 ≤ b.length ∧ b.length < n := by simpa [sizesOK] using hs
  refine ⟨plain_step hB nd hs ih,mixed_step (by simpa using hn) hB nd hs ?_ ih jh⟩
  intro b hb m
  simp only [lastOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
  rcases hl b hb with e|e
  · rw [← Bool.not_eq_true] at e; exact (e (by simpa using m)).elim
  · simpa using e

theorem both_cuts {n q t : ℕ} (hq : q.Coprime 6) (h5 : 5 ≤ t) (ht : t ≤ q) (e : n = 4*q+t)
    (ih : PlainTo n) (jh : MixedTo n) : Plain n ∧ Mixed (n-1) := by
  have : NeZero q := ⟨by omega⟩
  subst e
  have hB := cuts_blocks hq ht
  have sub : ∀ b ∈ cuts q t, b ⊆ List.range (4*q+t) := by
    intro b hb i hi
    rw [List.mem_range]
    simp only [cuts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨c,hc,rfl⟩|rfl|⟨p,_,rfl⟩
    · have e := column_mem.mp hi
      have : i/q < 4 := by omega
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this; omega
    · exact ((last_mem ht).mp hi).2
    · exact (mem_cut.mp hi).1
  have nd (b) (hb : b ∈ cuts q t) := hB.nodup List.nodup_range sub hb
  have size : ∀ b ∈ cuts q t, 4 ≤ b.length ∧ b.length < 4*q+t := by
    intro b hb
    simp only [cuts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨c,hc,rfl⟩|rfl|⟨p,_,rfl⟩
    · simp only [column, List.length_map, List.length_range]; omega
    · simp only [List.length_map, List.length_range]; omega
    · have := cut_length (t:=t) (p.1 : ZMod q) p.2; omega
  refine ⟨plain_step hB nd size ih,mixed_step (by omega) hB nd size ?_ ih jh⟩
  intro b hb m
  simp only [cuts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hb
  rcases hb with ⟨c,hc,rfl⟩|rfl|⟨p,_,rfl⟩
  · simp only [column, List.length_map, List.length_range]; omega
  · simp only [List.length_map, List.length_range]; omega
  · exact (cut_last m (by omega)).ge

/-- From 97 on, a suitable first four columns always exist. -/
theorem exists_cut {n : ℕ} (hn : 97 ≤ n) : ∃ q t, q.Coprime 6 ∧ 5 ≤ t ∧ t ≤ q ∧ n = 4*q+t := by
  have cop (k : ℕ) : (6*k+1).Coprime 6 ∧ (6*k+5).Coprime 6 := by
    constructor
    · simp
    · simp; decide
  -- the least `q` with `n ≤ 5q`, rounded up to a number prime to 6
  let c := (n+4)/5
  have hc : c = (n+4)/5 := rfl
  let k := c/6
  have hk : k = c/6 := rfl
  by_cases h : c ≤ 6*k+1
  · exact ⟨6*k+1,n-4*(6*k+1),(cop k).1,by omega,by omega,by omega⟩
  · exact ⟨6*k+5,n-4*(6*k+5),(cop k).2,by omega,by omega,by omega⟩

end Ober
