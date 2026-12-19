import conjectures.queue_quadratic.Certificates

namespace Packets

open Finset
open scoped Classical

/-- Two steps at a leaf, one extra step after joining two subtrees. -/
def steps : ℕ → ℕ
  | 0 => 2
  | n+1 => steps n + steps n + 1

variable {X : Type} {D k M H U : ℕ} {a : Arena X k M H} (o : Paint a U)

/-- Evaluate a subtree, starting with T on the stack. Only T and the
returned packet are required to remain in the final bag. -/
theorem Paint.evaluate (hd : 1 ≤ D) (small : U ≤ 2^D) (large : 2*k*U^2 < M)
    (h : ℕ) (t : X) (T : Finset X) (ht : T ⊆ a.bag t)
    (time : a.level t + steps h ≤ H)
    (space : T.card + (h+1)*Fintype.card (Slots D) + 2 ≤ k) :
    ∃ (v : X) (p : Packet D X), a.level v = a.level t + steps h ∧
      a.below v ⊆ a.below t ∧ T ∪ rows p ⊆ a.bag v ∧
      o.cert (a.below t) (a.below v) T p h := by
  induction h generalizing t T with
  | zero =>
    rw [steps] at time
    obtain ⟨x,lx,bx,_,hx,tx,_⟩ := o.branch large t (by omega) T ht (by omega)
    have bound : (insert x T).card < k := by
      have := card_insert_le x T
      omega
    obtain ⟨z,lz,bz,nz,hz,tz,f⟩ :=
      o.branch large x (by omega) (insert x T) (insert_subset hx tx) bound
    refine ⟨z,pack z (fun _ => x),by rw [steps]; omega,bz.trans bx,
      union_subset ((subset_insert _ _).trans tz) (rows_sub ?_), ?_⟩
    · rintro (i|i)
      · exact hz
      exact tz (mem_insert_self _ _)
    exact o.leaf hd bx (subset_insert _ _) (bx (a.self x)) (mem_insert_self _ _) nz f
  | succ h ih =>
    rw [steps] at time
    rw [Nat.succ_mul] at space
    obtain ⟨u,l,lu,bu,tu,cl⟩ := ih t T ht (by omega) (by omega)
    have boundl := (card_union_le T (rows l)).trans (Nat.add_le_add_left (rows_size l) _)
    obtain ⟨w,r,lw,bw,tw,cr⟩ := ih u _ tu (by omega) (by omega)
    let B := T ∪ rows l ∪ rows r
    have bound : B.card < k := by
      have h1 := card_union_le (T ∪ rows l) (rows r)
      have h2 := rows_size r
      have h3 : Fintype.card (Slots D) ≤ (h+1) * Fintype.card (Slots D) := Nat.le_mul_of_pos_left (Fintype.card (Slots D)) (Nat.succ_pos h)
      unfold B
      omega
    obtain ⟨z,lz,bz,_,hz,tz,f⟩ := o.branch large w (by omega) B tw bound
    have hl : rows l ⊆ B := subset_union_right.trans subset_union_left
    have hr : rows r ⊆ B := subset_union_right
    obtain ⟨s,hs,c⟩ := o.join hd small bu bw bz hl hr cl cr f
    refine ⟨z,pack z s,by rw [steps]; omega,(bz.trans bw).trans bu,
      union_subset (subset_union_left.trans (subset_union_left.trans tz)) (rows_sub ?_),c⟩
    rintro (i|i)
    · exact hz
    exact tz (union_subset hl hr (hs i))

include o in
theorem Paint.lower (hd : 1 ≤ D) (small : U ≤ 2^D) (large : 2*k*U^2 < M)
    (time : steps D ≤ H) (space : (D+1)*Fintype.card (Slots D) + 2 ≤ k) :
    2^D ≤ 2*U := by
  obtain ⟨v,p,_,_,hp,cert⟩ := o.evaluate hd small large D a.root ∅ (empty_subset _)
    (by simpa [a.start] using time) (by simpa using space)
  have test : ({v} : Set X) ⊆ o.inside (a.below v) (rows p) {v} := by
    rintro y (rfl : y = v)
    refine ⟨a.self _, ?_⟩
    rintro x _ u (rfl : u = _) c e
    exact ⟨a.self _,⟨_,a.self _,e,le_rfl⟩,_,a.self _,e,le_rfl⟩
  have zero : o.miss p {v} = 0 := by
    apply sum_eq_zero
    intro i _
    have seen : o.seen {v} (p i) := ⟨v,rfl,o.hit _ _ (hp (mem_union_right _ (mem_rows p i)))⟩
    simp [Paint.cost,seen]
  obtain ⟨S,cs,_⟩ := cert {v} test
  rw [zero] at cs
  exact (finish hd cs).trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ S))

theorem capacity (D : ℕ) (hd : 1 ≤ D) :
    (D+1)*Fintype.card (Slots D) + 2 ≤ 256*D^5 := by
  rw [slots hd]
  have h : 0 < D^5 := by positivity
  have le : D^4 ≤ D^5 := Nat.pow_le_pow_right hd (by decide)
  rw [show (D+1)*(64*D^4) = 64*D^5 + 64*D^4 by ring]
  omega

end Packets

open Packets

theorem Packets.finite_bound : Bound := by
  intro D hd
  let k := 256*D^5
  let M := 2*k*(2^D)^2 + 1
  let a := Words.arena k M (steps D) (by unfold k; positivity)
  have fin : Finite (Words.Word k M (steps D)) :=
    (List.finite_length_le _ _).to_subtype
  refine ⟨_,_,fin,fin,fun x y => x ∈ a.bag y, ⟨a.bags⟩, ?_⟩
  intro q hq
  by_cases small : 2*q ≤ 2^D
  · obtain ⟨o⟩ := paint (a := a) hq
    have large : 2*k*(2*q)^2 < M :=
      Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _))
    have h := o.lower hd small large le_rfl (capacity D hd)
    omega
  omega

namespace Packets

private def width (n : ℕ) := 256*(2^n)^5

private theorem above (n : ℕ) : n < width n := by
  have h : 2^n ≤ (2^n)^5 := Nat.le_self_pow (by decide) _
  exact lt_of_lt_of_le Nat.lt_two_pow_self (h.trans (Nat.le_mul_of_pos_left _ (by decide)))

private theorem sandwich {m k : ℕ} (h : width m ≤ k) :
    ∃ n, m ≤ n ∧ width n ≤ k ∧ k < width (n+1) := by
  let P (i : ℕ) := width i ≤ k
  let n := Nat.findGreatest P k
  have mk : m ≤ k := (above m).le.trans h
  refine ⟨n, Nat.le_findGreatest (P := P) mk h, Nat.findGreatest_spec (P := P) mk h, ?_⟩
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := P) (n := k) (Nat.lt_succ_self n)
    ((above (n+1)).le.trans he) he

private theorem square (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

private theorem growth {C d n : ℕ} (h : 16*(C+d+1) ≤ n) :
    4*(C*width (n+1)^d) < 2^(2^n) := by
  have e : 2 + (C + (8 + (n+1)*5)*d) < 2^n := by
    refine lt_of_lt_of_le ?_ (square n (by omega))
    nlinarith [Nat.mul_le_mul_right n h]
  calc
    _ ≤ 4*(2^C*width (n+1)^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    _ = 2^(2 + (C + (8 + (n+1)*5)*d)) := by
      unfold width
      rw [pow_add 2 2, pow_add 2 C, pow_mul 2 _ d, pow_add 2 8, pow_mul 2 (n+1)]
      rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) e

theorem beyond (bound : Bound) : BeyondPowers := by
  intro C d
  refine ⟨width (16*(C+d+1)), ?_⟩
  intro k hk
  obtain ⟨n,hn,le,lt⟩ := sandwich hk
  obtain ⟨R,S,fr,fs,E,⟨b⟩,lower⟩ := bound (2^n) (Nat.pow_pos (by decide))
  have bd : ∀ i, (b.rows i).card + (b.cols i).card ≤ k+1 :=
    fun i => (b.bound i).trans (Nat.add_le_add_right le 1)
  refine ⟨R,S,fr,fs,E,⟨{ b with bound := bd }⟩, ?_⟩
  intro q hq
  have e := lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left lt.le d)))
    (growth (C := C) (d := d) hn)
  have := lower q hq
  omega

end Packets

theorem result : Claim := ⟨finite_bound, beyond finite_bound⟩
