import conjectures.queue_delay.Weights

noncomputable section
namespace Delay
open Finset Real
open scoped Classical

structure Block (D : ℕ) (X : Type) where
  level : ℕ
  p : Packet D X
  tests : Tests X

abbrev Stack (D : ℕ) (X : Type) := List (Block D X)
variable {D : ℕ} {X : Type}

def mass : Stack D X → ℕ
  | [] => 0
  | a::s => 2^a.level + mass s

def energy : Stack D X → ℝ
  | [] => 0
  | a::s => pot a.tests + energy s

def live : Stack D X → Finset X
  | [] => ∅
  | a::s => rows a.p ∪ live s

theorem space (s : Stack D X) : (live s).card ≤ s.length * slots D := by
  induction s with
  | nil => simp [live]
  | cons a s ih =>
    rw [live,List.length_cons,Nat.succ_mul,add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add (rows_size a.p) ih)

def agree (T A B : Finset X) : Prop := ∀ x ∈ T, x ∈ A ↔ x ∈ B

theorem agree.mono {T S A B : Finset X} (h : agree T A B) (e : S ⊆ T) : agree S A B :=
  fun x hx => h x (e hx)

theorem agree.hits_eq {T A B : Finset X} (h : agree T A B) {p : Packet D X}
    (e : rows p ⊆ T) : hits p A = hits p B := by
  refine sum_congr rfl fun i _ => ?_
  simp only [bit,h _ (e (mem_rows p i))]

def bill (a : Block D X) (A : Finset X) (z : ℝ) : ℝ :=
  2^a.level * (hits a.p A - D * (a.level + z))

/-- Each block chooses one test agreeing with the actual history on
all older live rows. Its log weight z pays part of the block's hits. -/
def covered (A : Finset X) : Stack D X → ℝ → Prop
  | [], u => 0 ≤ u
  | a::s, u => ∃ B z, (B,z) ∈ a.tests ∧ agree (live s) A B ∧
                   covered A s (u - bill a A z)

theorem increase {A : Finset X} {s : Stack D X} {u v : ℝ}
    (c : covered A s u) (le : u ≤ v) : covered A s v := by
  induction s generalizing u v with
  | nil => exact le_trans c le
  | cons a s ih =>
    obtain ⟨B,z,h,e,t⟩ := c
    exact ⟨B,z,h,e,ih t (by linarith)⟩

theorem transfer {A B : Finset X} {s : Stack D X} {u : ℝ}
    (c : covered A s u) (e : agree (live s) B A) : covered B s u := by
  induction s generalizing u with
  | nil => exact c
  | cons a s ih =>
    obtain ⟨P,z,h,g,t⟩ := c
    have old := e.mono (show live s ⊆ live (a::s) from subset_union_right)
    have eq : bill a B z = bill a A z := by
      unfold bill
      rw [e.hits_eq (p := a.p) subset_union_left]
    exact ⟨P,z,h,fun x hx => (old x hx).trans (g x hx),eq.symm ▸ ih t old⟩

structure Improves (s t : Stack D X) : Prop where
  amount : mass t = mass s
  charge : energy t ≤ energy s
  subset : live t ⊆ live s
  keep : ∀ A u, covered A s u → covered A t u

theorem unchanged (s : Stack D X) : Improves s s :=
  ⟨rfl,le_rfl,Subset.refl _,fun _ _ h => h⟩

theorem Improves.trans {s t r : Stack D X} (h : Improves s t) (j : Improves t r) :
    Improves s r :=
  ⟨j.amount.trans h.amount,j.charge.trans h.charge,j.subset.trans h.subset,
    fun A u c => j.keep A u (h.keep A u c)⟩

theorem Improves.push {s t : Stack D X} (h : Improves s t) (a : Block D X) :
    Improves (a::s) (a::t) := by
  refine ⟨by simp [mass,h.amount],add_le_add le_rfl h.charge,
    union_subset_union (Subset.refl _) h.subset,?_⟩
  intro A u c
  obtain ⟨B,z,w,e,cs⟩ := c
  exact ⟨B,z,w,e.mono h.subset,h.keep _ _ cs⟩

/-- At each level keep at most three blocks, newest first. -/
inductive Shape : ℕ → Stack D X → Prop
  | empty (h) : Shape h []
  | one {h a s} : a.level = h → Shape (h+1) s → Shape h (a::s)
  | two {h a b s} : a.level = h → b.level = h → Shape (h+1) s → Shape h (a::b::s)
  | three {h a b c s} : a.level = h → b.level = h → c.level = h →
      Shape (h+1) s → Shape h (a::b::c::s)

theorem length_bound {h : ℕ} {s : Stack D X} (sh : Shape h s) (small : mass s < 2^D) :
    s.length ≤ 3*(D-h) := by
  induction sh with
  | empty => simp
  | @one h a s ha t ih =>
    simp only [mass,ha] at small
    have step : (2:ℕ)^h < 2^D := lt_of_le_of_lt (Nat.le_add_right _ _) small
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      step
    have := ih (lt_of_le_of_lt (Nat.le_add_left _ _) small)
    simp only [List.length_cons]
    omega
  | @two h a b s ha hb t ih =>
    simp only [mass,ha,hb] at small
    have step : (2:ℕ)^h < 2^D := lt_of_le_of_lt (Nat.le_add_right _ _) small
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      step
    have := ih (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)) small)
    simp only [List.length_cons]
    omega
  | @three h a b c s ha hb hc t ih =>
    simp only [mass,ha,hb,hc] at small
    have step : (2:ℕ)^h < 2^D := lt_of_le_of_lt (Nat.le_add_right _ _) small
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      step
    have := ih (lt_of_le_of_lt ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) small)
    simp only [List.length_cons]
    omega

end Delay
