import conjectures.queue_delay.Count

namespace Delay
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {D M H U : ℕ}

def initBlock (D : ℕ) (v : X) (G : Bank X) : Block D X :=
  ⟨0,fun _ => v,record G⟩

def ready (s : Stack D X) (F : Bank X) : Prop :=
  ∀ A ∈ F, covered A s (A.card * (slots D:ℝ))

theorem birth {s : Stack D X} {v : X} {F G : Bank X} (prev : ready s F)
    (fresh : v ∉ live s) (old : ∀ P ∈ F, v ∉ P)
    (parts : ∀ Q ∈ G, Q ∈ F ∨ ∃ P ∈ F, Q = insert v P) :
    ready (initBlock D v G :: s) G := by
  intro A hA
  have mem : (A,(0:ℝ)) ∈ record G :=
    List.mem_map.mpr ⟨A,by simpa using hA,rfl⟩
  refine ⟨A,0,mem,fun _ _ => Iff.rfl,?_⟩
  rcases parts A hA with e | ⟨B,hB,rfl⟩
  · simpa [initBlock,bill,hits,bit,old _ e] using prev A e
  have eq : agree (live s) (insert v B) B := by
    intro x hx
    have ne : x ≠ v := by rintro rfl; contradiction
    simp [ne]
  have pay : ((insert v B).card:ℝ)*slots D - bill (initBlock D v G) (insert v B) 0 =
      (B.card:ℝ)*slots D := by
    rw [card_insert_of_notMem (old B hB)]
    simp [initBlock,bill,hits,bit]
    ring
  rw [pay]
  exact transfer (prev B hB) eq

namespace Paint

variable {a : Arena X (32*D^3) M H} (o : Paint a U)

theorem process (hd : 1 ≤ D) (small : 1 + H*U ≤ 4^D)
    (large : 2*(32*D^3)*U^2 < M) (time : 2^D < H)
    (n : ℕ) (hn : n ≤ 2^D) :
    ∃ (v : X) (s : Stack D X) (F : Bank X), a.level v = n ∧
      live s ⊆ a.bag v ∧ o.valid v (live s) F ∧ mass s = n ∧
      Shape 0 s ∧ ready s F ∧ energy s ≤ (n:ℝ)*4^D := by
  induction n with
  | zero =>
    refine ⟨a.root,[],{∅},a.start,empty_subset _,o.start,rfl,.empty _,?_,by simp [energy]⟩
    intro A _
    rw [covered]
    positivity
  | succ n ih =>
    obtain ⟨t,s,F,l,bag,bank,m,sh,good,bound⟩ := ih (by omega)
    have cap := stack_size hd sh (show mass s ≤ 2^D by omega)
    obtain ⟨v,G,l',bag',bank',fresh,old,parts⟩ :=
      o.arrive bank large (by omega) bag cap
    let x := initBlock D v G
    have next : ready (x::s) G := birth good fresh old parts
    have sub : live (x::s) ⊆ insert v (live s) := by
      refine union_subset ?_ (subset_insert _ _)
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact mem_insert_self _ _
    obtain ⟨r,shape,im⟩ := carry hd sh x rfl
    have few : G.card ≤ 4^D :=
      bank'.1.trans ((Nat.add_le_add_left
        (Nat.mul_le_mul_right U (show a.level v ≤ H by omega)) 1).trans small)
    refine ⟨v,r,G,by omega,(im.subset.trans sub).trans bag',
      o.thin bank' (im.subset.trans sub),?_,shape,
      fun A hA => im.keep _ _ (next A hA),im.charge.trans ?_⟩
    · simp [im.amount,mass,x,initBlock,m,add_comm]
    · simp only [energy,x,initBlock,pot_record,Nat.cast_succ]
      have h : (G.card:ℝ) ≤ 4^D := by exact_mod_cast few
      linarith

include o in
theorem lower (hd : 1 ≤ D) (small : 1 + H * U ≤ 4^D)
    (large : 2*(32*D^3)*U^2 < M) (time : 2^D < H) : 2^D ≤ 2*U := by
  obtain ⟨v,s,F,l,bags,bank,m,sh,good,bound⟩ :=
    o.process hd small large time (2^D) le_rfl
  obtain ⟨A,ha,sub,le⟩ := o.finish bank large (l.symm ▸ time) bags (stack_size hd sh m.le)
  push_cast at bound
  exact (enough hd m (good A ha) sub bound).trans (Nat.mul_le_mul_left _ le)

end Paint
end
end Delay
open Delay

theorem result : Claim := by
  intro D hd
  let k := 32*D^3
  let H := 2^D+1
  let M := 2*k*(2^D)^2 + 1
  let a := Words.arena k M H (by unfold k; positivity)
  have fin : Finite (Words.Word k M H) := (List.finite_length_le _ _).to_subtype
  refine ⟨_,_,fin,fin,fun x y => x ∈ a.bag y, ⟨a.bags⟩, ?_⟩
  intro q hq
  by_contra! bad
  have lt : 2*q < 2^D := by omega
  obtain ⟨o⟩ := paint (a := a) hq
  have small : 1 + H*(2*q) ≤ 4^D := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 D, pow_mul]
    have h := Nat.mul_le_mul_left H lt
    unfold H at *
    nlinarith
  have large : 2*k*(2*q)^2 < M :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt.le _))
  have := o.lower hd small large (Nat.lt_succ_self _)
  omega
