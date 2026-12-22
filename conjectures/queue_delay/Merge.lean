import conjectures.queue_delay.Packets

noncomputable section
namespace Delay
open Finset Real
open scoped Classical

variable {X : Type} {D h : ℕ}

def reweight (a : Block D X) (p r q : Packet D X) : Block D X :=
  {a with tests := tilt p r q a.tests}

def join (c d : Block D X) (q : Packet D X) : Block D X :=
  ⟨c.level+1,q,c.tests ++ d.tests⟩

private theorem update {P A : Finset X} {T : Finset X}
    (e : agree T A P) {a : Block D X} {z : ℝ} (m : (P,z) ∈ a.tests)
    {p r q : Packet D X} (hp : rows p ⊆ T) (hr : rows r ⊆ T) (hq : rows q ⊆ T) :
    (P,z + delta p r q A) ∈ (reweight a p r q).tests := by
  have eq : delta p r q A = delta p r q P := by
    unfold delta
    rw [e.hits_eq hp,e.hits_eq hr,e.hits_eq hq]
  rw [eq]
  exact List.mem_map.mpr ⟨(P,z),m,rfl⟩

private theorem account (hd : 1 ≤ D) {a b c d : Block D X}
    (ha : a.level = h) (hb : b.level = h) (hc : c.level = h) (he : d.level = h)
    (q : Packet D X) (A : Finset X) (x y z w u : ℝ) :
    u - bill a A x - bill b A y - bill c A z - bill d A w ≤
    u - bill (reweight a c.p d.p q) A (x + delta c.p d.p q A)
      - bill (reweight b c.p d.p q) A (y + delta c.p d.p q A)
      - bill (join c d q) A (max z w) := by
  simp only [bill,reweight,join,ha,hb,hc,he,pow_succ,Nat.cast_add,Nat.cast_one]
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have eq : 2*D * (delta c.p d.p q A + 1) =
      2 * hits q A - hits c.p A - hits d.p A := by
    unfold delta
    field_simp
    ring
  have pos : 0 ≤ (2:ℝ)^h * D := by positivity
  have le : z+w ≤ 2*max z w := by linarith [le_max_left z w,le_max_right z w]
  linarith only [congrArg (fun t : ℝ => (2:ℝ)^h * t) eq,
    mul_le_mul_of_nonneg_left le pos]

/-- Merge the older two of four equal blocks, charging the sample to
the tests of the two newer ones. -/
theorem four (hd : 1 ≤ D) {a b c d : Block D X}
    (ha : a.level = h) (hb : b.level = h) (hc : c.level = h) (he : d.level = h)
    (s : Stack D X) :
    ∃ a' b' e : Block D X, a'.level = h ∧ b'.level = h ∧ e.level = h+1 ∧
      Improves (a::b::c::d::s) (a'::b'::e::s) := by
  obtain ⟨q,hq,potq⟩ := select hd c.p d.p a.tests b.tests
  let e := join c d q
  let a' := reweight a c.p d.p q
  let b' := reweight b c.p d.p q
  have sub : live (e::s) ⊆ live (c::d::s) := by
    simp only [live,e,join]
    rw [← union_assoc]
    exact union_subset_union hq (Subset.refl _)
  have old : live (b'::e::s) ⊆ live (b::c::d::s) :=
    union_subset_union (Subset.refl _) sub
  refine ⟨a',b',e,ha,hb,by simp [e,join,hc],?_,?_,union_subset_union (Subset.refl _) old,?_⟩
  · simp only [mass,a',b',e,join,reweight,hc,he,pow_succ]
    omega
  · simp only [energy,a',b',e,join,reweight,pot_add]
    linarith only [potq]
  intro A u cv
  obtain ⟨P,x,px,ax,Q,y,qy,ay,R,z,rz,az,S,w,sw,aw,last⟩ := cv
  have l : rows c.p ⊆ live (c::d::s) := subset_union_left
  have r : rows d.p ⊆ live (c::d::s) := subset_union_left.trans subset_union_right
  have pq := hq.trans (union_subset l r)
  have ext : live (c::d::s) ⊆ live (b::c::d::s) := subset_union_right
  have both : ∃ W, (W,max z w) ∈ e.tests ∧ agree (live s) A W := by
    rcases le_total z w with eq|eq
    · rw [max_eq_right eq]
      exact ⟨S,List.mem_append_right _ sw,aw⟩
    rw [max_eq_left eq]
    exact ⟨R,List.mem_append_left _ rz,az.mono subset_union_right⟩
  obtain ⟨W,mem,ag⟩ := both
  refine ⟨P,_,update ax px (l.trans ext) (r.trans ext) (pq.trans ext),ax.mono old,
    Q,_,update ay qy l r pq,ay.mono sub,W,_,mem,ag,?_⟩
  exact increase last (account hd ha hb hc he q A x y z w u)

theorem carry (hd : 1 ≤ D) {s : Stack D X} (sh : Shape h s) (a : Block D X)
    (ha : a.level = h) :
    ∃ t, Shape h t ∧ Improves (a::s) t := by
  induction sh generalizing a with
  | empty => exact ⟨_,Shape.one ha (.empty _),unchanged _⟩
  | one hb rest _ => exact ⟨_,Shape.two ha hb rest,unchanged _⟩
  | two hb hc rest _ => exact ⟨_,Shape.three ha hb hc rest,unchanged _⟩
  | @three h b c d s hb hc he rest ih =>
    obtain ⟨a',b',e,ha',hb',l,step⟩ := four hd ha hb hc he s
    obtain ⟨t,shape,ok⟩ := ih e l
    exact ⟨_,Shape.two ha' hb' shape,step.trans ((ok.push b').push a')⟩

end Delay
