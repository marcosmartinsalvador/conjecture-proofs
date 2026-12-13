import conjectures.oberwolfach_three.Relabel

namespace Ober.Eleven

/-- Apply f to both endpoints of all ordered edges in a mask. -/
def rebuild (f : ℕ → ℕ) (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::is => (if m.testBit i then 2^(11*f (i/11) + f (i%11)) else 0) ||| rebuild f m is

def transform (f : ℕ → ℕ) (m : ℕ) := rebuild f m (List.range 121)

variable {S T : Night} {x y i j : ℕ} {f : ℕ → ℕ}

theorem bit_rebuild (m i : ℕ) (ks : List ℕ) :
    (rebuild f m ks).testBit i = true ↔
      ∃ k ∈ ks, m.testBit k = true ∧ 11*f (k/11)+f (k%11) = i := by
  induction ks with
  | nil => simp [rebuild]
  | cons k ks ih =>
    rw [rebuild,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.mem_cons]
    split <;> simp only [Nat.testBit_two_pow,Nat.zero_testBit,decide_eq_true_eq] <;> grind

theorem transform_eq (h : Good S) (hf : Permutes f) :
    transform f (arcs 11 S) = arcs 11 (rename f S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [transform,bit_rebuild]
  constructor
  · rintro ⟨k,_,b,rfl⟩
    obtain ⟨x,y,e,hx,hy,rfl⟩ := read_bit b
    rw [show (11*x+y)/11 = x by omega, show (11*x+y)%11 = y by omega]
    apply write_bit (hf.good h)
    rw [sides_rename]
    exact List.mem_map.mpr ⟨_,e,rfl⟩
  · intro b
    obtain ⟨x,y,e,_,_,rfl⟩ := read_bit b
    rw [sides_rename] at e
    obtain ⟨⟨a,c⟩,he,eq⟩ := List.mem_map.mp e
    obtain ⟨hx,hy⟩ := in_bounds h he
    refine ⟨11*a+c,List.mem_range.mpr (by omega),write_bit h he,?_⟩
    rw [show (11*a+c)/11 = a by omega,show (11*a+c)%11 = c by omega]
    exact congrArg (fun p : Arc => 11*p.1+p.2) eq

def relabeler (p x : ℕ) := (p >>> (4*x)) % 16

/-- Each permutation must preserve the first mask and send the second
to one of the proposed representatives. -/
def mapsTo (R : List ℕ) (m p : ℕ) :=
  let f := relabeler p
  (people.map f).isPerm people && (transform f first == first) && R.contains (transform f m)

def transport (R : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, p::ps => mapsTo R x p && transport R xs ps

def Reduces (R L : List ℕ) :=
  ∀ m ∈ L, ∃ f, Permutes f ∧ transform f first = first ∧ transform f m ∈ R

theorem transport_sound {R L : List ℕ} (ps : List ℕ) (h : transport R L ps = true) :
    Reduces R L := by
  induction L generalizing ps with
  | nil => intro m hm; simp at hm
  | cons x xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [transport,Bool.and_eq_true] at h
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · simp only [mapsTo,Bool.and_eq_true,List.isPerm_iff,beq_iff_eq,List.contains_iff_mem] at h
        exact ⟨_,h.1.1.1,h.1.1.2,h.1.2⟩
      exact ih ps h.2 m hm

theorem Reduces.append {R L K : List ℕ} (h : Reduces R L) (g : Reduces R K) :
    Reduces R (L++K) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (h m) (g m)

def neighbors (a : ℕ) (L : List ℕ) := L.filter (free a)

def noPair (L : List ℕ) := L.all fun a => L.all fun b => !free a b
def noTriple (L : List ℕ) := L.all fun a => noPair (neighbors a L)

theorem noTriple_sound {L : List ℕ} (h : noTriple L = true) {a b c : ℕ}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (ab : free a b = true) (ac : free a c = true) (bc : free b c = true) : False := by
  have hh := List.all_eq_true.mp h a ha
  have kb := List.all_eq_true.mp hh b (List.mem_filter.mpr ⟨hb,ab⟩)
  have kc := List.all_eq_true.mp kb c (List.mem_filter.mpr ⟨hc,ac⟩)
  simp [bc] at kc

end Ober.Eleven
