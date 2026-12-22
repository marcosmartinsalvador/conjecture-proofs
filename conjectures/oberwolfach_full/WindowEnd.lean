import conjectures.oberwolfach_full.Window

namespace Ober.Window

def flipLast (q : Cut) (p : Kind) (v b : ℕ) :=
  let d := q.todo.sum
  decide (q.todo=[d] ∧ p.y+b≤d+15 ∧ (p.y+b)%16=d%16) && fits q p [v]

def special (trace : Option (List ℕ)) (v : ℕ) (D : List ℕ) :=
  match trace with
  | none => false
  | some P => decide ((v::P)++D = [v] ∨ ((v::P)++D).reverse ∈ Data.exceptions)

def last (s : State) (M : List Kind) (v b : ℕ) (D : List ℕ) (j : ℕ) :=
  decide ((s.y+b)%16≠v%16 ∨ s.y+b≤v+15) || special s.trace v D ||
    flipLast (s.select 1) (Script.pick M j) v b

variable {A : Menu} {M : List Kind} {P D L K : List ℕ} {a b v j B u : ℕ} {s : State}

theorem flip_sound (unit : menu M 0 16 []) {q : Cut} (z : q.valid (menu M) a P)
    (test : flipLast q (Script.pick M j) v b = true) : Close (menu M) b a (v::P) := by
  simp only [flipLast,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨eq,le,mod⟩,fit⟩ := test
  obtain ⟨K,t,e⟩ := z
  have p := fits_sound unit (Script.pick_mem unit j) fit
  have x := ((Close.last unit le mod).pre p).pre t
  apply x.perm
  rw [eq] at e
  exact List.perm_append_comm.trans (e.cons _)

theorem last_sound (unit : menu M 0 16 []) (c : Certified (menu M) a b D)
    (h : s.valid (menu M) a P) (ne : 2 ≤ L.length) (hn : 3 ≤ L.sum)
    (eq : (s.y+b)%16=v%16) (perm : ((v::P)++D).Perm L)
    (test : last s M v b D j = true) : OP L := by
  simp only [last,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with ((z | z) | z) | z
  · contradiction
  · exact finish c hn (((Close.last unit z eq).pre h.1).place
      (List.Perm.append_right D (List.perm_append_comm (l₂:=[v])) |>.trans perm))
  · unfold special at z
    cases t : s.trace with
    | none => simp [t] at z
    | some J =>
      have := h.2.2 _ t
      subst J
      rw [t] at z
      rcases of_decide_eq_true z with e|e
      · rw [← perm.length_eq,e] at ne
        simp at ne
      exact (Data.direct e).perm ((List.reverse_perm _).trans perm)
  · exact finish c hn ((flip_sound unit (h.select _) z).place perm)

/-- Above this point a plain turn always returns to an open path of
length at most B. The rest of the sorted list can use plain turns too. -/
def cutoff (s : State) (B : ℕ) := max 32 (32+s.y-B)

theorem beyond (unit : A 0 16 []) (plain : CanTurn A B 32 []) (c : Certified A a b D)
    (bound : B+b ≤ 47) (hv : cutoff s B ≤ v) (lb : ∀ x ∈ K, v ≤ x)
    (eq : (s.y+b)%16=(v::K).sum%16) : Close A b s.y (v::K) := by
  unfold cutoff at hv
  rw [List.sum_cons] at eq
  by_cases hk : K=[]
  · subst K
    rw [List.sum_nil,Nat.add_zero] at eq
    exact .last unit (by omega) eq
  obtain ⟨y,hy,p⟩ := plain s.y v (by omega)
  obtain ⟨w,ew⟩ := p.balance c
  simp only [List.sum_cons,List.sum_nil] at ew
  exact (Close.large unit plain c bound hy hk
    (fun x hx => by have := lb x hx; omega) (by omega)).pre p

end Ober.Window
