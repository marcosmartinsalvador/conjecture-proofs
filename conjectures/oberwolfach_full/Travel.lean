import conjectures.oberwolfach_full.Tiles

namespace Ober

/-- Prefix lengths are accounted for in the open path. -/
def Close (A : Menu) (b u : ℕ) (L : List ℕ) :=
  ∃ K v, Play A u K v ∧ ((v+b)::K).Perm L

def CanTurn (A : Menu) (B cost : ℕ) (J : List ℕ) :=
  ∀ u h, cost+u ≤ h+B → ∃ v ≤ B, Play A u (h::J) v

variable {A : Menu} {a b u v B d : ℕ} {D L K J : List ℕ}

theorem Play.balance (p : Play A u L v) (c : Certified A a b D) :
    ∃ w, u+16*w = L.sum+v := by
  obtain ⟨f,_,_,hf,_⟩ := c 0
  obtain ⟨w,e,_⟩ := f.assemble hf p
  exact ⟨w,e⟩

theorem Play.pad (unit : A 0 16 []) (h : u ≤ v+15) (e : u%16=v%16) :
    Play A u [] v := by
  have aux (w : ℕ) : Play A u [] (u+16*w) := by
    induction w with
    | zero => simpa using (Play.empty (A:=A) u)
    | succ w ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.cat (.pass unit)
  rw [show v=u+16*((v-u)/16) by omega]
  exact aux _

theorem Close.perm (p : Close A b u K) (e : K.Perm L) : Close A b u L := by
  obtain ⟨M,w,q,t⟩ := p
  exact ⟨_,_,q,t.trans e⟩

theorem Close.pre (p : Close A b v K) (t : Play A u L v) : Close A b u (L++K) := by
  obtain ⟨M,w,q,s⟩ := p
  exact ⟨_,_,t.cat q,List.perm_middle.symm.trans (s.append_left _)⟩

theorem Close.place (p : Close A b a K) (e : (K++D).Perm L) : Placed A a b D L := by
  obtain ⟨M,w,q,s⟩ := p
  exact ⟨_,_,q,(s.append_right _).trans e⟩

theorem Close.last (unit : A 0 16 []) (h : u+b ≤ d+15) (e : (u+b)%16=d%16) :
    Close A b u [d] := by
  have : d = d-b+b := by omega
  exact ⟨[],d-b,Play.pad unit (by omega) (by omega),by rw [← this]⟩

theorem Close.large (unit : A 0 16 []) (plain : CanTurn A B 32 [])
    (c : Certified A a b D) (bound : B+b ≤ 47) (hu : u ≤ B) (ne : L ≠ [])
    (lb : ∀ x ∈ L, 32 ≤ x) (eq : (u+b)%16=L.sum%16) : Close A b u L := by
  induction L generalizing u with
  | nil => contradiction
  | cons h L ih =>
    have hh := lb h (by simp)
    rw [List.sum_cons] at eq
    by_cases z : L=[]
    · subst L
      simp only [List.sum_nil,Nat.add_zero] at eq
      exact last unit (by omega) eq
    obtain ⟨v,hv,p⟩ := plain u h (by omega)
    obtain ⟨w,e⟩ := p.balance c
    simp only [List.sum_cons,List.sum_nil] at e
    exact (ih hv z (fun _ hx => lb _ (List.mem_cons_of_mem _ hx)) (by omega)).pre p

/- A script has zero or more passes and a final turn. -/
namespace Script

def pick (M : List Kind) (i : ℕ) := M[i]?.getD ⟨0,16,[]⟩

theorem pick_mem {M : List Kind} (unit : menu M 0 16 []) (i : ℕ) :
    pick M i ∈ M := by
  unfold pick
  cases h : M[i]? with
  | none => exact unit
  | some p => exact List.mem_of_getElem? h

def run (M : List Kind) : List ℕ → Kind
  | [] => ⟨0,0,[]⟩
  | [i] => pick M i
  | i::j::L =>
    let p := pick M i
    let q := run M (j::L)
    if p.x=0 ∧ q.x>0 then ⟨p.y+q.x,q.y,p.cycles++q.cycles⟩ else ⟨0,0,[]⟩

theorem run_sound {M : List Kind} (unit : menu M 0 16 []) (L : List ℕ)
    (hx : 0 < (run M L).x) (u : ℕ) :
    Play (menu M) u ((u+(run M L).x)::(run M L).cycles) (run M L).y := by
  match L with
  | [] => simp [run] at hx
  | [i] =>
    rw [run] at hx ⊢
    exact .turn (pick_mem unit i) hx
  | i::j::L =>
    rw [run] at hx ⊢
    split at hx
    · rename_i h
      rw [ite_eq_left h]
      have hp : menu M 0 (pick M i).y (pick M i).cycles := by
        unfold menu
        rw [← h.1]
        exact pick_mem unit i
      simp only [← Nat.add_assoc]
      exact ((Play.pass hp).cat (run_sound unit (j::L) h.2 _)).perm List.perm_middle
    · simp at hx

def same (S T : List ℕ) := decide (S=T ∨ S.reverse=T)

theorem same_sound (h : same L K = true) : L.Perm K := by
  rcases of_decide_eq_true h with rfl|rfl
  · exact .refl _
  · exact (List.reverse_perm _).symm

def test (M : List Kind) (B cost : ℕ) (J : List ℕ) (s : List ℕ) (r : ℕ) :=
  let p := run M s
  decide (0<p.x ∧ p.x%16=r ∧ p.x+B≤cost+15 ∧ p.y≤B) && same p.cycles J

def offers (M : List Kind) (B cost : ℕ) (J : List ℕ) (scripts : List (List ℕ)) :=
  (List.range 16).all fun r => test M B cost J (scripts[r]?.getD []) r

theorem offers_sound {M : List Kind} (unit : menu M 0 16 []) {scripts : List (List ℕ)}
    (h : offers M B d J scripts = true) : CanTurn (menu M) B d J := by
  intro u v hv
  let r := (v+16*u-u)%16
  let s := scripts[r]?.getD []
  have t := List.all_eq_true.mp h r (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change test M B d J s r = true at t
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨hx,ex,le,hy⟩,eq⟩ := t
  have p := run_sound unit s hx (v-(run M s).x)
  unfold r at ex
  have z : v-(run M s).x+(run M s).x=v := by omega
  rw [z] at p
  refine ⟨_,hy,?_⟩
  exact (Play.pad unit (u:=u) (v:=v-(run M s).x) (by omega) (by omega)).cat
    (p.perm (.cons _ (same_sound eq)))

end Script
end Ober
