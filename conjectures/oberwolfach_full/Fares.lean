import conjectures.oberwolfach_full.Travel

namespace Ober

def Short (d : ℕ) := 3 ≤ d ∧ d < 32

/-- A through piece for J leaves at most cost - J.sum open edges. -/
def Passes (A : Menu) (cost : ℕ) (J : List ℕ) :=
  ∃ y, y+J.sum ≤ cost ∧ ∀ u, Play A u J (u+y)

structure Fares (A : Menu) (B : ℕ) (E : List ℕ) : Prop where
  unit : A 0 16 []
  plain : CanTurn A B 32 []
  single : ∀ d, Short d → CanTurn A B 45 [d]
  pay : ∀ d, Short d → Passes A (if d ∈ E then 48 else 32) [d]
  pair : ∀ d ∈ E, ∀ e ∈ E, Passes A 80 [d,e] ∧ CanTurn A B (89-d) [d,e]

namespace Script

structure Ticket where
  pass : ℕ
  use : List (List ℕ)

def ticket (M : List Kind) (B price cost : ℕ) (J : List ℕ) (t : Ticket) :=
  let p := pick M t.pass
  decide (p.x=0 ∧ p.y+J.sum≤price) && same p.cycles J && offers M B cost J t.use

theorem ticket_sound {M : List Kind} {B price cost : ℕ} {J : List ℕ} {t : Ticket}
    (unit : menu M 0 16 []) (h : ticket M B price cost J t = true) :
    Passes (menu M) price J ∧ CanTurn (menu M) B cost J := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,eq⟩,o⟩ := h
  refine ⟨⟨_,hy,fun u => ?_⟩,offers_sound unit o⟩
  have hp : menu M 0 (pick M t.pass).y (pick M t.pass).cycles := by
    unfold menu
    rw [← hx]
    exact pick_mem unit _
  exact (Play.pass hp).perm (same_sound eq)

def check (M : List Kind) (B : ℕ) (E : List ℕ) (U : List (List ℕ))
    (S : List Ticket) (T : List (List Ticket)) :=
  decide (⟨0,16,[]⟩ ∈ M) && offers M B 32 [] U &&
    ((List.range 32).all fun d => decide (d<3) ||
      ticket M B (if d ∈ E then 48 else 32) 45 [d] (S[d]?.getD ⟨0,[]⟩)) &&
    E.all fun d => E.all fun e =>
      ticket M B 80 (89-d) [d,e] ((T[d]?.getD [])[e]?.getD ⟨0,[]⟩)

theorem check_sound {M : List Kind} {B : ℕ} {E : List ℕ} {U : List (List ℕ)}
    {S : List Ticket} {T : List (List Ticket)} (h : check M B E U S T = true) :
    Fares (menu M) B E := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨unit,plain⟩,single⟩,pairs⟩ := h
  have one (d : ℕ) (hd : Short d) := ticket_sound unit
    ((single d (List.mem_range.mpr hd.2)).resolve_left (Nat.not_lt.mpr hd.1))
  exact ⟨unit,offers_sound unit plain,fun d hd => (one d hd).2,fun d hd => (one d hd).1,
    fun d hd e he => ticket_sound unit (pairs d hd e he)⟩

end Script
end Ober
