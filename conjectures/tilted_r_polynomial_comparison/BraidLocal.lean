import conjectures.tilted_r_polynomial_comparison.Moves

/-!
# The block of three roots `e_i - e_j, e_i - e_k, e_j - e_k`: marked paths in both orders

The Yang-Baxter relation of Brenti, Fomin and Postnikov in rank two, as an explicit matching
of marked paths.

`bl_f α γ β u v` is the matching; `bl_left` says that the matching in the other direction
undoes it, which gives injectivity; `bl_maps1`, `bl_maps2` are the two `MapsTo` parts.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- Marks `x, y, z` on three roots `α, γ, β`, `0` elsewhere. -/
def bl_mk (α γ β : PosRoot n) (x y z : ℕ) : PosRoot n → ℕ :=
  fun r => if r = α then x else if r = γ then y else if r = β then z else 0

/-- The matching from the order `[α, γ, β]` to the order `[β, γ, α]`. -/
def bl_f (α γ β : PosRoot n) (u v : ℕ) (p : Finset (PosRoot n) × (PosRoot n → ℕ)) :
    Finset (PosRoot n) × (PosRoot n → ℕ) :=
  if α ∈ p.1 then
    if γ ∈ p.1 then
      if β ∈ p.1 then ({α, γ, β}, bl_mk α γ β (p.2 α + v - u) (p.2 γ + u - v) (p.2 β + v - u))
      else ({α, β}, bl_mk α γ β (p.2 α + p.2 γ) 0 (p.2 γ))
    else if β ∈ p.1 then
      if p.2 α + v ≤ p.2 β then ({β, γ}, bl_mk α γ β 0 (p.2 α) (p.2 β - p.2 α))
      else ({γ, α}, bl_mk α γ β (p.2 α - p.2 β) (p.2 β) 0)
    else p
  else if γ ∈ p.1 then
    if β ∈ p.1 then ({α, β}, bl_mk α γ β (p.2 γ) 0 (p.2 γ + p.2 β)) else p
  else p

/-- The conditions on the marks that the matching uses. -/
def bl_H (α γ β : PosRoot n) (u v : ℕ) (p : Finset (PosRoot n) × (PosRoot n → ℕ)) : Prop :=
  (α ∈ p.1 → γ ∈ p.1 → β ∈ p.1 → u ≤ p.2 α ∧ v ≤ p.2 γ ∧ u ≤ p.2 β) ∧
  (α ∈ p.1 → γ ∈ p.1 → β ∉ p.1 → u ≤ p.2 α) ∧
  (α ∉ p.1 → γ ∈ p.1 → β ∈ p.1 → 1 ≤ p.2 β + u)

theorem bl_f_full {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (a : α ∈ p.1) (b : γ ∈ p.1) (c : β ∈ p.1) : bl_f α γ β u v p =
      ({α, γ, β}, bl_mk α γ β (p.2 α + v - u) (p.2 γ + u - v) (p.2 β + v - u)) := by
  simp [bl_f, a, b, c]

theorem bl_f_ag {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (a : α ∈ p.1) (b : γ ∈ p.1) (c : β ∉ p.1) : bl_f α γ β u v p =
      ({α, β}, bl_mk α γ β (p.2 α + p.2 γ) 0 (p.2 γ)) := by
  simp [bl_f, a, b, c]

theorem bl_f_ab1 {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (a : α ∈ p.1) (b : γ ∉ p.1) (c : β ∈ p.1) (h : p.2 α + v ≤ p.2 β) : bl_f α γ β u v p =
      ({β, γ}, bl_mk α γ β 0 (p.2 α) (p.2 β - p.2 α)) := by
  simp [bl_f, a, b, c, h]

theorem bl_f_ab2 {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (a : α ∈ p.1) (b : γ ∉ p.1) (c : β ∈ p.1) (h : ¬ p.2 α + v ≤ p.2 β) : bl_f α γ β u v p =
      ({γ, α}, bl_mk α γ β (p.2 α - p.2 β) (p.2 β) 0) := by
  simp [bl_f, a, b, c, h]

theorem bl_f_gb {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (a : α ∉ p.1) (b : γ ∈ p.1) (c : β ∈ p.1) : bl_f α γ β u v p =
      ({α, β}, bl_mk α γ β (p.2 γ) 0 (p.2 γ + p.2 β)) := by
  simp [bl_f, a, b, c]

theorem bl_f_id {α γ β : PosRoot n} {u v : ℕ} {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (h1 : ¬ (α ∈ p.1 ∧ γ ∈ p.1)) (h2 : ¬ (α ∈ p.1 ∧ β ∈ p.1)) (h3 : ¬ (γ ∈ p.1 ∧ β ∈ p.1)) :
    bl_f α γ β u v p = p := by
  unfold bl_f; split_ifs <;> tauto

section generic

variable {α γ β : PosRoot n} (hαγ : α ≠ γ) (hαβ : α ≠ β) (hγβ : γ ≠ β)
include hαγ hαβ hγβ

theorem bl_mk_eval (x y z : ℕ) :
    bl_mk α γ β x y z α = x ∧ bl_mk α γ β x y z γ = y ∧ bl_mk α γ β x y z β = z := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [bl_mk, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]

theorem bl_ext {p p' : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hs' : p'.1 ⊆ {α, γ, β})
    (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (hz' : ∀ r, r ∉ p'.1 → p'.2 r = 0)
    (h1 : α ∈ p.1 ↔ α ∈ p'.1) (h2 : γ ∈ p.1 ↔ γ ∈ p'.1) (h3 : β ∈ p.1 ↔ β ∈ p'.1)
    (e1 : p.2 α = p'.2 α) (e2 : p.2 γ = p'.2 γ) (e3 : p.2 β = p'.2 β) : p = p' := by
  have key : ∀ r, r ≠ α → r ≠ γ → r ≠ β → r ∉ p.1 ∧ r ∉ p'.1 := by
    intro r a b c
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hs h; simp only [mem_insert, mem_singleton] at this; tauto
    · have := hs' h; simp only [mem_insert, mem_singleton] at this; tauto
  refine Prod.ext ?_ ?_
  · ext r
    by_cases a : r = α
    · subst a; exact h1
    by_cases b : r = γ
    · subst b; exact h2
    by_cases c : r = β
    · subst c; exact h3
    have := key r a b c; tauto
  · funext r
    by_cases a : r = α
    · subst a; exact e1
    by_cases b : r = γ
    · subst b; exact e2
    by_cases c : r = β
    · subst c; exact e3
    have := key r a b c
    rw [hz r this.1, hz' r this.2]

theorem bl_mk_zero {S : Finset (PosRoot n)} {x y z : ℕ} (ha : α ∉ S → x = 0)
    (hg : γ ∉ S → y = 0) (hb : β ∉ S → z = 0) : ∀ r, r ∉ S → bl_mk α γ β x y z r = 0 := by
  intro r hr
  unfold bl_mk
  split_ifs with h1 h2 h3
  · subst h1; exact ha hr
  · subst h2; exact hg hr
  · subst h3; exact hb hr
  · rfl

theorem bl_f_sub (u v : ℕ) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) : (bl_f α γ β u v p).1 ⊆ {α, γ, β} := by
  unfold bl_f
  split_ifs <;> first | exact hs | (intro r hr; simp only [mem_insert, mem_singleton] at hr ⊢; tauto)

theorem bl_f_zero (u v : ℕ) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hz : ∀ r, r ∉ p.1 → p.2 r = 0) :
    ∀ r, r ∉ (bl_f α γ β u v p).1 → (bl_f α γ β u v p).2 r = 0 := by
  unfold bl_f
  split_ifs <;> first | exact hz |
    (apply bl_mk_zero hαγ hαβ hγβ <;>
      simp [hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm])

theorem bl_card {S : Finset (PosRoot n)} (hs : S ⊆ {α, γ, β}) :
    S.card = (if α ∈ S then 1 else 0) + (if γ ∈ S then 1 else 0) + (if β ∈ S then 1 else 0) := by
  have e : S = ({α, γ, β} : Finset (PosRoot n)).filter (· ∈ S) := by
    ext r; constructor
    · intro h; exact mem_filter.2 ⟨hs h, h⟩
    · intro h; exact (mem_filter.1 h).2
  rw [e, card_filter, sum_insert, sum_insert, sum_singleton]
  · simp only [mem_filter, mem_insert, mem_singleton, true_and]
    by_cases a : α ∈ S <;> by_cases b : γ ∈ S <;> by_cases c : β ∈ S <;>
      simp [a, b, c, add_assoc, hαγ, hαβ, hγβ]
  · simpa using hγβ
  · simp [hαγ, hαβ]

/-- The image of `bl_f`: membership of the three roots and the three marks. -/
theorem bl_f_card (u v : ℕ) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) : (bl_f α γ β u v p).1.card = p.1.card := by
  unfold bl_f
  by_cases a : α ∈ p.1 <;> by_cases b : γ ∈ p.1 <;> by_cases c : β ∈ p.1 <;>
    simp only [a, b, c, ite_true, ite_false] <;>
    (try split_ifs) <;>
    first | rfl |
      (rw [bl_card hαγ hαβ hγβ (by intro r hr; simp only [mem_insert, mem_singleton] at hr ⊢; tauto),
        bl_card hαγ hαβ hγβ hs]
       simp [a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm])

theorem bl_f_sum (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (hH : bl_H α γ β u v p) :
    (bl_f α γ β u v p).2 α + (bl_f α γ β u v p).2 γ = p.2 α + p.2 γ ∧
    (bl_f α γ β u v p).2 γ + (bl_f α γ β u v p).2 β = p.2 γ + p.2 β := by
  obtain ⟨H1, H2, H3⟩ := hH
  have E := fun x y z => bl_mk_eval hαγ hαβ hγβ (α := α) (γ := γ) (β := β) x y z
  unfold bl_f
  by_cases a : α ∈ p.1 <;> by_cases b : γ ∈ p.1 <;> by_cases c : β ∈ p.1 <;>
    simp only [a, b, c, ite_true, ite_false] <;>
    (try split_ifs) <;>
    (try simp only [E]) <;>
    (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c) <;>
    (try have := H1 a b c) <;> (try have := H2 a b c) <;> (try have := H3 a b c) <;>
    first | exact ⟨trivial, trivial⟩ | omega

theorem bl_left_aux (u v : ℕ) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0)
    (h1 : α ∈ (bl_f β γ α v u (bl_f α γ β u v p)).1 ↔ α ∈ p.1)
    (h2 : γ ∈ (bl_f β γ α v u (bl_f α γ β u v p)).1 ↔ γ ∈ p.1)
    (h3 : β ∈ (bl_f β γ α v u (bl_f α γ β u v p)).1 ↔ β ∈ p.1)
    (e1 : (bl_f β γ α v u (bl_f α γ β u v p)).2 α = p.2 α)
    (e2 : (bl_f β γ α v u (bl_f α γ β u v p)).2 γ = p.2 γ)
    (e3 : (bl_f β γ α v u (bl_f α γ β u v p)).2 β = p.2 β) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  have hs1 := bl_f_sub hαγ hαβ hγβ u v hs
  have hs2 := bl_f_sub hγβ.symm hαβ.symm hαγ.symm v u
    (p := bl_f α γ β u v p) (fun r hr => by
      have := hs1 hr; simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp [h])
  have hz1 := bl_f_zero hαγ hαβ hγβ u v hz
  have hz2 := bl_f_zero hγβ.symm hαβ.symm hαγ.symm v u hz1
  exact bl_ext hαγ hαβ hγβ (fun r hr => by
      have := hs2 hr; simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp [h]) hs hz2 hz
    h1 h2 h3 e1 e2 e3

theorem bl_left_full (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (a : α ∈ p.1) (b : γ ∈ p.1) (c : β ∈ p.1) (H : u ≤ p.2 α ∧ v ≤ p.2 γ ∧ u ≤ p.2 β) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c)
  apply bl_left_aux hαγ hαβ hγβ u v hs hz <;>
  · rw [bl_f_full a b c]
    simp [bl_f, bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]
    all_goals (try split_ifs) <;> (try simp [bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]) <;> omega

theorem bl_left_ag (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (a : α ∈ p.1) (b : γ ∈ p.1) (c : β ∉ p.1) (H : u ≤ p.2 α) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c)
  apply bl_left_aux hαγ hαβ hγβ u v hs hz <;>
  · rw [bl_f_ag a b c]
    simp [bl_f, bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]
    all_goals (try split_ifs) <;> (try simp [bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]) <;> omega

theorem bl_left_gb (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (a : α ∉ p.1) (b : γ ∈ p.1) (c : β ∈ p.1) (H : 1 ≤ p.2 β + u) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c)
  apply bl_left_aux hαγ hαβ hγβ u v hs hz <;>
  · rw [bl_f_gb a b c]
    simp [bl_f, bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]
    all_goals (try split_ifs) <;> (try simp [bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]) <;> omega

theorem bl_left_ab1 (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (a : α ∈ p.1) (b : γ ∉ p.1) (c : β ∈ p.1) (h : p.2 α + v ≤ p.2 β) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c)
  apply bl_left_aux hαγ hαβ hγβ u v hs hz <;>
  · rw [bl_f_ab1 a b c h]
    simp [bl_f, bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]
    all_goals (try split_ifs) <;> (try simp [bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]) <;> omega

theorem bl_left_ab2 (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
    {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (a : α ∈ p.1) (b : γ ∉ p.1) (c : β ∈ p.1) (h : ¬ p.2 α + v ≤ p.2 β) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  (try have := hz α a) <;> (try have := hz γ b) <;> (try have := hz β c)
  apply bl_left_aux hαγ hαβ hγβ u v hs hz <;>
  · rw [bl_f_ab2 a b c h]
    simp [bl_f, bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]
    all_goals (try split_ifs) <;> (try simp [bl_mk, a, b, c, hαγ, hαβ, hγβ, hαγ.symm, hαβ.symm, hγβ.symm]) <;> omega

theorem bl_left (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hs : p.1 ⊆ {α, γ, β}) (hz : ∀ r, r ∉ p.1 → p.2 r = 0) (hH : bl_H α γ β u v p) :
    bl_f β γ α v u (bl_f α γ β u v p) = p := by
  obtain ⟨H1, H2, H3⟩ := hH
  by_cases a : α ∈ p.1 <;> by_cases b : γ ∈ p.1 <;> by_cases c : β ∈ p.1
  · exact bl_left_full hαγ hαβ hγβ u v hu hv hs hz a b c (H1 a b c)
  · exact bl_left_ag hαγ hαβ hγβ u v hu hv hs hz a b c (H2 a b c)
  · by_cases h : p.2 α + v ≤ p.2 β
    · exact bl_left_ab1 hαγ hαβ hγβ u v hu hv hs hz a b c h
    · exact bl_left_ab2 hαγ hαβ hγβ u v hu hv hs hz a b c h
  all_goals first
    | exact bl_left_gb hαγ hαβ hγβ u v hu hv hs hz a b c (H3 a b c)
    | (rw [bl_f_id (α := α) (γ := γ) (β := β) (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])]
       rw [bl_f_id (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])])

end generic

/-- The rule `u = [q_b < q_a]`. -/
def bl_u (q : Perm n) (a b : Fin n) : ℕ := if q b < q a then 1 else 0

theorem bl_u_le (q : Perm n) (a b : Fin n) : bl_u q a b ≤ 1 := by
  unfold bl_u; split_ifs <;> omega

theorem bl_mw3 (r1 r2 r3 : PosRoot n) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (q : Perm n) :
    mwalk [r1, r2, r3] S m q = mk_step S m (mk_step S m (mk_step S m (q, 0, True) r1) r2) r3 :=
  rfl

theorem bl_wt3 (r1 r2 r3 : PosRoot n) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (q : Perm n)
    (hz : ∀ r, r ∉ S → m r = 0) :
    (mwalk [r1, r2, r3] S m q).2.1 =
      (m r1 : ℤ) • coroot r1 + (m r2 : ℤ) • coroot r2 + (m r3 : ℤ) • coroot r3 := by
  rw [bl_mw3]
  by_cases h1 : r1 ∈ S <;> by_cases h2 : r2 ∈ S <;> by_cases h3 : r3 ∈ S <;>
    simp [mk_step, h1, h2, h3, hz r1, hz r2, hz r3]

theorem bl_wt_eq (cA cB cG : Fin n → ℤ) (hG : cG = cA + cB) (a g b a' g' b' : ℕ)
    (h1 : a' + g' = a + g) (h2 : g' + b' = g + b) :
    (a : ℤ) • cA + (g : ℤ) • cG + (b : ℤ) • cB = (b' : ℤ) • cB + (g' : ℤ) • cG + (a' : ℤ) • cA := by
  subst hG
  have h1' : (a' : ℤ) + g' = a + g := by exact_mod_cast h1
  have h2' : (g' : ℤ) + b' = g + b := by exact_mod_cast h2
  funext t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-cA t) * h1' + (-cB t) * h2'

theorem bl_root_fst (a b : Fin n) (h : a < b) : (root a b h).1.1 = a := rfl

theorem bl_root_snd (a b : Fin n) (h : a < b) : (root a b h).1.2 = b := rfl

theorem bl_mr (w : Perm n) (a b : Fin n) (h : a < b) (x : Fin n) :
    mulRefl w (root a b h) x = w (Equiv.swap a b x) := rfl

section inst

variable {i j k : Fin n} (hij : i < j) (hjk : j < k)
include hij hjk

theorem bl_ne : root i j hij ≠ root i k (hij.trans hjk) ∧ root i j hij ≠ root j k hjk ∧
    root i k (hij.trans hjk) ≠ root j k hjk := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (show j = k from congrArg (fun r : PosRoot n => r.1.2) h) (ne_of_lt hjk)
  · exact absurd (show i = j from congrArg (fun r : PosRoot n => r.1.1) h) (ne_of_lt hij)
  · exact absurd (show i = j from congrArg (fun r : PosRoot n => r.1.1) h) (ne_of_lt hij)

theorem bl_coroot : coroot (root i k (hij.trans hjk)) =
    coroot (root i j hij) + coroot (root j k hjk) := by
  funext m
  simp only [coroot, root, Pi.add_apply]
  split_ifs <;> omega

theorem bl_perm (q : Perm n) :
    mulRefl (mulRefl q (root i j hij)) (root i k (hij.trans hjk)) =
      mulRefl (mulRefl q (root j k hjk)) (root i j hij) ∧
    mulRefl (mulRefl q (root i k (hij.trans hjk))) (root j k hjk) =
      mulRefl (mulRefl q (root j k hjk)) (root i j hij) ∧
    mulRefl (mulRefl q (root i j hij)) (root j k hjk) =
      mulRefl (mulRefl q (root j k hjk)) (root i k (hij.trans hjk)) ∧
    mulRefl (mulRefl q (root i j hij)) (root j k hjk) =
      mulRefl (mulRefl q (root i k (hij.trans hjk))) (root i j hij) ∧
    mulRefl (mulRefl (mulRefl q (root i j hij)) (root i k (hij.trans hjk))) (root j k hjk) =
      mulRefl (mulRefl (mulRefl q (root j k hjk)) (root i k (hij.trans hjk))) (root i j hij) := by
  have h1 : i ≠ j := ne_of_lt hij
  have h2 : j ≠ k := ne_of_lt hjk
  have h3 : i ≠ k := ne_of_lt (hij.trans hjk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext x
    simp only [bl_mr]
    by_cases a : x = i
    · rw [a]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    by_cases b : x = j
    · rw [b]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    by_cases c : x = k
    · rw [c]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    simp [Equiv.swap_apply_of_ne_of_ne, a, b, c]

theorem bl_end1 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] p.1 p.2 q).2.2) :
    (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p).1 (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p).2 q).1 = (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] p.1 p.2 q).1 := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have hP := bl_perm hij hjk q
  by_cases a : root i j hij ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root j k hjk ∈ p.1 <;>
  first
    | rw [bl_f_full a b c] | rw [bl_f_ag a b c] | rw [bl_f_gb a b c]
    | (rcases em (p.2 (root i j hij) + (bl_u q j k) ≤ p.2 (root j k hjk)) with h | h <;>
        first | rw [bl_f_ab1 a b c h] | rw [bl_f_ab2 a b c h])
    | rw [bl_f_id (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])]
  all_goals
    simp only [bl_mw3] at hv ⊢
    simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢
  all_goals first
    | rfl | exact hP.1 | exact hP.1.symm | exact hP.2.1 | exact hP.2.1.symm
    | exact hP.2.2.1 | exact hP.2.2.1.symm | exact hP.2.2.2.1 | exact hP.2.2.2.1.symm
    | exact hP.2.2.2.2 | exact hP.2.2.2.2.symm

theorem bl_val1 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] p.1 p.2 q).2.2) :
    (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p).1 (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p).2 q).2.2 := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have q1 : q i ≠ q j := fun h => f1 (q.injective h)
  have q2 : q j ≠ q k := fun h => f2 (q.injective h)
  have q3 : q i ≠ q k := fun h => f3 (q.injective h)
  by_cases a : root i j hij ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root j k hjk ∈ p.1 <;>
  first
    | rw [bl_f_full a b c] | rw [bl_f_ag a b c] | rw [bl_f_gb a b c]
    | (rcases em (p.2 (root i j hij) + (bl_u q j k) ≤ p.2 (root j k hjk)) with h | h <;>
        first | rw [bl_f_ab1 a b c h] | rw [bl_f_ab2 a b c h])
    | rw [bl_f_id (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])]
  all_goals
    simp only [bl_mw3] at hv ⊢
    simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢
  all_goals ((try simp only [bl_u] at *); (try split_ifs at *) <;> omega)

theorem bl_H1 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] p.1 p.2 q).2.2) : bl_H (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have q1 : q i ≠ q j := fun h => f1 (q.injective h)
  have q2 : q j ≠ q k := fun h => f2 (q.injective h)
  have q3 : q i ≠ q k := fun h => f3 (q.injective h)
  unfold bl_H
  simp only [bl_mw3] at hv
  by_cases a : root i j hij ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root j k hjk ∈ p.1 <;>
  simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢ <;>
  (simp only [bl_u] at *; split_ifs at * <;> omega)

theorem bl_end2 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] p.1 p.2 q).2.2) :
    (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p).1 (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p).2 q).1 = (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] p.1 p.2 q).1 := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have hP := bl_perm hij hjk q
  by_cases a : root j k hjk ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root i j hij ∈ p.1 <;>
  first
    | rw [bl_f_full a b c] | rw [bl_f_ag a b c] | rw [bl_f_gb a b c]
    | (rcases em (p.2 (root j k hjk) + (bl_u q i j) ≤ p.2 (root i j hij)) with h | h <;>
        first | rw [bl_f_ab1 a b c h] | rw [bl_f_ab2 a b c h])
    | rw [bl_f_id (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])]
  all_goals
    simp only [bl_mw3] at hv ⊢
    simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢
  all_goals first
    | rfl | exact hP.1 | exact hP.1.symm | exact hP.2.1 | exact hP.2.1.symm
    | exact hP.2.2.1 | exact hP.2.2.1.symm | exact hP.2.2.2.1 | exact hP.2.2.2.1.symm
    | exact hP.2.2.2.2 | exact hP.2.2.2.2.symm

theorem bl_val2 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] p.1 p.2 q).2.2) :
    (mwalk [root i j hij, root i k (hij.trans hjk), root j k hjk] (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p).1 (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p).2 q).2.2 := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have q1 : q i ≠ q j := fun h => f1 (q.injective h)
  have q2 : q j ≠ q k := fun h => f2 (q.injective h)
  have q3 : q i ≠ q k := fun h => f3 (q.injective h)
  by_cases a : root j k hjk ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root i j hij ∈ p.1 <;>
  first
    | rw [bl_f_full a b c] | rw [bl_f_ag a b c] | rw [bl_f_gb a b c]
    | (rcases em (p.2 (root j k hjk) + (bl_u q i j) ≤ p.2 (root i j hij)) with h | h <;>
        first | rw [bl_f_ab1 a b c h] | rw [bl_f_ab2 a b c h])
    | rw [bl_f_id (by simp [a, b, c]) (by simp [a, b, c]) (by simp [a, b, c])]
  all_goals
    simp only [bl_mw3] at hv ⊢
    simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢
  all_goals ((try simp only [bl_u] at *); (try split_ifs at *) <;> omega)

theorem bl_H2 (q : Perm n) {p : Finset (PosRoot n) × (PosRoot n → ℕ)}
    (hv : (mwalk [root j k hjk, root i k (hij.trans hjk), root i j hij] p.1 p.2 q).2.2) : bl_H (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have f1 : i ≠ j := ne_of_lt hij
  have f2 : j ≠ k := ne_of_lt hjk
  have f3 : i ≠ k := ne_of_lt (hij.trans hjk)
  have q1 : q i ≠ q j := fun h => f1 (q.injective h)
  have q2 : q j ≠ q k := fun h => f2 (q.injective h)
  have q3 : q i ≠ q k := fun h => f3 (q.injective h)
  unfold bl_H
  simp only [bl_mw3] at hv
  by_cases a : root j k hjk ∈ p.1 <;> by_cases b : root i k (hij.trans hjk) ∈ p.1 <;> by_cases c : root i j hij ∈ p.1 <;>
  simp [mk_step, bl_mk, bl_mr, bl_root_fst, bl_root_snd, Equiv.swap_apply_of_ne_of_ne, a, b, c, n1, n2, n3, n1.symm, n2.symm, n3.symm, f1, f2, f3, f1.symm, f2.symm, f3.symm] at hv ⊢ <;>
  (simp only [bl_u] at *; split_ifs at * <;> omega)

theorem bl_maps1 (q : Perm n) (y : Perm n) (δ : Fin n → ℤ) (s : ℕ) :
    Set.MapsTo (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k))
      (locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s) (locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s) := by
  rintro p ⟨hs, hz, hy, hd, hv, hc⟩
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have hs' : p.1 ⊆ {root i j hij, root i k (hij.trans hjk), root j k hjk} := by simpa using hs
  have hH := bl_H1 hij hjk q hv
  refine ⟨?_, bl_f_zero n1 n2 n3 _ _ hz, ?_, ?_, bl_val1 hij hjk q hv, ?_⟩
  · intro r hr
    have := bl_f_sub n1 n2 n3 _ _ hs' hr
    simp only [mem_insert, mem_singleton] at this
    simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, mem_singleton]
    rcases this with h | h | h <;> simp [h]
  · rw [bl_end1 hij hjk q hv, hy]
  · rw [← hd, bl_wt3 _ _ _ _ _ _ (bl_f_zero n1 n2 n3 _ _ hz), bl_wt3 _ _ _ _ _ _ hz]
    obtain ⟨e1, e2⟩ := bl_f_sum n1 n2 n3 _ _ (bl_u_le q i j) (bl_u_le q j k) hz hH
    exact (bl_wt_eq _ _ _ (bl_coroot hij hjk) _ _ _ _ _ _ e1 e2).symm
  · rw [bl_f_card n1 n2 n3 _ _ hs', hc]

theorem bl_maps2 (q : Perm n) (y : Perm n) (δ : Fin n → ℤ) (s : ℕ) :
    Set.MapsTo (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j))
      (locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s) (locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s) := by
  rintro p ⟨hs, hz, hy, hd, hv, hc⟩
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  have hs' : p.1 ⊆ {root j k hjk, root i k (hij.trans hjk), root i j hij} := by simpa using hs
  have hH := bl_H2 hij hjk q hv
  refine ⟨?_, bl_f_zero n3.symm n2.symm n1.symm _ _ hz, ?_, ?_, bl_val2 hij hjk q hv, ?_⟩
  · intro r hr
    have := bl_f_sub n3.symm n2.symm n1.symm _ _ hs' hr
    simp only [mem_insert, mem_singleton] at this
    simp only [List.toFinset_cons, List.toFinset_nil, mem_insert, mem_singleton]
    rcases this with h | h | h <;> simp [h]
  · rw [bl_end2 hij hjk q hv, hy]
  · rw [← hd, bl_wt3 _ _ _ _ _ _ (bl_f_zero n3.symm n2.symm n1.symm _ _ hz),
      bl_wt3 _ _ _ _ _ _ hz]
    obtain ⟨e1, e2⟩ := bl_f_sum n3.symm n2.symm n1.symm _ _ (bl_u_le q j k) (bl_u_le q i j) hz hH
    exact (bl_wt_eq _ _ _ ((bl_coroot hij hjk).trans (add_comm _ _)) _ _ _ _ _ _ e1 e2).symm
  · rw [bl_f_card n3.symm n2.symm n1.symm _ _ hs', hc]

end inst

theorem braid_local (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ∃ f g : Perm n → Finset (PosRoot n) × (PosRoot n → ℕ) →
        Finset (PosRoot n) × (PosRoot n → ℕ),
      (∀ q y δ s, Set.MapsTo (f q)
        (locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s)
        (locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s)) ∧
      (∀ q y δ s, Set.InjOn (f q)
        (locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s)) ∧
      (∀ q y δ s, Set.MapsTo (g q)
        (locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s)
        (locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s)) ∧
      (∀ q y δ s, Set.InjOn (g q)
        (locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s)) := by
  obtain ⟨n1, n2, n3⟩ := bl_ne hij hjk
  refine ⟨fun q => bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k),
    fun q => bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j),
    fun q y δ s => bl_maps1 hij hjk q y δ s, ?_, fun q y δ s => bl_maps2 hij hjk q y δ s, ?_⟩
  · intro q y δ s p1 hp1 p2 hp2 heq
    have key : ∀ p ∈ locPaths [root i j hij, root i k (hij.trans hjk), root j k hjk] q y δ s,
        bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j)
          (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k) p) = p := by
      rintro p ⟨hs, hz, -, -, hv, -⟩
      exact bl_left n1 n2 n3 _ _ (bl_u_le q i j) (bl_u_le q j k) (by simpa using hs) hz
        (bl_H1 hij hjk q hv)
    have e := congrArg (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j)) heq
    rwa [key p1 hp1, key p2 hp2] at e
  · intro q y δ s p1 hp1 p2 hp2 heq
    have key : ∀ p ∈ locPaths [root j k hjk, root i k (hij.trans hjk), root i j hij] q y δ s,
        bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k)
          (bl_f (root j k hjk) (root i k (hij.trans hjk)) (root i j hij) (bl_u q j k) (bl_u q i j) p) = p := by
      rintro p ⟨hs, hz, -, -, hv, -⟩
      exact bl_left n3.symm n2.symm n1.symm _ _ (bl_u_le q j k) (bl_u_le q i j)
        (by simpa using hs) hz (bl_H2 hij hjk q hv)
    have e := congrArg (bl_f (root i j hij) (root i k (hij.trans hjk)) (root j k hjk) (bl_u q i j) (bl_u q j k)) heq
    rwa [key p1 hp1, key p2 hp2] at e

end TiltedCore
