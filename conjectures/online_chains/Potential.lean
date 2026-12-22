import conjectures.online_chains.Spread
import conjectures.online_chains.Game

/-! Whole colours: the potential, good states, copies and drops. -/

namespace OnlineChains
open Finset
open scoped Classical

variable {n : ℕ}

/-- Whole numbers as reals. -/
def up (c : Fin n → Fin n → ℕ) : Mat n := fun a b => (c a b : ℝ)

noncomputable def psi (c : Fin n → Fin n → ℕ) : ℝ := ∑ a, ∑ b, (c a b : ℝ) ^ 2

noncomputable def degR (G : Rel n) (l : Fin n) : ℕ := (univ.filter fun t => G l t).card

/-- On `G` the number `c l t` depends only on `l` and is a multiple of the degree of `l`. -/
def Row (G : Rel n) (c : Fin n → Fin n → ℕ) : Prop :=
  ∀ l t t', G l t → G l t' → c l t = c l t' ∧ degR G l ∣ c l t

def Col (G : Rel n) (c : Fin n → Fin n → ℕ) : Prop := Row (flip' G) (fun a b => c b a)

noncomputable def stage (G : Rel n) (c : Fin n → Fin n → ℕ) : ℝ :=
  (if Row G c then 0 else 1) + (if Col G c then 0 else 1)

theorem stage_nonneg (G : Rel n) (c) : 0 ≤ stage G c := by
  unfold stage; split_ifs <;> norm_num

theorem stage_le (G : Rel n) (c) : stage G c ≤ 2 := by
  unfold stage; split_ifs <;> norm_num

theorem psi_nonneg (c : Fin n → Fin n → ℕ) : 0 ≤ psi c :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The constants of the proof. -/
structure Par (n : ℕ) where
  (N s q : ℝ)
  (B K k : ℕ)
  hN : 2 ≤ N
  hq : 0 ≤ q
  hBpos : 0 < B
  hKpos : 0 < K
  hs : q * (K : ℝ) ^ 2 + 2 * (2 * n) + 2 * n ^ 2 * B + n + 1 ≤ s
  hgain : 2 * (2 * n) + n ≤ q * (N / (2 * K) * (B : ℝ) ^ 2 / 2)
  hk : n * n * k ≤ K
  hstart : n * (N + s * (n * n) + q * (K : ℝ) ^ 2 + 2 * (2 * n)) ≤ k

namespace Par
variable (p : Par n)

noncomputable def R (G : Rel n) (c : Fin n → Fin n → ℕ) : ℝ :=
  p.N + p.s * sz G + p.q * psi c + 2 * n * stage G c

structure Good (G : Rel n) (c : Fin n → Fin n → ℕ) : Prop where
  off : ∀ a b, ¬ G a b → c a b = 0
  tot : ∑ a, ∑ b, c a b ≤ p.K
  val : Val G (up c) (p.R G c)

def Inv (G : Rel n) (c : Fin n → Fin n → ℕ) : Prop :=
  ∃ c' : Fin n → Fin n → ℕ, (∀ a b, c' a b ≤ c a b) ∧ p.Good G c'

theorem s_nonneg : 0 ≤ p.s := by
  refine le_trans ?_ p.hs
  have := p.hq
  positivity

theorem N_le_R (G : Rel n) (c) : p.N ≤ p.R G c := by
  have h1 := mul_nonneg p.s_nonneg (Nat.cast_nonneg (α := ℝ) (sz G))
  have h2 := mul_nonneg p.hq (psi_nonneg c)
  have h3 : 0 ≤ 2 * (n:ℝ) * stage G c := mul_nonneg (by positivity) (stage_nonneg G c)
  unfold R; linarith

theorem R_pos (G : Rel n) (c) : 0 < p.R G c :=
  lt_of_lt_of_le (by linarith [p.hN]) (p.N_le_R G c)

theorem psi_le {c : Fin n → Fin n → ℕ} (h : ∑ a, ∑ b, c a b ≤ p.K) : psi c ≤ (p.K : ℝ) ^ 2 := by
  have h1 : psi c ≤ (∑ a, ∑ b, (c a b : ℝ)) ^ 2 := by
    unfold psi
    rw [← Finset.sum_product', ← Finset.sum_product']
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _
  refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  exact_mod_cast h

/-- The potential falls by a lot when the core shrinks. -/
theorem R_drop {G H : Rel n} {c c' : Fin n → Fin n → ℕ} (h : sz G < sz H)
    (ht : ∑ a, ∑ b, c' a b ≤ p.K) : p.R G c' ≤ p.R H c - (2 * n ^ 2 * p.B + n + 1) := by
  have h1 : (sz G : ℝ) + 1 ≤ sz H := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 p.s_nonneg
  have h3 := mul_le_mul_of_nonneg_left (p.psi_le ht) p.hq
  have h4 := mul_nonneg p.hq (psi_nonneg c)
  have h5 : 0 ≤ 2 * (n:ℝ) * stage H c := mul_nonneg (by positivity) (stage_nonneg H c)
  have h6 : 2 * (n:ℝ) * stage G c' ≤ 2 * n * 2 :=
    mul_le_mul_of_nonneg_left (stage_le G c') (by positivity)
  have := p.hs
  unfold R; linarith

theorem good_drop {G H : Rel n} (hG : IsCore G) {c c' : Fin n → Fin n → ℕ} (h : sz G < sz H)
    (hoff : ∀ a b, ¬ G a b → c' a b = 0) (ht : ∑ a, ∑ b, c' a b ≤ p.K) {r : Mat n}
    (hr : Val G r (p.R H c - 1)) (hc : ∀ a b, G a b → r a b - (2 * n ^ 2 * p.B + n) ≤ c' a b) :
    p.Good G c' := by
  have h1 := p.R_drop (c := c) h ht
  have h2 := p.R_pos G c'
  exact ⟨hoff, ht, (hr.sub hG (by positivity) (by linarith) hc).mono_M h2 (by linarith)⟩

theorem sz_flip (G : Rel n) : sz (flip' G) = sz G := by
  unfold sz
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨a, b⟩ hb
    exact ⟨(b, a), mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2⟩, rfl⟩

theorem Good.flip {G : Rel n} {c : Fin n → Fin n → ℕ} (h : p.Good G c) :
    p.Good (flip' G) (fun a b => c b a) := by
  refine ⟨fun a b hab => h.off b a hab, ?_, ?_⟩
  · rw [Finset.sum_comm]; exact h.tot
  · have e : p.R (flip' G) (fun a b => c b a) = p.R G c := by
      have e1 : psi (fun a b => c b a) = psi c := by unfold psi; rw [Finset.sum_comm]
      have e2 : stage (flip' G) (fun a b => c b a) = stage G c := by
        have : Col (flip' G) (fun a b => c b a) = Row G c := rfl
        unfold stage
        rw [this, add_comm]
        rfl
      unfold R
      rw [e1, e2, sz_flip]
    rw [e]
    exact h.val.flip

theorem Inv.flip {G : Rel n} {c : Fin n → Fin n → ℕ} (h : p.Inv G c) :
    p.Inv (flip' G) (fun a b => c b a) := by
  obtain ⟨c', h1, h2⟩ := h
  exact ⟨_, fun a b => h1 b a, h2.flip⟩

theorem degR_copy {G H : Rel n} (σ : Equiv.Perm (Fin n)) (h : ∀ l m, G l m ↔ H l (σ m))
    (l : Fin n) : degR G l = degR H l := by
  unfold degR
  refine Finset.card_bij (fun m _ => σ m) (fun m hm => ?_) (fun a _ b _ h => σ.injective h)
    (fun b hb => ⟨σ.symm b, ?_, by simp⟩)
  · simpa [← h] using hm
  · simpa [h] using hb

/-- A relabelled copy of a good state is good. -/
theorem good_copy {G H : Rel n} (σ : Equiv.Perm (Fin n)) (h : ∀ l m, G l m ↔ H l (σ m))
    (hsz : sz G = sz H) {c : Fin n → Fin n → ℕ} (hg : p.Good H c) :
    p.Good G (fun l m => c l (σ m)) := by
  have hpsi : psi (fun l m => c l (σ m)) = psi c := by
    unfold psi
    exact Finset.sum_congr rfl fun l _ => Equiv.sum_comp σ fun t => (c l t : ℝ) ^ 2
  have hrow : Row H c → Row G (fun l m => c l (σ m)) := by
    intro hr l t t' ht ht'
    rw [degR_copy σ h]
    exact hr l _ _ ((h _ _).1 ht) ((h _ _).1 ht')
  have hcol : Col H c → Col G (fun l m => c l (σ m)) := by
    intro hr m l l' hl hl'
    have e : degR (flip' G) m = degR (flip' H) (σ m) := by
      unfold degR flip'
      simp only [h]
    rw [e]
    exact hr (σ m) _ _ ((h _ _).1 hl) ((h _ _).1 hl')
  have hst : stage G (fun l m => c l (σ m)) ≤ stage H c := by
    unfold stage
    refine add_le_add ?_ ?_
    · by_cases h1 : Row H c
      · simp [h1, hrow h1]
      · simp only [h1, if_false]; split_ifs <;> norm_num
    · by_cases h1 : Col H c
      · simp [h1, hcol h1]
      · simp only [h1, if_false]; split_ifs <;> norm_num
  refine ⟨fun a b hab => hg.off _ _ (fun h' => hab ((h _ _).2 h')), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hg.tot
    exact Finset.sum_congr rfl fun l _ => Equiv.sum_comp σ fun t => c l t
  · have hR : p.R G (fun l m => c l (σ m)) ≤ p.R H c := by
      have := mul_le_mul_of_nonneg_left hst (show (0:ℝ) ≤ 2 * n by positivity)
      unfold R
      rw [hpsi, hsz]
      linarith
    refine Val.mono_M ⟨fun a b hab => hg.val.pos _ _ ((h _ _).1 hab), hg.val.Mpos,
      fun D hD => ?_⟩ (p.R_pos _ _) hR
    have hD' : DS H (fun l t => D l (σ.symm t)) := by
      refine ⟨fun a b => hD.nonneg _ _, fun a b hab => hD.supp _ _ fun h' => hab ?_, fun a => ?_,
        fun b => hD.col _⟩
      · simpa using (h _ _).1 h'
      · rw [← hD.row a]
        exact Equiv.sum_comp σ.symm fun t => D a t
    refine le_trans (le_of_eq ?_) (hg.val.le _ hD')
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Equiv.sum_comp σ (fun t => D l (σ.symm t) / up c l t)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [up]

/-- What has to be found for one move. -/
def Answer (H G₁ G₂ : Rel n) (c : Fin n → Fin n → ℕ) : Prop :=
  ∃ x : Fin n → Fin n → Fin n → ℕ, (∀ l m t, x l m t ≠ 0 → G₁ l m ∧ G₂ m t) ∧
    (∀ l t, ∑ m, x l m t ≤ c l t) ∧
    p.Inv G₁ (fun l m => ∑ t, x l m t) ∧ p.Inv G₂ (fun m t => ∑ l, x l m t)

theorem Answer.flip {H G₁ G₂ : Rel n} {c : Fin n → Fin n → ℕ}
    (h : p.Answer (flip' H) (flip' G₂) (flip' G₁) (fun a b => c b a)) : p.Answer H G₁ G₂ c := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨fun l m t => x t m l, fun l m t h => (h1 _ _ _ h).symm, fun l t => h2 t l, h4.flip, h3.flip⟩

theorem Good.inv {G : Rel n} {c : Fin n → Fin n → ℕ} (h : p.Good G c) : p.Inv G c :=
  ⟨c, fun _ _ => le_rfl, h⟩

theorem tot₁ {c : Fin n → Fin n → ℕ} (hc : ∑ a, ∑ b, c a b ≤ p.K) {x : Fin n → Fin n → Fin n → ℕ}
    (h : ∀ l t, ∑ m, x l m t ≤ c l t) : ∑ l, ∑ m, ∑ t, x l m t ≤ p.K := by
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) hc
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun t _ => h l t

theorem tot₂ {c : Fin n → Fin n → ℕ} (hc : ∑ a, ∑ b, c a b ≤ p.K) {x : Fin n → Fin n → Fin n → ℕ}
    (h : ∀ l t, ∑ m, x l m t ≤ c l t) : ∑ m, ∑ t, ∑ l, x l m t ≤ p.K := by
  refine le_trans (le_of_eq ?_) (p.tot₁ hc h)
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun l m => ∑ t, x l m t)]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_comm

end Par
end OnlineChains
