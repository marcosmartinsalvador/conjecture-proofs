import conjectures.complete_bipartite_pages.Blocks
import conjectures.complete_bipartite_pages.Global

/-! The whole word: `s` blocks of `h = 2 b m q^(2s)` beads, and the number of pages it gives. -/

namespace CompleteBipartitePages

theorem count_congr_lt {p p' : ℕ → Prop} [DecidablePred p] [DecidablePred p'] {n : ℕ}
    (h : ∀ t < n, (p t ↔ p' t)) : Nat.count p n = Nat.count p' n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  exact Finset.filter_congr fun t ht => h t (Finset.mem_range.1 ht)

theorem count_blocks {cb : ℕ → ℕ → Bool} {c : Bool} {h H s : ℕ} (hh : 0 < h)
    (hc : ∀ i < s, Nat.count (fun t => cb i t = c) h = H) :
    ∀ k ≤ s, Nat.count (fun t => cb (t / h) (t % h) = c) (k * h) = k * H := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [add_mul, one_mul, Nat.count_add, ih (by omega), add_mul, one_mul, ← hc k (by omega)]
    congr 1
    apply count_congr_lt
    intro t ht
    have h1 : (k * h + t) / h = k := by
      rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt ht, add_zero]
    have h2 : (k * h + t) % h = t := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [h1, h2]

/-- Enough beads of a colour give an injection from `Fin n`. -/
theorem exists_beads {p : ℕ → Prop} [DecidablePred p] {n N : ℕ} (h : n ≤ Nat.count p N) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i < N) ∧ ∀ i, p (f i) := by
  rw [Nat.count_eq_card_filter_range] at h
  refine ⟨Finset.orderEmbOfCardLe _ h, (Finset.orderEmbOfCardLe _ h).injective, ?_, ?_⟩
  · intro i
    exact Finset.mem_range.1 (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ h i)).1
  · intro i
    exact (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ h i)).2

/-- The error made in one pair of blocks. -/
theorem err_bound {q b d R ex ey Ry h X Y : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (h1 : q * d ≤ h)
    (h2 : q * R ≤ h) (h3 : 1 ≤ d) (h4 : d ≤ R) (h5 : q * ey ≤ ex)
    (hd : d = b * ey) (h6 : q * R ≤ Ry) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : X * ex ≤ h) (hY : Y * Ry ≤ h) :
    d + R + (1 + 2 * d) * X + (1 + 2 * d + 4 * R) * Y ≤ (9 + 3 * b) * h / q := by
  rw [le_div_iff₀ hq]
  have a1 : (1 + 2 * d) * X * q ≤ 3 * b * h := by
    calc (1 + 2 * d) * X * q ≤ (3 * d) * X * q := by gcongr; linarith
      _ = 3 * b * (X * (q * ey)) := by rw [hd]; ring
      _ ≤ 3 * b * (X * ex) := by gcongr
      _ ≤ 3 * b * h := by gcongr
  have a2 : (1 + 2 * d + 4 * R) * Y * q ≤ 7 * h := by
    calc (1 + 2 * d + 4 * R) * Y * q ≤ (7 * R) * Y * q := by gcongr; linarith
      _ = 7 * (Y * (q * R)) := by ring
      _ ≤ 7 * (Y * Ry) := by gcongr
      _ ≤ 7 * h := by linarith
  nlinarith

theorem natdiv_mul_le (x e h : ℕ) (hx : x < h) : ((x / e : ℕ) : ℝ) * e ≤ h := by
  have h1 : x / e * e ≤ h := (Nat.div_mul_le_self x e).trans hx.le
  exact_mod_cast h1

/-- The number of pages for one word. -/
theorem word_pages {θ lam : ℝ} {a b s q m : ℕ} (ha : 0 < a) (hab : a < b)
    (hl : (a : ℝ) = lam * b) (hθ : lam ≤ θ) (hθ1 : 2 * θ ≤ 1)
    (hθ2 : 2 * θ + θ / (1 - lam) = 1) (hq : 0 < q) (hm : 0 < m) {n : ℕ}
    (hn : n ≤ s * (b * m * q ^ (2 * s))) :
    HasBookEmbedding (completeBipartiteGraph (Fin n) (Fin n))
      (2 * b * m * q ^ (2 * s) + (⌊θ * (s * (2 * b * m * q ^ (2 * s) : ℕ)) +
        (s + 1) * (1 + 2 * ((9 + 3 * b) * (2 * b * m * q ^ (2 * s) : ℕ) / q)) +
        2 * ((9 + 3 * b) * (2 * b * m * q ^ (2 * s) : ℕ) / q)⌋₊ + 1)) := by
  have hb : 0 < b := ha.trans hab
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  have l0 : 0 < lam := by by_contra hc; nlinarith
  have l1 : lam < 1 := by by_contra hc; nlinarith
  have hθ0 : 0 ≤ θ := l0.le.trans hθ
  set h := 2 * b * m * q ^ (2 * s) with hhdef
  have hh : 0 < h := by positivity
  let e : ℕ → ℕ := fun i => m * q ^ (s - i)
  let k : ℕ → ℕ := fun i => q ^ (2 * i)
  have he : ∀ i, 0 < e i := fun i => by positivity
  have hk : ∀ i, 0 < k i := fun i => by positivity
  have hR : ∀ i, 0 < b * e i * k i := fun i => Nat.mul_pos (Nat.mul_pos hb (he i)) (hk i)
  let cb : ℕ → ℕ → Bool := fun i t => bc (b * e i * k i) (b * e i) (a * e i) t
  let P : ℕ → ℕ → Pair θ lam := fun α β =>
    mkPair θ lam a b (e α) (e β) (k α) (b * e β * k β) hb hab.le hl (he α) (he β) (hk α)
  have hRform : ∀ i < s, b * e i * k i = b * m * q ^ (s + i) := by
    intro i hi
    simp only [e, k]
    have : q ^ (s + i) = q ^ (s - i) * q ^ (2 * i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hblock : ∀ i < s, h = q ^ (s - i) * (2 * (b * e i * k i)) := by
    intro i hi
    rw [hRform i hi, hhdef]
    have : q ^ (2 * s) = q ^ (s - i) * q ^ (s + i) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hhalf : ∀ c, ∀ i < s, Nat.count (fun t => cb i t = c) h = b * m * q ^ (2 * s) := by
    intro c i hi
    have h1 := count_bc_block (A := a * e i) (hR i) (Dvd.intro _ rfl : b * e i ∣ b * e i * k i) c
      (q ^ (s - i))
    rw [← hblock i hi] at h1
    have h2 := hblock i hi
    have : 2 * (q ^ (s - i) * (b * e i * k i)) = 2 * (b * m * q ^ (2 * s)) := by
      calc 2 * (q ^ (s - i) * (b * e i * k i)) = q ^ (s - i) * (2 * (b * e i * k i)) := by ring
        _ = 2 * b * m * q ^ (2 * s) := by rw [← h2]
        _ = _ := by ring
    exact h1.trans (by omega)
  have hbeads : ∀ c : Bool, ∃ f : Fin n → ℕ, Function.Injective f ∧ (∀ i, f i < s * h) ∧
      ∀ i, cb (f i / h) (f i % h) = c := by
    intro c
    apply exists_beads (p := fun t => cb (t / h) (t % h) = c)
    rw [count_blocks hh (hhalf c) s le_rfl]
    exact hn
  obtain ⟨f, hf, hfN, hfc⟩ := hbeads false
  obtain ⟨g, hg, hgN, hgc⟩ := hbeads true
  refine global (cb := cb) (L := fun α β x y => (P α β).L x y) (θ := θ)
    (E := (9 + 3 * b) * (h : ℕ) / q) hh hθ0 (by positivity) ?_ ?_ f g hf hg hfN hgN hfc hgc
  · intro α β x x' y y' _ _ hx hy _ _ hc hc'
    exact (P α β).L_step l0 l1 hθ hθ1 hθ2 hx hy hc hc'
  · intro α β x y hαβ hβ hx hy
    refine ((P α β).L_bound l0 l1 hθ0 hθ1 x y).trans ?_
    have n1 : q * e β ≤ e α := by
      simp only [e]
      calc q * (m * q ^ (s - β)) = m * q ^ (s - β + 1) := by ring
        _ ≤ m * q ^ (s - α) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    have n2 : q * (b * e α * k α) ≤ b * e β * k β := by
      rw [hRform α (hαβ.trans hβ), hRform β hβ]
      calc q * (b * m * q ^ (s + α)) = b * m * q ^ (s + α + 1) := by ring
        _ ≤ b * m * q ^ (s + β) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    have n3 : b * e β * k β ≤ h := by
      rw [hblock β hβ]
      have : 0 < q ^ (s - β) := by positivity
      nlinarith [hR β]
    have n4 : b * e β ≤ b * e α * k α := by
      rw [hRform α (hαβ.trans hβ)]
      simp only [e]
      calc b * (m * q ^ (s - β)) = b * m * q ^ (s - β) := by ring
        _ ≤ b * m * q ^ (s + α) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    have n5 : q * (b * e β) ≤ h := (Nat.mul_le_mul_left q n4).trans (n2.trans n3)
    have n6 : 1 ≤ b * e β := Nat.mul_pos hb (he β)
    exact err_bound (q := q) (b := b) (d := (b * e β : ℕ)) (R := (b * e α * k α : ℕ))
      (ex := (e α : ℕ)) (ey := (e β : ℕ)) (Ry := (b * e β * k β : ℕ)) (h := (h : ℕ))
      (X := (x / e α : ℕ)) (Y := (y / (b * e β * k β) : ℕ)) hqr hbr.le
      (by exact_mod_cast n5) (by exact_mod_cast n2.trans n3) (by exact_mod_cast n6)
      (by exact_mod_cast n4) (by exact_mod_cast n1)
      (by push_cast; ring) (by exact_mod_cast n2) (by positivity)
      (by positivity) (natdiv_mul_le _ _ _ hx) (natdiv_mul_le _ _ _ hy)

end CompleteBipartitePages
