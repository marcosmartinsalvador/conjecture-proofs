import conjectures.meir_moser_squares.SoundVec

/-!
**The checker is right, part 7**: reading all words at the end of a part.
-/

namespace MeirMoser.Check

open Finset

/-- The five groups. -/
def Ld.grp (L : Ld) : ℕ → ℕ → ℕ
  | 0 => L.p
  | 1 => L.s
  | 2 => L.x
  | 3 => L.a
  | _ => L.z

/-- The sum of the fields below `n`. -/
def cum (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i

theorem cum_eq (f : ℕ → ℕ) (n : ℕ) : cum f n = ∑ i ∈ range n, f i := rfl
theorem cum_add (f : ℕ → ℕ) (a b : ℕ) : cum f (a + b) = cum f a + ∑ i ∈ range b, f (a + i) := sum_range_add f a b
theorem le_cum (f : ℕ → ℕ) {i n : ℕ} (h : i < n) : f i ≤ cum f n := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.2 h)

attribute [local irreducible] vec cum mid mid16

/-- The totals are small and nothing lies below the first word. -/
structure Small (L : Ld) : Prop where
  bd : ∀ g < 5, ∀ n, cum (L.grp g) n ≤ 2 ^ 57
  low : ∀ g < 5, ∀ j < 32768, L.grp g j = 0

theorem Small.lt {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (n : ℕ) : cum (L.grp g) n < Y := (h.bd g hg n).trans_lt (by norm_num [Y])
theorem Small.fld {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (j : ℕ) : L.grp g j ≤ 2 ^ 57 := (le_cum _ (Nat.lt_succ_self j)).trans (h.bd g hg _)
theorem Small.fld' {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (j : ℕ) : L.grp g j < Y := (h.fld hg j).trans_lt (by norm_num [Y])

/-- The fields of the group `g` in the word `i`. -/
def Ld.fv (L : Ld) (g i : ℕ) : ℕ := vec Y 32 fun m => L.grp g (32 * i + m)

theorem word_vec (L : Ld) (i : ℕ) : L.word i = ∑ m ∈ range 32, (L.p (32 * i + m) + L.s (32 * i + m) + L.x (32 * i + m)) + Y * vec (Y ^ 32) 5 fun g => L.fv g i := by
  unfold Ld.word
  have e : ∀ g, L.fv g i = blk32 (L.grp g) i := fun g => (blk32_vec _ _).symm
  rw [vec_five, show Y ^ 64 = (Y ^ 32) ^ 2 from pow_mul Y 32 2, show Y ^ 96 = (Y ^ 32) ^ 3 from pow_mul Y 32 3, show Y ^ 128 = (Y ^ 32) ^ 4 from pow_mul Y 32 4,
    e, e, e, e, e]
  simp only [Ld.grp]

theorem Small.fv_lt {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (i : ℕ) : L.fv g i < Y ^ 32 := vec_lt fun _ _ => h.fld' hg _

theorem gr_word {L : Ld} (h : Small L) {g i : ℕ} (hg : g < 5) (hi : i < 2 ^ 20) : gr g (i + L.word i) = L.fv g i := by
  have hlow : i + ∑ m ∈ range 32, (L.p (32 * i + m) + L.s (32 * i + m) + L.x (32 * i + m)) < Y := by
    have h1 : ∑ m ∈ range 32, (L.p (32 * i + m) + L.s (32 * i + m) + L.x (32 * i + m)) ≤ 32 * (3 * 2 ^ 57) := by
      refine (sum_le_card_nsmul _ _ (3 * 2 ^ 57) fun m _ => ?_).trans (by simp)
      have a0 := h.fld (g := 0) (by omega) (32 * i + m)
      have a1 := h.fld (g := 1) (by omega) (32 * i + m)
      have a2 := h.fld (g := 2) (by omega) (32 * i + m)
      simp only [Ld.grp] at a0 a1 a2
      omega
    have : 2 ^ 20 + 32 * (3 * 2 ^ 57) < Y := by norm_num [Y]
    omega
  have e : gr g (i + L.word i) = (i + L.word i) >>> (96 + 3072 * g) % YY := rfl
  have e2 : (2 : ℕ) ^ (96 + 3072 * g) = Y * (Y ^ 32) ^ g := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 3072 = Y ^ 32 from pow_mul 2 96 32]
  rw [e, Nat.shiftRight_eq_div_pow, e2, YY_eq, word_vec, ← add_assoc, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ Y_pos, Nat.div_eq_of_lt hlow, zero_add]
  exact vec_digit (pow_pos Y_pos 32) hg fun j hj => h.fv_lt (by omega) i

/-- What the check of the window `l` says; `bt` is the factor for densities, `o` and `w` the old and the new cap. -/
def Win (L : Ld) (bt l o w : ℕ) : Prop :=
  2 ^ 24 * (cum L.s (l + 16) + ∑ j ∈ range 16, L.p (l + j)) + (bt * ∑ j ∈ range 16, cum L.a (l + j + 1) + 2 ^ 42 * o) ≤
    2 ^ 24 * cum L.x (l + 1) + (bt * ∑ j ∈ range 16, cum L.z (l + j + 1) + 2 ^ 42 * w)

theorem pre_fv {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (i : ℕ) : pre (L.fv g i) (cum (L.grp g) (32 * i)) = vec Y 32 fun m => cum (L.grp g) (32 * i + m + 1) := by
  unfold Ld.fv
  rw [pre_eq]
  · exact vec_congr fun m _ => by rw [add_assoc, cum_add]
  · intro m _
    have := h.lt hg (32 * i + (m + 1))
    rw [cum_add] at this; omega

theorem hif_pre {L : Ld} (h : Small L) {g : ℕ} (hg : g < 5) (i : ℕ) : hif (pre (L.fv g i) (cum (L.grp g) (32 * i))) = cum (L.grp g) (32 * (i + 1)) := by
  rw [pre_fv h hg, hif_eq fun m _ => h.lt hg _, show 32 * i + 31 + 1 = 32 * (i + 1) by ring]

/-- The state while the words are read: `m` holds the word `i`, the others the sums before it. -/
structure St (L : Ld) (i m s x a z : ℕ) : Prop where
  m : ∀ g < 5, gr g m = L.fv g i
  s : s = cum L.s (32 * i)
  x : x = cum L.x (32 * i)
  a : a = cum L.a (32 * i)
  z : z = cum L.z (32 * i)

theorem bet_le {k : ℕ} (hk : 1024 ≤ k) : bet k ≤ 2 ^ 26 := by
  have e : bet k = P364 / (k * k * (k * k)) + 1 := rfl
  have h1 : 1024 * 1024 * (1024 * 1024) ≤ k * k * (k * k) := Nat.mul_le_mul (Nat.mul_le_mul hk hk) (Nat.mul_le_mul hk hk)
  have h2 : P364 / (k * k * (k * k)) ≤ P364 / (1024 * 1024 * (1024 * 1024)) := Nat.div_le_div_left h1 (by norm_num)
  have h3 : P364 / (1024 * 1024 * (1024 * 1024)) + 1 ≤ 2 ^ 26 := by norm_num [P364]
  rw [e]; omega

theorem sum16_le {f : ℕ → ℕ} (h : ∀ j < 16, f j ≤ 2 ^ 57) : ∑ j ∈ range 16, f j ≤ 2 ^ 61 :=
  (sum_le_card_nsmul _ _ (2 ^ 57) fun j hj => h j (mem_range.1 hj)).trans (by simp)

theorem chw_sound {L : Ld} (h : Small L) {k m n s x a z o w : ℕ} (hk : 1024 ≤ k) (hm : St L k m s x a z) (hn : ∀ g < 5, gr g n = L.fv g (k + 1))
    (hc : chw k m n s x a z o w = true) : ∀ i < 32, Win L (bet k) (32 * k + i) (capf o i) (capf w i) := by
  obtain ⟨m0, rfl, rfl, rfl, rfl⟩ := hm
  have e : chw k m n (cum L.s (32 * k)) (cum L.x (32 * k)) (cum L.a (32 * k)) (cum L.z (32 * k)) o w =
    chk (bet k) (pre (gr 1 m) (cum L.s (32 * k))) (pre (gr 2 m) (cum L.x (32 * k))) (pre (gr 3 m) (cum L.a (32 * k))) (pre (gr 4 m) (cum L.z (32 * k))) (gr 0 m)
      (pre (gr 1 n) (hif (pre (gr 1 m) (cum L.s (32 * k))))) (pre (gr 3 n) (hif (pre (gr 3 m) (cum L.a (32 * k)))))
      (pre (gr 4 n) (hif (pre (gr 4 m) (cum L.z (32 * k))))) (gr 0 n) o w := rfl
  rw [e, m0 0 (by omega), m0 1 (by omega), m0 2 (by omega), m0 3 (by omega), m0 4 (by omega), hn 0 (by omega), hn 1 (by omega), hn 3 (by omega), hn 4 (by omega)] at hc
  have p1 := hif_pre h (g := 1) (by omega) k
  have p3 := hif_pre h (g := 3) (by omega) k
  have p4 := hif_pre h (g := 4) (by omega) k
  have q1 := pre_fv h (g := 1) (by omega) k
  have q2 := pre_fv h (g := 2) (by omega) k
  have q3 := pre_fv h (g := 3) (by omega) k
  have q4 := pre_fv h (g := 4) (by omega) k
  have r1 := pre_fv h (g := 1) (by omega) (k + 1)
  have r3 := pre_fv h (g := 3) (by omega) (k + 1)
  have r4 := pre_fv h (g := 4) (by omega) (k + 1)
  simp only [Ld.grp] at p1 p3 p4 q1 q2 q3 q4 r1 r3 r4
  rw [p1, p3, p4, q1, q2, q3, q4, r1, r3, r4] at hc
  have b1 := h.bd 1 (by omega); have b2 := h.bd 2 (by omega); have b3 := h.bd 3 (by omega); have b4 := h.bd 4 (by omega)
  have b0 := h.fld (g := 0) (by omega)
  simp only [Ld.grp] at b0 b1 b2 b3 b4
  have hY : 2 ^ 57 < Y := by norm_num [Y]
  have hY' : 16 * 2 ^ 57 < Y := by norm_num [Y]
  -- the middle fields
  have c1 : mid (vec Y 32 fun m => cum L.s (32 * k + m + 1)) (vec Y 32 fun m => cum L.s (32 * (k + 1) + m + 1)) = vec Y 32 fun m => cum L.s (32 * k + m + 16) :=
    mid_eq' (fun m _ => (b1 _).trans_lt hY) (fun m _ => by rw [show 32 * (k + 1) + m + 1 = 32 * k + (32 + m) + 1 by ring])
      fun m _ => by rw [show 32 * k + (15 + m) + 1 = 32 * k + m + 16 by ring]
  have c2 : ∀ f : ℕ → ℕ, (∀ n, cum f n ≤ 2 ^ 57) → mid16 (vec Y 32 fun m => cum f (32 * k + m + 1)) (vec Y 32 fun m => cum f (32 * (k + 1) + m + 1)) =
      vec Y 32 fun m => ∑ j ∈ range 16, cum f (32 * k + m + j + 1) := fun f hf =>
    mid16_eq' hY' (fun m _ => hf _) (fun m _ => by rw [show 32 * (k + 1) + m + 1 = 32 * k + (32 + m) + 1 by ring])
      fun m _ => sum_congr rfl fun j _ => by rw [show 32 * k + (j + m) + 1 = 32 * k + m + j + 1 by ring]
  have c0 : mid16 (L.fv 0 k) (L.fv 0 (k + 1)) = vec Y 32 fun m => ∑ j ∈ range 16, L.p (32 * k + m + j) :=
    mid16_eq' (F := fun m => L.p (32 * k + m)) hY' (fun m _ => b0 _) (fun m _ => by show L.p _ = L.p _; rw [show 32 * (k + 1) + m = 32 * k + (32 + m) by ring])
      fun m _ => sum_congr rfl fun j _ => by rw [show 32 * k + (j + m) = 32 * k + m + j by ring]
  have hb := bet_le hk
  unfold chk at hc
  rw [c0, c1, c2 L.a b3, c2 L.z b4, capv_eq, capv_eq] at hc
  simp only [show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl, show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl, vec_mul, vec_add] at hc
  have hcap : ∀ o i, capf o i ≤ 2 ^ 20 := fun o i => (Nat.mod_lt _ (by positivity)).le.trans (by norm_num)
  have s0 : ∀ i, ∑ j ∈ range 16, L.p (32 * k + i + j) ≤ 2 ^ 61 := fun i => sum16_le fun j _ => b0 _
  have s3 : ∀ i, ∑ j ∈ range 16, cum L.a (32 * k + i + j + 1) ≤ 2 ^ 61 := fun i => sum16_le fun j _ => b3 _
  have s4 : ∀ i, ∑ j ∈ range 16, cum L.z (32 * k + i + j + 1) ≤ 2 ^ 61 := fun i => sum16_le fun j _ => b4 _
  have e24 : P24 = 2 ^ 24 := by norm_num [P24]
  have e42 : P42 = 2 ^ 42 := by norm_num [P42]
  rw [e24, e42] at hc
  have := lef_sound (fun i _ => ?_) (fun i _ => ?_) hc
  · exact this
  · have t1 := b1 (32 * k + i + 16); have t0 := s0 i; have t3 := Nat.mul_le_mul hb (s3 i); have t := hcap o i
    norm_num at t1 t0 t3 t ⊢; omega
  · have t1 := b2 (32 * k + i + 1); have t3 := Nat.mul_le_mul hb (s4 i); have t := hcap w i
    norm_num at t1 t3 t ⊢; omega

/-- All windows in the word `k` are below the caps. -/
def WinOk (L : Ld) (Co Cn : List ℕ) (k : ℕ) : Prop :=
  ∀ i < 32, Win L (bet k) (32 * k + i) (capf (Co.getD (k - 1024) 0) i) (capf (Cn.getD (k - 1024) 0) i)

/-- How far the lists of caps have been read when the last word is `i`. -/
def rdc (C : List ℕ) (i : ℕ) : List ℕ := C.drop (min i 8416 - 1024)

theorem wrd_sound {L : Ld} (h : Small L) {Co Cn : List ℕ} {i m s x a z n : ℕ} {K : Wc} (hs : St L i m s x a z) (hn : ∀ g < 5, gr g n = L.fv g (i + 1))
    (hc : wrd n K i m s x a z (rdc Co i) (rdc Cn i) = true) :
    (1024 ≤ i → i < 8416 → WinOk L Co Cn i) ∧ ∃ s x a z, St L (i + 1) n s x a z ∧ K (i + 1) n s x a z (rdc Co (i + 1)) (rdc Cn (i + 1)) = true := by
  -- the next state
  have key : ∀ co cn, (frc (Nat.succ i) fun i' => frc (hif (pre (gr 1 m) s)) fun s' => frc (hif (pre (gr 2 m) x)) fun x' =>
      frc (hif (pre (gr 3 m) a)) fun a' => frc (hif (pre (gr 4 m) z)) fun z' => K i' n s' x' a' z' co cn) = true →
      ∃ s x a z, St L (i + 1) n s x a z ∧ K (i + 1) n s x a z co cn = true := by
    intro co cn hk
    simp only [frc_eq] at hk
    refine ⟨_, _, _, _, ⟨hn, ?_, ?_, ?_, ?_⟩, hk⟩
    · rw [hs.m 1 (by omega), hs.s]; exact hif_pre h (g := 1) (by omega) i
    · rw [hs.m 2 (by omega), hs.x]; exact hif_pre h (g := 2) (by omega) i
    · rw [hs.m 3 (by omega), hs.a]; exact hif_pre h (g := 3) (by omega) i
    · rw [hs.m 4 (by omega), hs.z]; exact hif_pre h (g := 4) (by omega) i
  unfold wrd at hc
  beta_reduce at hc
  rw [br_eq, br_eq] at hc
  split_ifs at hc with h1 h2
  · rw [ble_iff] at h1 h2
    refine ⟨fun _ hh => by omega, ?_⟩
    have e : min (i + 1) 8416 = min i 8416 := by omega
    unfold rdc at hc ⊢; rw [e]; exact key _ _ hc
  · rw [ble_iff] at h1 h2
    have e0 : ∀ C : List ℕ, rdc C i = C.drop (i - 1024) := fun C => by unfold rdc; rw [show min i 8416 - 1024 = i - 1024 by omega]
    have e1 : ∀ C : List ℕ, rdc C (i + 1) = C.drop (i - 1024 + 1) := fun C => by unfold rdc; rw [show min (i + 1) 8416 - 1024 = i - 1024 + 1 by omega]
    rw [e0, e0] at hc
    have dr : ∀ (C : List ℕ) (o : ℕ) (C' : List ℕ), C.drop (i - 1024) = o :: C' → C.getD (i - 1024) 0 = o ∧ C.drop (i - 1024 + 1) = C' := by
      intro C o C' hC
      constructor
      · have := congrArg (fun l : List ℕ => l.getD 0 0) hC
        simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
      · rw [← List.tail_drop, hC]; rfl
    cases hco : Co.drop (i - 1024) with
    | nil => rw [hco] at hc; exact absurd hc (by simp)
    | cons o co' =>
      cases hcn : Cn.drop (i - 1024) with
      | nil => rw [hco, hcn] at hc; exact absurd hc (by simp)
      | cons w cn' =>
        rw [hco, hcn] at hc
        have hc' : br (chw i m n s x a z o w) (frc (Nat.succ i) fun i' => frc (hif (pre (gr 1 m) s)) fun s' => frc (hif (pre (gr 2 m) x)) fun x' =>
          frc (hif (pre (gr 3 m) a)) fun a' => frc (hif (pre (gr 4 m) z)) fun z' => K i' n s' x' a' z' co' cn') false = true := hc
        rw [br_and] at hc'
        obtain ⟨o1, o2⟩ := dr _ _ _ hco
        obtain ⟨w1, w2⟩ := dr _ _ _ hcn
        refine ⟨fun hh _ => ?_, ?_⟩
        · unfold WinOk; rw [o1, w1]; exact chw_sound h hh hs hn hc'.1
        · rw [e1, e1, o2, w2]; exact key _ _ hc'.2
  · rw [ble_iff] at h1
    refine ⟨fun hh => absurd hh h1, ?_⟩
    have e : min (i + 1) 8416 - 1024 = min i 8416 - 1024 := by omega
    unfold rdc at hc ⊢; rw [e]; exact key _ _ hc

theorem walk_sound {L : Ld} (h : Small L) {Co Cn : List ℕ} {t : Tr} : ∀ {lo hi i m s x a z : ℕ} {K : Wc}, Rep t lo hi (fun i => i + L.word i) → i + 1 = lo → hi < 2 ^ 20 →
    St L i m s x a z → walk t K i m s x a z (rdc Co i) (rdc Cn i) = true →
    (∀ k, i ≤ k → k + 1 < hi → 1024 ≤ k → k < 8416 → WinOk L Co Cn k) ∧
      ∃ m s x a z, St L (hi - 1) m s x a z ∧ K (hi - 1) m s x a z (rdc Co (hi - 1)) (rdc Cn (hi - 1)) = true := by
  induction t with
  | lf n =>
    intro lo hi i m s x a z K hr hi1 hh hs hc
    obtain ⟨rfl, hn⟩ := hr
    subst hi1
    have hn' : i + 1 + L.word (i + 1) = n := hn
    obtain ⟨h1, s', x', a', z', h2, h3⟩ := wrd_sound h (K := K) hs (n := n) (fun g hg => by rw [← hn']; exact gr_word h hg (by omega)) hc
    refine ⟨fun k k1 k2 k3 k4 => ?_, n, s', x', a', z', h2, h3⟩
    obtain rfl : k = i := by omega
    exact h1 k3 k4
  | nd md l r ihl ihr =>
    intro lo hi i m s x a z K hr hi1 hh hs hc
    obtain ⟨r1, r2, r3, r4⟩ := hr
    have hc' : walk l (walk r K) i m s x a z (rdc Co i) (rdc Cn i) = true := hc
    obtain ⟨a1, m', s', x', a', z', a2, a3⟩ := ihl r3 hi1 (by omega) hs hc'
    obtain ⟨b1, b2⟩ := ihr r4 (by omega) hh a2 a3
    refine ⟨fun k k1 k2 k3 k4 => ?_, b2⟩
    by_cases c : k + 1 < md
    · exact a1 k k1 c k3 k4
    · exact b1 k (by omega) k2 k3 k4

/-- The state before the first word. -/
theorem St.zero {L : Ld} (h : Small L) : St L 1023 0 0 0 0 0 := by
  have h0 : ∀ g < 5, cum (L.grp g) (32 * 1023) = 0 := fun g hg => (cum_eq _ _).trans <| sum_eq_zero fun j hj => h.low g hg j (by have := mem_range.1 hj; omega)
  refine ⟨fun g hg => ?_, (h0 1 (by omega)).symm, (h0 2 (by omega)).symm, (h0 3 (by omega)).symm, (h0 4 (by omega)).symm⟩
  have e1 : L.fv g 1023 = 0 := by
    unfold Ld.fv
    rw [vec_congr (g := fun _ => 0) fun m hm => h.low g hg _ (by omega)]
    simp [vec]
  have e2 : gr g 0 = 0 >>> (96 + 3072 * g) % YY := rfl
  rw [e1, e2]; simp

end MeirMoser.Check
