import conjectures.meir_moser_squares.SoundLoad

/-!
**The checker is right, part 4**: the updates for a family and for a point; the rows over a run of squares.
-/

namespace MeirMoser.Check

open Finset

theorem shl_eq (v k : ℕ) : Nat.shiftLeft v (Nat.mul 96 k) = v * Y ^ k := by
  show v <<< (96 * k) = _
  rw [Nat.shiftLeft_eq, pow_mul]

/-- The load words hold `L`. -/
def TrOk (tr : Tr) (L : Ld) : Prop := Rep tr 1024 9216 (fun i => i + L.word i) ∧ ∀ i < 1024, L.word i = 0

/-- The bins that have a word. -/
def InR (J : ℕ) : Prop := 2 ^ 15 ≤ J ∧ J < 2 ^ 15 + 2 ^ 18

theorem bin_sound {x : ℕ} {c : ℕ → ℕ → Bool} (h : bin x c = true) : ∃ J J₁, c J J₁ = true ∧ InR J ∧ InR J₁ := by
  have h' : c (0x8000 + x % 0x40000) (0x8000 + (x % 0x40000 - (Nat.div (Nat.pow (Nat.div x 0x40000) 3) 0x8000 + 1))) = true := h
  have := Nat.mod_lt x (show 0 < 0x40000 by norm_num)
  exact ⟨_, _, h', ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem ev_sound {J J₁ v D : ℕ} {tr : Tr} {L : Ld} {c : Tr → Bool} (hJ : InR J) (hJ₁ : InR J₁) (ht : TrOk tr L)
    (h : ev J J₁ v (v + D * Y ^ 64) tr c = true) : ∃ tr', c tr' = true ∧ TrOk tr' (L + famL J₁ (J - 1) v D) := by
  obtain ⟨j1, j2⟩ := hJ
  obtain ⟨j3, j4⟩ := hJ₁
  unfold ev at h
  rw [shl_eq, shl_eq] at h
  obtain ⟨t1, h1, r1⟩ := upd_sound ht.1 (show 1024 ≤ Nat.div J₁ 32 from (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega))
    (show Nat.div J₁ 32 < 9216 from (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega)) h
  obtain ⟨t2, h2, r2⟩ := upd_sound r1 (show 1024 ≤ Nat.div J 32 from (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega))
    (show Nat.div J 32 < 9216 from (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega)) h1
  have e : J - 1 + 1 = J := by omega
  refine ⟨t2, h2, r2.congr fun i _ _ => ?_, fun i hi => ?_⟩
  · rw [Ld.word_add, famL_word, e, add_assoc, add_assoc]; rfl
  · rw [Ld.word_add, famL_word, e, ht.2 i hi, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A family between the heights `lo` and `hi`. -/
theorem fml_sound {lo hi J J₁ v D : ℕ} {tr : Tr} {L : Ld} {c : Tr → Bool} (hJ : InR J) (hJ₁ : InR J₁) (ht : TrOk tr L)
    (h : fml lo hi tr J J₁ v (v + D * Y ^ 64) c = true) : (∀ x : ℝ, (lo : ℝ) ≤ U * x → U * x ≤ hi → b (J - 1 + 1) < x ∧ x ≤ b J₁) ∧
      ∃ tr', c tr' = true ∧ TrOk tr' (L + famL J₁ (J - 1) v D) := by
  unfold fml at h
  rw [br_and, br_and, ble_iff, ble_iff] at h
  obtain ⟨h1, h2, h⟩ := h
  have h1 : J₁ ^ 3 * hi ≤ B0 := h1
  have h2 : B0 < J ^ 3 * lo := h2
  refine ⟨fun x x1 x2 => ⟨b_lt_of (lo := lo) ?_ x1, le_b_of (hi := hi) (by have := hJ₁.1; omega) (by linarith) x2⟩, ev_sound hJ hJ₁ ht h⟩
  rw [show J - 1 + 1 = J by have := hJ.1; omega]; linarith

/-! ### Points -/

theorem ptW_add (f g : ℕ → ℕ) (i : ℕ) : ptW (f + g) i = ptW f i + ptW g i := by
  unfold ptW; rw [blk32_add]; simp only [Pi.add_apply, sum_add_distrib]; ring
theorem ptW_one (j v i : ℕ) : ptW (one j v) i = if i = j / 32 then v + v * Y ^ (1 + j % 32) else 0 := by
  unfold ptW; rw [sum32_one, blk32_one]; split_ifs
  · rw [pow_add]; ring
  · rfl

theorem pt1_sound {K : PL} {wt n x i a : ℕ} {u : Up} (h : pt1 K wt n x i a u = true) :
    ∃ i' a' u', K n x i' a' u' = true ∧ ∀ m, (Up.cons i' a' u').val m = (Up.cons i a u).val m + ptW (one x wt) m := by
  unfold pt1 pt2 at h
  rw [shl_eq, br_eq] at h
  have e : ∀ m, ptW (one x wt) m = if m = Nat.div x 32 then Nat.add wt (wt * Y ^ (x % 32 + 1)) else 0 := fun m => by
    rw [ptW_one, Nat.add_comm 1]; rfl
  split_ifs at h with h1
  · rw [beq_iff] at h1
    refine ⟨_, _, _, h, fun m => ?_⟩
    rw [e, ← h1, Up.val_cons, Up.val_cons]
    split_ifs
    · show a + (wt + _) + _ = _; rw [add_right_comm]; rfl
    · simp
  · exact ⟨_, _, _, h, fun m => by rw [e, Up.val_cons]; exact add_comm _ _⟩

/-- One row, counted as a point. -/
theorem pnt2_sound {K : PL} {wt hi n X i a : ℕ} {u : Up} {w h : ℝ} (hX : 32768 ≤ X) (hw : 0 ≤ w) (hwt : w ≤ wt / P44) (hb : b (X + 1) < h) (h2 : U * h ≤ hi)
    (hc : pnt2 K wt hi n X i a u = true) : ∃ x' i' a' u' q, K n x' i' a' u' = true ∧ 1 ≤ x' ∧
      (∀ m, (Up.cons i' a' u').val m = (Up.cons i a u).val m + ptW q m) ∧ LOk {(w, h)} (ptL q) wt 0 := by
  unfold pnt2 at hc
  rw [br_eq] at hc
  split_ifs at hc with k
  · have k' : hi * X ^ 3 ≤ B0 := by rw [mul_comm]; exact ble_iff.1 k
    obtain ⟨i', a', u', c1, c2⟩ := pt1_sound hc
    exact ⟨X, i', a', u', one X wt, c1, by omega, c2, LOk.pnt hw hwt hb (le_b_of (by omega) k' h2) (by omega) (by simp [one])
      fun N => (sum_one_le _ _ _).trans (by omega)⟩
  · unfold pnt3 at hc
    rw [br_and, ble_iff] at hc
    obtain ⟨k1, hc⟩ := hc
    have k' : hi * (X - 1) ^ 3 ≤ B0 := by rw [mul_comm]; exact k1
    obtain ⟨i1, a1, u1, c1, c2⟩ := pt1_sound hc
    obtain ⟨i2, a2, u2, c3, c4⟩ := pt1_sound (K := K) c1
    have hle := le_b_of (by omega) k' h2
    refine ⟨Nat.sub X 1, i2, a2, u2, one X wt + one (Nat.sub X 1) wt, c3, by show 1 ≤ X - 1; omega, fun m => by rw [c4, c2, ptW_add]; ring, ?_⟩
    have hV : ∀ N, ∑ i ∈ range N, (one X wt + one (Nat.sub X 1) wt) i ≤ 2 * wt := fun N => by
      rw [sum_add_fun]; have := sum_one_le X wt N; have := sum_one_le (Nat.sub X 1) wt N; omega
    rcases le_or_gt h (b X) with g | g
    · exact LOk.pnt hw hwt hb g (by omega) (by simp [one]) hV
    · exact LOk.pnt (j := X - 1) hw hwt (by rw [Nat.sub_add_cancel (by omega)]; exact g) hle (by omega)
        (by show wt ≤ _ + one (X - 1) wt (X - 1); simp [one]) hV

/-! ### Lists of rows -/

/-- The rows `(W i, H i)`, `i < k`. -/
def fams (k : ℕ) (W H : ℕ → ℝ) : Multiset (ℝ × ℝ) := (range k).val.map fun i => (W i, H i)

@[simp] theorem fams_zero (W H) : fams 0 W H = 0 := rfl
theorem fams_succ (k : ℕ) (W H : ℕ → ℝ) : fams (k + 1) W H = {(W 0, H 0)} + fams k (fun i => W (i + 1)) (fun i => H (i + 1)) := by
  unfold fams
  rw [range_val, range_val, ← Multiset.coe_range, ← Multiset.coe_range, List.range_succ_eq_map]
  simp [Multiset.singleton_add, Function.comp_def]

/-- The step from the bin of one point to the next. -/
def GoodF (F : ℕ → ℕ → ℕ) : Prop := ∀ Q x, 1 ≤ x → Q < (F Q x + 1) ^ 3

/-- The row `t` stands between `g - f (n + t s)` and `g - f (n + t s) + d`. -/
def Pts (f : ℕ → ℕ) (s g d wt k n : ℕ) (W H : ℕ → ℝ) : Prop := ∀ t < k, 1 ≤ g - f (n + t * s) ∧ ((g - f (n + t * s) : ℕ) : ℝ) ≤ U * H t ∧
  U * H t ≤ ((g - f (n + t * s) + d : ℕ) : ℝ) ∧ U * H t ≤ TT ∧ 0 ≤ W t ∧ W t ≤ wt / P44

theorem Pts.tail {f : ℕ → ℕ} {s g d wt k n : ℕ} {W H : ℕ → ℝ} (h : Pts f s g d wt (k + 1) n W H) :
    Pts f s g d wt k (n + s) (fun i => W (i + 1)) (fun i => H (i + 1)) := fun t ht => by
  have := h (t + 1) (by omega)
  rwa [show n + (t + 1) * s = n + s + t * s by ring] at this

theorem pts_sound {F : ℕ → ℕ → ℕ} (hF : GoodF F) {f : ℕ → ℕ} {s g d wt : ℕ} {c : Up → Bool} : ∀ {k n x i a : ℕ} {u : Up} {W H : ℕ → ℝ},
    Pts f s g d wt k n W H → 1 ≤ x → pts F f s g d wt k c n x i a u = true →
      ∃ u' L, c u' = true ∧ (∀ m, u'.val m = (Up.cons i a u).val m + L.word m) ∧ LOk (fams k W H) L (k * wt) 0 := by
  intro k
  induction k with
  | zero =>
    intro n x i a u W H _ _ h
    exact ⟨_, 0, h, fun m => by rw [Ld.word_zero, add_zero], by rw [fams_zero, Nat.zero_mul]; exact LOk.zero⟩
  | succ k ih =>
    intro n x i a u W H hP hx h
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP 0 (Nat.succ_pos k)
    rw [Nat.zero_mul, Nat.add_zero] at p1 p2 p3
    have h' : pnt2 (pts F f s g d wt k c) wt (g - f n + d) (n + s) (F (B0 / (g - f n)) x) i a u = true := h
    have hn := lt_cube_of_div p1 (hF (B0 / (g - f n)) x hx)
    have hlT : g - f n ≤ TT := by have := p2.trans p4; exact_mod_cast this
    obtain ⟨x', i', a', u', q, h1, h2, h3, h4⟩ := pnt2_sound (big_bin hlT hn) p5 p6 (b_lt_of hn p2) p3 h'
    obtain ⟨u'', L, g1, g2, g3⟩ := ih hP.tail h2 h1
    refine ⟨u'', ptL q + L, g1, fun m => by rw [g2, h3, Ld.word_add, ptL_word]; ring, ?_⟩
    rw [fams_succ]
    have := h4.add g3
    rwa [Nat.zero_add, show wt + k * wt = (k + 1) * wt by ring] at this

theorem rd_sound {cur : ℕ} {tp : List ℕ} {c : ℕ → ℕ → List ℕ → Bool} (h : rd cur tp c = true) : ∃ x cur' tp', c x cur' tp' = true := by
  unfold rd at h
  rw [br_eq] at h
  split_ifs at h
  · cases tp with
    | nil => exact absurd h (by simp)
    | cons a tp' => exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h⟩

theorem add_ok {tr : Tr} {L L' : Ld} {u : Up} {c : Tr → Bool} (ht : TrOk tr L) (hu : ∀ m, u.val m = L'.word m) (hc : tr.add c u = true) :
    ∃ tr', c tr' = true ∧ TrOk tr' (L + L') := by
  obtain ⟨tr', c1, c2, c3⟩ := add_sound ht.1 hc
  refine ⟨tr', c1, c2.congr fun i _ _ => ?_, fun i hi => ?_⟩
  · rw [Pi.add_apply, hu, Ld.word_add, add_assoc]
  · rw [Ld.word_add, ht.2 i hi, ← hu, c3 i hi]

theorem Ld.add_assoc (L M N : Ld) : L + M + N = L + (M + N) := by
  show (⟨_, _, _, _, _⟩ : Ld) = ⟨_, _, _, _, _⟩
  congr 1 <;> exact _root_.add_assoc _ _ _
theorem Ld.add_zero (L : Ld) : L + 0 = L := rfl

theorem ptw_sound {f : ℕ → ℕ} {s g d wt : ℕ} {c : ℕ → List ℕ → Tr → Bool} : ∀ {k n cur : ℕ} {tp : List ℕ} {tr : Tr} {L : Ld} {W H : ℕ → ℝ},
    Pts f s g d wt k n W H → TrOk tr L → ptw f s g d wt k c n cur tp tr = true →
      ∃ cur' tp' tr' L', c cur' tp' tr' = true ∧ TrOk tr' (L + L') ∧ LOk (fams k W H) L' (k * wt) 0 := by
  intro k
  induction k with
  | zero => intro n cur tp tr L W H _ ht h; exact ⟨_, _, _, 0, h, ht, by rw [fams_zero, Nat.zero_mul]; exact LOk.zero⟩
  | succ k ih =>
    intro n cur tp tr L W H hP ht h
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP 0 (Nat.succ_pos k)
    rw [Nat.zero_mul, Nat.add_zero] at p1 p2 p3
    obtain ⟨x, cur1, tp1, h⟩ := rd_sound (c := fun x cur tp => bin x (ptg (g - f n) (g - f n + d) wt tr (ptw f s g d wt k c (n + s) cur tp))) h
    obtain ⟨J, J₁, h, j1, j2⟩ := bin_sound h
    have h' : fml (g - f n) (g - f n + d) tr J J₁ wt (wt + 0 * Y ^ 64) (ptw f s g d wt k c (n + s) cur1 tp1) = true := by
      rw [Nat.zero_mul, Nat.add_zero]; exact h
    obtain ⟨hb, tr1, h, ht1⟩ := fml_sound j1 j2 ht h'
    have hb := hb _ p2 p3
    have hJ : J₁ ≤ J - 1 + 1 := by
      by_contra hc
      have := b_anti (show 1 ≤ J - 1 + 1 by omega) (show J - 1 + 1 ≤ J₁ by omega)
      linarith
    have one : LOk {(W 0, H 0)} (famL J₁ (J - 1) wt 0) wt 0 := by
      refine LOk.fam (w := W 0) (d := 0) hJ ?_ p6 (by simp)
      have := Acc.short (k := 1) (W := W) (H := H) (w := W 0) (J₁ := J₁) (J₂ := J - 1) p5 (fun i hi => by rw [Nat.lt_one_iff.1 hi])
        fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hb
      have e : (range 1).val.map (fun i => (W i, H i)) = {(W 0, H 0)} := rfl
      rw [e] at this
      refine this.mono (fun j _ => ?_) (fun _ _ => le_rfl) (fun l _ => ?_)
      · split_ifs <;> exact le_rfl
      · simp
    obtain ⟨cur', tp', tr', L', c1, c2, c3⟩ := ih hP.tail ht1 h
    refine ⟨cur', tp', tr', _, c1, by rw [← Ld.add_assoc]; exact c2, ?_⟩
    rw [fams_succ]
    have := one.add c3
    rwa [Nat.zero_add, show wt + k * wt = (k + 1) * wt by ring] at this

/-! ### The load of a family -/

theorem ch_eq (ch : ℕ) : ch = ch + 0 * Y ^ 64 := by rw [Nat.zero_mul, Nat.add_zero]

theorem lds_sound {md : ℕ} {f : ℕ → ℕ} {s g d wt k n N R D lo hi V : ℕ} {tr : Tr} {c : ℕ → List ℕ → ℕ → Tr → Bool} {cur : ℕ} {tp : List ℕ} {L : Ld}
    {W H : ℕ → ℝ} {w : ℝ} (ht : TrOk tr L) (hk : 1 ≤ k) (hN : 0 < N) (hR : 0 < R) (hW0 : ∀ t < k, 0 ≤ W t) (hW : ∀ t < k, W t ≤ w) (hw0 : 0 ≤ w) (hw : w ≤ wt / P44)
    (hH : ∀ t < k, (lo : ℝ) ≤ U * H t ∧ U * H t ≤ hi) (hst : ∀ t, t + 1 < k → H t + R / N ≤ H (t + 1)) (hD : w * N / R ≤ 16 * D)
    (hP : LO ≤ lo → hi ≤ TT → ∀ t < k, 1 ≤ g - f (n + t * s) ∧ ((g - f (n + t * s) : ℕ) : ℝ) ≤ U * H t ∧ U * H t ≤ ((g - f (n + t * s) + d : ℕ) : ℝ))
    (h : lds md f s g d wt k n N R D lo hi V tr c cur tp = true) : LO ≤ lo ∧ hi ≤ TT ∧
      ∃ cur' tp' v tr' L', c cur' tp' (V + v) tr' = true ∧ TrOk tr' (L + L') ∧ LOk (fams k W H) L' v v := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold lds at h
  rw [br_and, br_and, ble_iff, ble_iff, br_eq] at h
  obtain ⟨hlo, hhi, h⟩ := h
  refine ⟨hlo, hhi, ?_⟩
  have hP' : Pts f s g d wt k n W H := fun t ht => by
    obtain ⟨a1, a2, a3⟩ := hP hlo hhi t ht
    exact ⟨a1, a2, a3, (hH t ht).2.trans (by exact_mod_cast hhi), hW0 t ht, (hW t ht).trans hw⟩
  split_ifs at h with m1
  · -- one family
    obtain ⟨x, cur', tp', h⟩ := rd_sound h
    obtain ⟨J, J₁, h, j1, j2⟩ := bin_sound h
    have key : ∀ {v D : ℕ} {c : Tr → Bool}, fml lo hi tr J J₁ v (v + D * Y ^ 64) c = true →
        (∀ t < k, b (J - 1 + 1) < H t ∧ H t ≤ b J₁) ∧ J₁ ≤ J - 1 + 1 ∧ ∃ tr', c tr' = true ∧ TrOk tr' (L + famL J₁ (J - 1) v D) := fun h => by
      obtain ⟨a, b'⟩ := fml_sound j1 j2 ht h
      have a := fun t ht => a _ (hH t ht).1 (hH t ht).2
      refine ⟨a, ?_, b'⟩
      by_contra hc
      have := a 0 hk
      have := b_anti (show 1 ≤ J - 1 + 1 by omega) (show J - 1 + 1 ≤ J₁ by omega)
      linarith
    have hJ1 : 1 ≤ J₁ := by have := j2.1; omega
    unfold ld1 at h
    rw [br_eq] at h
    split_ifs at h with m0
    · have h' : fml lo hi tr J J₁ wt (wt + D * Y ^ 64) (c cur' tp' (V + (wt + D))) = true := by
        have e : D * Y ^ 64 = Nat.shiftLeft D 6144 := (shl_eq D 64).symm
        rw [e]; exact h
      obtain ⟨hb, hJ, tr', c1, c2⟩ := key h'
      refine ⟨cur', tp', wt + D, tr', _, c1, c2, LOk.mono (LOk.fam hJ (Acc.family hw0 (by positivity) hW hJ1 hb hst) hw ?_) (fun _ => le_rfl) (by omega) (by omega)⟩
      rwa [div_div_eq_mul_div]
    · obtain ⟨m, hm⟩ : ∃ m, m = Nat.succ (Nat.div (Nat.mul 196608 N) (Nat.mul R (Nat.pow J₁ 4))) := ⟨_, rfl⟩
      have h' : fml lo hi tr J J₁ (wt * bn (Nat.ble k m) k m) (wt * bn (Nat.ble k m) k m + 0 * Y ^ 64) (c cur' tp' (V + wt * bn (Nat.ble k m) k m)) = true := by
        rw [← ch_eq, hm]; exact h
      obtain ⟨hb, hJ, tr', c1, c2⟩ := key h'
      refine ⟨cur', tp', wt * bn (Nat.ble k m) k m, tr', _, c1, c2, LOk.mono (LOk.fam (w := bn (Nat.ble k m) k m * w) (d := 0) hJ ?_ ?_ (by simp))
        (fun _ => le_rfl) le_rfl (Nat.zero_le _)⟩
      · rw [bn_eq]
        split_ifs with hkm
        · refine (Acc.short hw0 hW hb).mono (fun j _ => ?_) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
          split_ifs <;> exact le_rfl
        · refine (Acc.sparse (m := m) (d := R / N) hw0 (by positivity) hW hJ1 hb hst ?_).mono (fun j _ => ?_) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
          · have hJ0 : (0 : ℝ) < J₁ := by exact_mod_cast hJ1
            have hm' : ((196608 * N : ℕ) : ℝ) / ((R * J₁ ^ 4 : ℕ) : ℝ) ≤ m := by
              rw [hm, div_le_iff₀ (by positivity)]
              exact_mod_cast (Nat.lt_mul_div_succ (196608 * N) (show 0 < R * J₁ ^ 4 by positivity)).le.trans (le_of_eq (mul_comm _ _))
            rw [div_le_iff₀ (by positivity)] at hm' ⊢
            push_cast at hm'
            rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hN']
            linarith
          · split_ifs <;> exact le_rfl
      · push_cast; rw [mul_comm, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  · rw [br_eq] at h
    split_ifs at h with m2
    · -- point by point, bins found here
      obtain ⟨x, cur', tp', h⟩ := rd_sound h
      rw [br_eq] at h
      split_ifs at h with hx
      rw [beq_iff] at hx
      have hF : GoodF (Bool.rec (motive := fun _ => ℕ → ℕ → ℕ) nw2 nw (Nat.beq md 2)) := by
        cases Nat.beq md 2 with
        | false => exact fun Q x hx => (nw2_sound hx).1
        | true => exact fun Q x hx => (nw_sound hx).1
      obtain ⟨u, L', c1, c2, c3⟩ := pts_sound hF hP' (by omega) h
      obtain ⟨tr', c4, c5⟩ := add_ok (L' := L') ht (fun m => by rw [c2, Up.val_cons, Up.val_nil]; simp) c1
      exact ⟨cur', tp', k * wt, tr', L', c4, c5, c3.mono (fun _ => le_rfl) le_rfl (Nat.zero_le _)⟩
    · -- point by point, bins given
      obtain ⟨cur', tp', tr', L', c1, c2, c3⟩ := ptw_sound hP' ht h
      exact ⟨cur', tp', k * wt, tr', L', c1, c2, c3.mono (fun _ => le_rfl) le_rfl (Nat.zero_le _)⟩

end MeirMoser.Check
