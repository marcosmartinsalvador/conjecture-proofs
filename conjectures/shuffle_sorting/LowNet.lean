import conjectures.shuffle_sorting.LowRec

/-! The lower bound of Plaxton and Suel, part 4: the steps of a shuffle network, and the count. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- The register of a string of bits, the lowest bit first. -/
def numL : (k : ℕ) → V k → ℕ
  | 0, _ => 0
  | k + 1, v => 2 * numL k (Fin.tail v) + (v 0).toNat

lemma numL_cons {k : ℕ} (b : Bool) (u : V k) : numL (k + 1) (Fin.cons b u) = 2 * numL k u + b.toNat := by simp [numL]

lemma numL_lt : ∀ (k : ℕ) (v : V k), numL k v < 2 ^ k
  | 0, _ => by simp [numL]
  | k + 1, v => by
    have := numL_lt k (Fin.tail v)
    have h2 := Bool.toNat_le (v 0)
    rw [numL, pow_succ]; omega

lemma numL_inj : ∀ (k : ℕ), Function.Injective (numL k)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | k + 1 => fun v w h => by
    simp only [numL] at h
    have h1 := Bool.toNat_le (v 0)
    have h2 := Bool.toNat_le (w 0)
    have h3 : Fin.tail v = Fin.tail w := numL_inj k (by omega)
    have h4 : v 0 = w 0 := by
      have : (v 0).toNat = (w 0).toNat := by omega
      revert this; generalize v 0 = a; generalize w 0 = b; revert a b; decide
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, h3, h4]

/-- The strings in the order of the registers. -/
lemma exists_order (k : ℕ) : ∃ e : Fin (2 ^ k) ≃ V k, ∀ i, numL k (e i) = i := by
  have h : Function.Bijective (fun v : V k => (⟨numL k v, numL_lt k v⟩ : Fin (2 ^ k))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun v w h => numL_inj k (by simpa using h), by simp [V]⟩
  refine ⟨(Equiv.ofBijective _ h).symm, fun i => ?_⟩
  have := (Equiv.ofBijective _ h).apply_symm_apply i
  exact congrArg Fin.val this

lemma step_side {α : Type} [LinearOrder α] (h : ℕ) (op : ℕ → Op) (y : ℕ → α) (c : ℕ) (b : Bool) :
    step h op y (2 * c + b.toNat) = sideG (op c) b (y c) (y (h + c)) := by
  have h1 : (2 * c + b.toNat) / 2 = c := by have := Bool.toNat_le b; omega
  have h2 : (2 * c + 1) / 2 = c := by omega
  cases b <;> simp [step, sideG, h2, Nat.add_mod]

/-- `l` steps are one pass on `l` bits, for each value of the other bits. -/
lemma steps_pass (h : ℕ) (net : List (ℕ → Op)) : ∀ (m q : ℕ), q < 2 ^ m → 2 * h = 2 ^ (net.length + m) →
    ∃ o : OpsL net.length, ∀ (α : Type) [LinearOrder α] (x : ℕ → α) (v : V net.length),
      run h net x (q * 2 ^ net.length + numL _ v) = gbL _ o α (fun u => x (q + 2 ^ m * numL _ u)) v := by
  suffices H : ∀ (l : ℕ) (net : List (ℕ → Op)), net.length = l → ∀ (m q : ℕ), q < 2 ^ m → 2 * h = 2 ^ (l + m) →
      ∃ o : OpsL l, ∀ (α : Type) [LinearOrder α] (x : ℕ → α) (v : V l),
        run h net x (q * 2 ^ l + numL _ v) = gbL _ o α (fun u => x (q + 2 ^ m * numL _ u)) v from H _ net rfl
  intro l
  induction l with
  | zero =>
    intro net hl m q _ _
    rw [List.length_eq_zero_iff] at hl
    subst hl
    exact ⟨(), fun α _ x v => by simp [run, gbL, numL]⟩
  | succ l ih =>
    intro net hl m q hq hh
    obtain ⟨net', op, rfl⟩ : ∃ net' op, net = net' ++ [op] := by
      refine ⟨net.dropLast, net.getLast (by rintro rfl; simp at hl), (List.dropLast_append_getLast _).symm⟩
    have hl' : net'.length = l := by simpa using hl
    have hh' : 2 * h = 2 ^ (l + (m + 1)) := by rw [hh]; congr 1; omega
    have hhe : h = 2 ^ m * 2 ^ l := by
      have : 2 * h = 2 * (2 ^ m * 2 ^ l) := by rw [hh]; ring
      omega
    obtain ⟨o0, h0⟩ := ih net' hl' (m + 1) q (by rw [pow_succ]; omega) hh'
    obtain ⟨o1, h1⟩ := ih net' hl' (m + 1) (2 ^ m + q) (by rw [pow_succ]; omega) hh'
    refine ⟨(fun b => if b then o1 else o0, fun t => op (q * 2 ^ l + numL l t)), fun α _ x v => ?_⟩
    obtain ⟨b, u, rfl⟩ : ∃ (b : Bool) (u : V l), v = Fin.cons b u := ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have e1 : q * 2 ^ (l + 1) + numL (l + 1) (Fin.cons b u) = 2 * (q * 2 ^ l + numL l u) + b.toNat := by
      rw [numL_cons]; ring
    have e2 : h + (q * 2 ^ l + numL l u) = (2 ^ m + q) * 2 ^ l + numL l u := by rw [hhe]; ring
    have e3 : run h (net' ++ [op]) x = step h op (run h net' x) := by simp [run]
    rw [e1, e3, step_side, e2, h0, h1]
    simp only [gbL, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true, numL_cons, Bool.toNat_false, Bool.toNat_true]
    congr 2
    · funext w; congr 1; ring
    · funext w; congr 1; ring

/-- A network of `T * d` steps is `T` passes. -/
lemma net_passes (d : ℕ) (hd : 1 ≤ d) : ∀ (T : ℕ) (net : List (ℕ → Op)), net.length = T * d →
    ∃ l : List (OpsL d), l.length = T ∧ ∀ (α : Type) [LinearOrder α] (x : ℕ → α) (v : V d),
      run (2 ^ d / 2) net x (numL d v) = runL l α (fun u => x (numL d u)) v
  | 0, net, h => by
    have : net = [] := by rw [← List.length_eq_zero_iff]; simpa using h
    subst this
    exact ⟨[], rfl, fun α _ x v => rfl⟩
  | T + 1, net, h => by
    have h1 : (T + 1) * d = T * d + d := by ring
    obtain ⟨l, hl, hr⟩ := net_passes d hd T (net.take (T * d)) (by rw [List.length_take]; omega)
    have h2 : (net.drop (T * d)).length = d := by rw [List.length_drop]; omega
    have h3 : 2 * (2 ^ d / 2) = 2 ^ ((net.drop (T * d)).length + 0) := by
      rw [h2]
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [add_zero, pow_succ]; omega
    obtain ⟨o, ho⟩ := steps_pass (2 ^ d / 2) (net.drop (T * d)) 0 0 (by simp) h3
    revert o
    rw [h2]
    intro o ho
    refine ⟨o :: l, by simp [hl], fun α _ x v => ?_⟩
    have h4 : run (2 ^ d / 2) net x = run (2 ^ d / 2) (net.drop (T * d)) (run (2 ^ d / 2) (net.take (T * d)) x) := by
      conv_lhs => rw [← List.take_append_drop (T * d) net]
      simp only [run, List.foldl_append]
    have h5 := ho α (run (2 ^ d / 2) (net.take (T * d)) x) v
    simp only [zero_mul, zero_add, pow_zero, one_mul] at h5
    rw [h4, h5, runL]
    congr 1
    funext u
    exact hr α x u

/-- **The count**: a sorting network needs many passes. -/
theorem passes_lower {d : ℕ} (hd : 1 ≤ d) {net : List (ℕ → Op)} (hs : Sorts d net) : 2 ^ d ≤ (4 * d ^ 2 + 2) ^ (net.length / d + 1) := by
  classical
  have h0 : net.length < (net.length / d + 1) * d := by
    have := Nat.lt_div_mul_add (a := net.length) (b := d) (by omega); rw [add_mul, one_mul]; exact this
  obtain ⟨T, hT⟩ : ∃ T, T = net.length / d + 1 := ⟨_, rfl⟩
  rw [← hT] at h0 ⊢
  let net' : List (ℕ → Op) := List.replicate (T * d - net.length) (fun _ => Op.keep) ++ net
  have hl : net'.length = T * d := by simp only [net', List.length_append, List.length_replicate]; omega
  have hs' : Sorts d net' := by
    intro α _ x
    have : run (2 ^ d / 2) net' x = run (2 ^ d / 2) net (run (2 ^ d / 2) (List.replicate (T * d - net.length) (fun _ => Op.keep)) x) := by
      simp only [run, net', List.foldl_append]
    rw [this]
    exact hs α _
  obtain ⟨l, hll, hr⟩ := net_passes d hd T net' hl
  obtain ⟨P, _, p, μ, π, hR, hc⟩ := many_passes hd l
  obtain ⟨e, he⟩ := exists_order d
  have h1 := not_sorted (runL_good l) hR e (fun α _ x => by
    let x' : ℕ → α := fun n => if h : n < 2 ^ d then x (e ⟨n, h⟩) else x (fun _ => false)
    have hx' : (fun u => x' (numL d u)) = x := by
      funext u
      have h2 : e ⟨numL d u, numL_lt d u⟩ = u := numL_inj d (he _)
      simp only [x', numL_lt d u, dite_true, h2]
    intro i j hij
    have h3 := hs' α x' (a := i.1) (b := j.1) i.2 j.2 hij
    have h4 : ∀ i : Fin (2 ^ d), run (2 ^ d / 2) net' x' i = runL l α x (e i) := by
      intro i
      have := hr α x' (e i)
      rwa [he, hx'] at this
    rw [h4, h4] at h3
    exact h3)
  rw [hll] at hc
  calc 2 ^ d ≤ (4 * d ^ 2 + 2) ^ T * #{w | p w = μ} := hc
    _ ≤ (4 * d ^ 2 + 2) ^ T * 1 := Nat.mul_le_mul_left _ h1
    _ = _ := mul_one _

/-- **The lower bound of Plaxton and Suel** (1992). -/
theorem steps_lower {d : ℕ} (hd : 2 ≤ d) {net : List (ℕ → Op)} (hs : Sorts d net) : d ^ 2 ≤ 864 * (net.length * Nat.log 2 d) := by
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 d := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = net.length := ⟨_, rfl⟩
  have h1 := passes_lower (by omega) hs
  have hl1 : 1 ≤ l := by rw [hl]; exact Nat.log_pos (by norm_num) hd
  have hd1 : d < 2 ^ (l + 1) := by rw [hl]; exact Nat.lt_pow_succ_log_self (by norm_num) d
  have hd2 : 2 ^ l ≤ d := by rw [hl]; exact Nat.pow_log_le_self 2 (by omega)
  rw [← hl, ← hL]
  rw [← hL] at h1
  have h2 : 4 * d ^ 2 + 2 ≤ 2 ^ (2 * l + 4) := by
    have h3 : 2 * d + 1 ≤ 2 ^ (l + 2) := by rw [pow_succ]; omega
    calc 4 * d ^ 2 + 2 ≤ (2 * d + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ (l + 2)) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have h3 : d ≤ (2 * l + 4) * (L / d + 1) := by
    refine (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 (h1.trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2 _
  have h4 : d ^ 2 ≤ 6 * l * (L + d) := by
    have h5 : d * (L / d) ≤ L := Nat.mul_div_le L d
    calc d ^ 2 = d * d := sq d
      _ ≤ d * ((2 * l + 4) * (L / d + 1)) := Nat.mul_le_mul_left _ h3
      _ = (2 * l + 4) * (d * (L / d) + d) := by ring
      _ ≤ (6 * l) * (L + d) := Nat.mul_le_mul (by omega) (by omega)
  by_cases hb : 12 * l ≤ d
  · have h6 : 12 * l * d ≤ d * d := Nat.mul_le_mul_right d hb
    nlinarith
  · have hb' : d < 12 * l := not_le.1 hb
    have hl6 : l ≤ 6 := by
      by_contra h7
      have h8 : ∀ n, 12 * (n + 7) < 2 ^ (n + 7) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih => rw [show n + 1 + 7 = (n + 7) + 1 by ring, pow_succ]; omega
      have := h8 (l - 7)
      rw [show l - 7 + 7 = l by omega] at this
      omega
    have hL1 : 1 ≤ L := by
      by_contra h7
      have h8 : L = 0 := by omega
      rw [h8, Nat.zero_div, zero_add, pow_one] at h1
      have h9 : net = [] := by rw [← List.length_eq_zero_iff, ← hL, h8]
      subst h9
      have := hs ℕ (fun n => 1 - n) (a := 0) (b := 1) (by simp) (by simp only [Set.mem_Iio]; exact Nat.one_lt_two_pow (by omega)) (by norm_num)
      simp [run] at this
    calc d ^ 2 = d * d := sq d
      _ ≤ (12 * l) * (12 * l) := Nat.mul_le_mul hb'.le hb'.le
      _ = 144 * l * l := by ring
      _ ≤ 144 * l * 6 := Nat.mul_le_mul_left _ hl6
      _ = 864 * (1 * l) := by ring
      _ ≤ 864 * (L * l) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL1)

end ShuffleSort
