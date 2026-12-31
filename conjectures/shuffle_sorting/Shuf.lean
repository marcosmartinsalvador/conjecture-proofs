import conjectures.shuffle_sorting.Recur

/-! A pass is `d` perfect shuffles, and it is enough to sort zeros and ones. -/

namespace ShuffleSort

open Finset ShuffleNet

lemma run_cons {α : Type} [LinearOrder α] (h : ℕ) (op : ℕ → Op) (net : List (ℕ → Op)) (x : ℕ → α) :
    run h (op :: net) x = run h net (step h op x) := rfl

lemma run_append {α : Type} [LinearOrder α] (h : ℕ) (n n' : List (ℕ → Op)) (x : ℕ → α) :
    run h (n ++ n') x = run h n' (run h n x) := List.foldl_append ..

/-- `k` shuffle steps on `2 ^ s` problems at the same time. -/
lemma pass_steps : ∀ (k s : ℕ) (o : ℕ → Ops k), ∃ net : List (ℕ → Op), net.length = k ∧ ∀ (x : ℕ → Bool) (p : ℕ), p < 2 ^ s →
    ∀ v : V k, run (2 ^ (k + s) / 2) net x (p * 2 ^ k + num k v) = gb k (o p) (fun u => x (num k u * 2 ^ s + p)) v
  | 0, s, o => ⟨[], rfl, fun x p _ v => by simp [run, num, gb]⟩
  | k + 1, s, o => by
    obtain ⟨net, hl, hr⟩ := pass_steps k (s + 1) (fun p' => (o (p' / 2)).2 (decide (p' % 2 = 1)))
    let op1 : ℕ → Op := fun j => (o (j % 2 ^ s)).1 ((bin k).symm ⟨j / 2 ^ s % 2 ^ k, Nat.mod_lt _ (by positivity)⟩)
    refine ⟨op1 :: net, by simp [hl], fun x p hp v => ?_⟩
    have hh : 2 ^ (k + 1 + s) / 2 = 2 ^ k * 2 ^ s := by
      rw [show k + 1 + s = (k + s) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num), pow_add]
    have hh' : 2 ^ (k + (s + 1)) / 2 = 2 ^ k * 2 ^ s := by rw [← hh]; congr 2; omega
    rw [hh'] at hr
    rw [run_cons, hh]
    obtain ⟨b, hb⟩ : ∃ b, b = v (Fin.last k) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = if b then 1 else 0 := ⟨_, rfl⟩
    have hc2 : c < 2 := by rw [hc]; split <;> norm_num
    have e1 : p * 2 ^ (k + 1) + num (k + 1) v = (2 * p + c) * 2 ^ k + num k (Fin.init v) := by
      simp only [num, ← hb, hc]; split <;> ring
    have hs2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, mul_comm]
    rw [e1, hr _ _ (by rw [hs2]; omega)]
    have e2 : (2 * p + c) / 2 = p := by omega
    have e3 : decide ((2 * p + c) % 2 = 1) = b := by
      have : (2 * p + c) % 2 = c := by omega
      rw [this, hc]; cases b <;> simp
    rw [e2, e3]
    simp only [gb, ← hb]
    congr 1
    funext u
    have hu := num_lt k u
    have e4 : (num k u * 2 ^ (s + 1) + (2 * p + c)) / 2 = num k u * 2 ^ s + p := by
      rw [hs2, show num k u * (2 * 2 ^ s) + (2 * p + c) = 2 * (num k u * 2 ^ s + p) + c by ring]; omega
    have e5 : (num k u * 2 ^ (s + 1) + (2 * p + c)) % 2 = c := by
      rw [hs2, show num k u * (2 * 2 ^ s) + (2 * p + c) = 2 * (num k u * 2 ^ s + p) + c by ring]; omega
    have e6 : op1 (num k u * 2 ^ s + p) = (o p).1 u := by
      have h1 : (num k u * 2 ^ s + p) % 2 ^ s = p := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
      have h2 : (num k u * 2 ^ s + p) / 2 ^ s % 2 ^ k = num k u := by
        rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hp, add_zero, Nat.mod_eq_of_lt hu]
      simp only [op1, h1, h2]
      have h3 : (bin k).symm ⟨num k u, hu⟩ = u := by
        rw [Equiv.symm_apply_eq]
        ext; rfl
      exact congrArg (o p).1 h3
    simp only [step, e4, e5, e6]
    have e7 : num (k + 1) (Fin.snoc u false) = num k u := by simp [num]
    have e8 : num (k + 1) (Fin.snoc u true) = num k u + 2 ^ k := by simp [num]
    rw [e7, e8, show 2 ^ k * 2 ^ s + (num k u * 2 ^ s + p) = (num k u + 2 ^ k) * 2 ^ s + p by ring]
    rw [hc]
    unfold side
    cases b <;> simp

lemma passes_steps {d : ℕ} (l : List (Ops d)) : ∃ net : List (ℕ → Op), net.length = l.length * d ∧ ∀ (x : ℕ → Bool) (v : V d),
    run (2 ^ d / 2) net x (num d v) = runP l (fun u => x (num d u)) v := by
  induction l with
  | nil => exact ⟨[], by simp, fun x v => rfl⟩
  | cons o l ih =>
    obtain ⟨net, h1, h2⟩ := ih
    obtain ⟨net', h3, h4⟩ := pass_steps d 0 (fun _ => o)
    refine ⟨net' ++ net, by simp [h1, h3]; ring, fun x v => ?_⟩
    rw [run_append, h2, runP_cons]
    congr 1
    funext u
    have := h4 x 0 (by norm_num) u
    simpa using this

lemma out_map {α : Type} [LinearOrder α] (f : α → Bool) (hf : Monotone f) (o : Op) (p : α × α) :
    o.out (f p.1, f p.2) = (f (o.out p).1, f (o.out p).2) := by
  cases o <;> simp [Op.out, hf.map_min, hf.map_max]

lemma run_map {α : Type} [LinearOrder α] (f : α → Bool) (hf : Monotone f) (h : ℕ) (net : List (ℕ → Op)) (x : ℕ → α) :
    run h net (f ∘ x) = f ∘ run h net x := by
  induction net generalizing x with
  | nil => rfl
  | cons op net ih =>
    rw [run_cons, run_cons, ← ih]
    congr 1
    funext r
    simp only [step, Function.comp]
    rw [out_map f hf (op (r / 2)) (x (r / 2), x (h + r / 2))]
    split <;> rfl

/-- The 0-1 principle. -/
lemma sorts_of_bool {d : ℕ} {net : List (ℕ → Op)} (h : ∀ x : ℕ → Bool, MonotoneOn (run (2 ^ d / 2) net x) (Set.Iio (2 ^ d))) : Sorts d net := by
  intro α _ x i hi j hj hij
  by_contra hcon
  rw [not_le] at hcon
  let f : α → Bool := fun a => decide (run (2 ^ d / 2) net x j < a)
  have hf : Monotone f := fun a b hab => by
    simp only [f]
    by_cases h1 : run (2 ^ d / 2) net x j < a
    · simp [h1, h1.trans_le hab]
    · simp [h1]
  have h1 := h (f ∘ x) hi hj hij
  rw [run_map f hf] at h1
  simp only [f, Function.comp, hcon, decide_true, lt_irrefl, decide_false] at h1
  exact absurd h1 (by decide)

theorem sorts_of_srt {d T : ℕ} (h : Srt d T) : ∃ net : List (ℕ → Op), net.length = T * d ∧ Sorts d net := by
  obtain ⟨L, ⟨l, hl, hr⟩, hm⟩ := h
  obtain ⟨net, h1, h2⟩ := passes_steps l
  refine ⟨net, by rw [h1, hl], sorts_of_bool fun x i hi j hj hij => ?_⟩
  have key : ∀ i (hi : i < 2 ^ d), run (2 ^ d / 2) net x i = L (fun i => x i) ⟨i, hi⟩ := by
    intro i hi
    have e1 : num d ((bin d).symm ⟨i, hi⟩) = i := by rw [← bin_val]; simp
    have e2 := h2 x ((bin d).symm ⟨i, hi⟩)
    have e3 := congrFun (hr (fun i => x i)) ((bin d).symm ⟨i, hi⟩)
    rw [e1] at e2
    simp only [Function.comp, Equiv.apply_symm_apply] at e3
    rw [e2, ← e3]; rfl
  rw [key i hi, key j hj]
  exact hm _ hij

end ShuffleSort
