import conjectures.white_genus.Orbits

/-!
# The lower bound (PROOF.md, section 1: "the lower bound is classical")

No edge is deleted here. Give the dart from `u` to `v` the weight
`[u in part 0] + [u and v both outside part 0]`. The total weight is `l (m + n) + 2 m n`, and
every face has weight at least 2, so `2 F ≤ l (m + n) + 2 m n`. The number `V + E + F` is
even (signs of permutations). Together they give the bound with the ceiling.
-/

open Finset

namespace WhiteGenus

variable {l m n : ℕ}

/-- The weight of a dart. -/
def wt (d : Dart l m n) : ℕ :=
  (if part d.1.1 = 0 then 1 else 0) + (if part d.1.1 ≠ 0 ∧ part d.1.2 ≠ 0 then 1 else 0)

private lemma low_iter_nbr (R : Rot l m n) (v : V l m n) {u : V l m n} (hu : part u ≠ part v) :
    ∀ i : ℕ, part ((R.rot v)^[i] u) ≠ part v := by
  intro i
  induction i with
  | zero => simpa using hu
  | succ i ih => rw [Function.iterate_succ_apply']; exact R.nbr v _ ih

/-- Around a vertex, different neighbours have different successors. -/
theorem rot_inj (R : Rot l m n) (v : V l m n) {u u' : V l m n} (hu : part u ≠ part v)
    (hu' : part u' ≠ part v) (h : R.rot v u = R.rot v u') : u = u' := by
  let f : {x : V l m n // part x ≠ part v} → {x : V l m n // part x ≠ part v} :=
    fun x => ⟨R.rot v x.1, R.nbr v x.1 x.2⟩
  have hs : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := R.cyc v (R.rot v w) w (R.nbr v w hw) hw
    refine ⟨⟨(R.rot v)^[i] w, low_iter_nbr R v hw i⟩, ?_⟩
    apply Subtype.ext
    show R.rot v ((R.rot v)^[i] w) = w
    rw [← Function.iterate_succ_apply' (R.rot v) i w, Function.iterate_succ_apply, hi]
  have hi : Function.Injective f := Finite.injective_iff_surjective.mpr hs
  have := @hi ⟨u, hu⟩ ⟨u', hu'⟩ (Subtype.ext h)
  exact congrArg Subtype.val this

/-- A vertex with two different neighbours: no neighbour is its own successor. -/
theorem rot_ne (R : Rot l m n) (v : V l m n) {u w : V l m n} (hu : part u ≠ part v)
    (hw : part w ≠ part v) (huw : u ≠ w) : R.rot v u ≠ u := by
  intro h
  obtain ⟨i, hi⟩ := R.cyc v u w hu hw
  rw [Function.iterate_fixed h] at hi
  exact huw hi

theorem next_inj (R : Rot l m n) : Function.Injective R.next := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
  simp only [Rot.next, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := rot_inj R b hab hab' h2
  subst this
  rfl

/-- No face has length 1 or 2. -/
theorem next_ne (R : Rot l m n) (d : Dart l m n) : R.next d ≠ d := by
  obtain ⟨⟨a, b⟩, hab⟩ := d
  intro h
  simp only [Rot.next, Subtype.mk.injEq, Prod.mk.injEq] at h
  exact hab (by rw [h.1])

private lemma low_exists_part (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (p : Fin 3) :
    ∃ w : V l m n, part w = p := by
  fin_cases p
  · exact ⟨Sum.inl ⟨0, hl⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, hm⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, hn⟩), rfl⟩

theorem next2_ne (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) (d : Dart l m n) :
    R.next (R.next d) ≠ d := by
  obtain ⟨⟨a, b⟩, hab⟩ := d
  intro h
  simp only [Rot.next, Subtype.mk.injEq, Prod.mk.injEq] at h
  have h3 : ∀ x y : Fin 3, x ≠ y → ∃ p : Fin 3, p ≠ x ∧ p ≠ y := by decide
  obtain ⟨p, hpa, hpb⟩ := h3 _ _ hab
  obtain ⟨w, hw⟩ := low_exists_part hn hm hl p
  have hwa : a ≠ w := by rintro rfl; exact hpa hw.symm
  exact rot_ne R b hab (hw ▸ hpb) hwa h.1

theorem sum_wt : ∑ d : Dart l m n, wt d = l * (m + n) + 2 * (m * n) := by
  let g : V l m n × V l m n → ℕ := fun x =>
    (if part x.1 = 0 then 1 else 0) + (if part x.1 ≠ 0 ∧ part x.2 ≠ 0 then 1 else 0)
  show ∑ d : Dart l m n, g d.1 = _
  rw [← Finset.sum_subtype (univ.filter (fun x : V l m n × V l m n => part x.1 ≠ part x.2))
    (by simp) g, Finset.sum_filter, Fintype.sum_prod_type]
  simp [g, Fintype.sum_sum_type, part]
  ring

theorem card_dart : Fintype.card (Dart l m n) = 2 * (l * m + l * n + m * n) := by
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fintype.sum_sum_type, part]
  ring

/-- A dart of weight 0 is followed by a dart of weight 1. -/
theorem wt_next (R : Rot l m n) (d : Dart l m n) : 1 ≤ wt d + wt (R.next d) := by
  obtain ⟨⟨a, b⟩, hab⟩ := d
  simp only [wt, Rot.next]
  split_ifs <;> simp_all

/-- Every face has weight at least 2. -/
theorem orb_wt_ge (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) (d : Dart l m n) :
    2 ≤ ∑ e ∈ orb R.next d, wt e := by
  classical
  have hex := exists_period (next_inj R) d
  let k := Nat.find hex
  have hk : 0 < k ∧ R.next^[k] d = d := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < k → R.next^[j] d ≠ d := fun j hj hjk h =>
    Nat.find_min hex hjk ⟨hj, h⟩
  rw [sum_orb_eq hk.1 hk.2 hmin]
  have hk1 : k ≠ 1 := by
    intro h1; have := hk.2; rw [h1] at this; exact next_ne R d this
  have hk2 : k ≠ 2 := by
    intro h2; have := hk.2; rw [h2] at this; exact next2_ne hn hm hl R d this
  set g : ℕ → ℕ := fun i => wt (R.next^[i] d) with hg
  have hshift : ∑ i ∈ range k, g (i + 1) = ∑ i ∈ range k, g i := by
    have h1 := Finset.sum_range_succ' g k
    have h2 := Finset.sum_range_succ g k
    have hgk : g k = g 0 := by simp only [hg, hk.2, Function.iterate_zero, id]
    omega
  have hge : k ≤ ∑ i ∈ range k, (g i + g (i + 1)) := by
    have : ∑ i ∈ range k, (1 : ℕ) ≤ ∑ i ∈ range k, (g i + g (i + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      have := wt_next R (R.next^[i] d)
      simp only [hg]
      rw [Function.iterate_succ_apply']
      exact this
    simpa using this
  rw [Finset.sum_add_distrib, hshift] at hge
  show 2 ≤ ∑ i ∈ range k, g i
  omega

theorem faces_le (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) :
    2 * R.faces ≤ l * (m + n) + 2 * (m * n) := by
  rw [faces_eq, ← sum_wt]
  exact norb_weight_le (next_inj R) wt 2 (orb_wt_ge hn hm hl R)
section low_sign
variable {D : Type} [Fintype D] [DecidableEq D]

private lemma low_orb_fixed (π : Equiv.Perm D) {x : D} (hx : π x = x) : orb π x = {x} := by
  ext y
  rw [mem_orb, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; exact Function.iterate_fixed hx i
  · rintro rfl; exact ⟨0, rfl⟩

private lemma low_orb_supp (π : Equiv.Perm D) {x : D} (hx : x ∈ π.support) :
    orb π x = (π.cycleOf x).support := by
  ext y
  rw [mem_orb, Equiv.Perm.mem_support_cycleOf_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(i : ℤ), ?_⟩, hx⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  · rintro ⟨h, _⟩
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    exact ⟨i, by rw [← Equiv.Perm.coe_pow]; exact hi⟩

private lemma low_norb_perm (π : Equiv.Perm D) :
    norb π + π.support.card = Fintype.card D + Multiset.card π.cycleType := by
  set S := π.support
  set T := univ.filter (fun x => x ∉ S)
  have hu : (univ : Finset D) = S ∪ T := by
    ext x; by_cases h : x ∈ S <;> simp [h, T]
  have hdST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro x hx hxT; simp [T] at hxT; exact hxT hx
  have hST : S.card + T.card = Fintype.card D := by
    rw [← Finset.card_univ, hu, Finset.card_union_of_disjoint hdST]
  have hT : (T.image (orb π)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : π x = x := by simpa [T, S] using hx
    have hy' : π y = y := by simpa [T, S] using hy
    have h2 : orb π x = orb π y := hxy
    rw [low_orb_fixed π hx', low_orb_fixed π hy'] at h2
    exact Finset.singleton_injective h2
  have hS : S.image (orb π) = π.cycleFactorsFinset.image Equiv.Perm.support := by
    ext O
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨π.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx,
        (low_orb_supp π hx).symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hxS : x ∈ S := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx
      refine ⟨x, hxS, ?_⟩
      rw [low_orb_supp π hxS, ← Equiv.Perm.cycle_is_cycleOf hx hc]
  have hS2 : (π.cycleFactorsFinset.image Equiv.Perm.support).card =
      π.cycleFactorsFinset.card := by
    apply Finset.card_image_of_injOn
    intro c hc c' hc' h
    have hc0 : c ∈ π.cycleFactorsFinset := hc
    have hc0' : c' ∈ π.cycleFactorsFinset := hc'
    obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc0).1.nonempty_support
    have hx' : x ∈ c'.support := by
      have : c.support = c'.support := h
      rw [← this]; exact hx
    rw [Equiv.Perm.cycle_is_cycleOf hx hc0, Equiv.Perm.cycle_is_cycleOf hx' hc0']
  have hdisj : Disjoint (S.image (orb π)) (T.image (orb π)) := by
    rw [Finset.disjoint_left]
    intro O hO hO'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hO'
    have hy' : π y = y := by
      simpa [T, S] using hy
    rw [low_orb_fixed π hy'] at hxy
    have : x ∈ orb π x := mem_orb_self _ _
    rw [← hxy, Finset.mem_singleton] at this
    subst this
    simp [T] at hy
    exact hy hx
  have hct : Multiset.card π.cycleType = π.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]; rfl
  unfold norb
  rw [hu, Finset.image_union, Finset.card_union_of_disjoint hdisj, hT, hS, hS2, hct]
  omega

private lemma low_neg_one_pow (a : ℕ) : ((-1 : ℤˣ) ^ a) = (-1) ^ (a % 2) := by
  conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
  simp

private lemma low_sign_eq (π : Equiv.Perm D) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ (Fintype.card D + norb π) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, low_neg_one_pow,
    low_neg_one_pow (Fintype.card D + norb π)]
  have := low_norb_perm π
  have hle : π.support.card ≤ Fintype.card D := Finset.card_le_univ _
  congr 1
  omega

end low_sign

private def low_alpha (d : Dart l m n) : Dart l m n := ⟨(d.1.2, d.1.1), fun h => d.2 h.symm⟩

private lemma low_alpha_invol : Function.Involutive (low_alpha (l := l) (m := m) (n := n)) := by
  intro d; rfl

private def low_sig (R : Rot l m n) (d : Dart l m n) : Dart l m n :=
  ⟨(d.1.1, R.rot d.1.1 d.1.2), fun h => R.nbr d.1.1 d.1.2 (fun h' => d.2 h'.symm) h.symm⟩

private lemma low_sig_inj (R : Rot l m n) : Function.Injective (low_sig R) := by
  rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
  simp only [low_sig, Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have := rot_inj R a (fun h => hab h.symm) (fun h => hab' h.symm) h2
  subst this
  rfl

private lemma low_sig_iter (R : Rot l m n) (d : Dart l m n) (i : ℕ) :
    ((low_sig R)^[i] d).1 = (d.1.1, (R.rot d.1.1)^[i] d.1.2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [low_sig, ih]

private lemma low_norb_alpha :
    norb (low_alpha (l := l) (m := m) (n := n)) = l * m + l * n + m * n := by
  have hw : ∀ x : Dart l m n, ∑ y ∈ orb low_alpha x, (fun _ => (1 : ℕ)) y = 2 := by
    intro x
    have hne : x ≠ low_alpha x := by
      intro h
      have := congrArg (fun d : Dart l m n => d.1.1) h
      exact x.2 (congrArg part this)
    have ho : orb low_alpha x = {x, low_alpha x} := by
      ext y
      rw [mem_orb, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        induction i with
        | zero => left; rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h
          · right; rw [h]
          · left; rw [h]; rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [ho, Finset.sum_const, Finset.card_pair hne]
    rfl
  have := norb_weight low_alpha_invol.injective (fun _ => 1) 2 hw
  simp only [Finset.sum_const, Finset.card_univ, card_dart, smul_eq_mul, mul_one] at this
  omega

private lemma low_norb_sig (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) :
    norb (low_sig R) = l + m + n := by
  classical
  have hex : ∀ v : V l m n, ∃ u : V l m n, part v ≠ part u := by
    intro v
    have h3 : ∀ x : Fin 3, ∃ p : Fin 3, x ≠ p := by decide
    obtain ⟨p, hp⟩ := h3 (part v)
    obtain ⟨u, hu⟩ := low_exists_part hn hm hl p
    exact ⟨u, hu ▸ hp⟩
  choose c hc using hex
  let w : Dart l m n → ℕ := fun d => if d.1.2 = c d.1.1 then 1 else 0
  have hw : ∀ x : Dart l m n, ∑ y ∈ orb (low_sig R) x, w y = 1 := by
    intro x
    simp only [w]
    rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
    refine ⟨⟨(x.1.1, c x.1.1), hc x.1.1⟩, ?_⟩
    ext y
    rw [Finset.mem_filter, mem_orb, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      apply Subtype.ext
      have := low_sig_iter R x i
      rw [this] at h ⊢
      simp only at h
      rw [h]
    · rintro rfl
      obtain ⟨i, hi⟩ := R.cyc x.1.1 x.1.2 (c x.1.1) (fun h => x.2 h.symm)
        (fun h => hc x.1.1 h.symm)
      refine ⟨⟨i, Subtype.ext ?_⟩, rfl⟩
      rw [low_sig_iter, hi]
  have := norb_weight (low_sig_inj R) w 1 hw
  rw [one_mul] at this
  rw [this]
  let g : V l m n × V l m n → ℕ := fun x => if x.2 = c x.1 then 1 else 0
  show ∑ d : Dart l m n, g d.1 = _
  rw [← Finset.sum_subtype (univ.filter (fun x : V l m n × V l m n => part x.1 ≠ part x.2))
    (by simp) g, Finset.sum_filter, Fintype.sum_prod_type]
  have : ∀ v : V l m n, ∑ u : V l m n, (if part v ≠ part u then g (v, u) else 0) = 1 := by
    intro v
    simp only [g]
    rw [Finset.sum_eq_single (c v)]
    · simp [hc v]
    · intro u _ hu; simp [hu]
    · simp
  rw [Finset.sum_congr rfl (fun v _ => this v)]
  simp [add_assoc]

/-- `V + E + F` is even. -/
theorem faces_parity (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (R : Rot l m n) :
    (l + m + n + (l * m + l * n + m * n) + R.faces) % 2 = 0 := by
  let α : Equiv.Perm (Dart l m n) := low_alpha_invol.toPerm _
  let σ : Equiv.Perm (Dart l m n) :=
    Equiv.ofBijective (low_sig R) (Finite.injective_iff_bijective.mp (low_sig_inj R))
  have hnext : ⇑(σ * α) = R.next := by
    funext d; rfl
  have hF : norb ⇑(σ * α) = R.faces := by rw [hnext, faces_eq]
  have hs := Equiv.Perm.sign_mul σ α
  rw [low_sign_eq, low_sign_eq, low_sign_eq, hF] at hs
  have hα : norb ⇑α = l * m + l * n + m * n := low_norb_alpha
  have hσ : norb ⇑σ = l + m + n := low_norb_sig hn hm hl R
  rw [hα, hσ, card_dart, ← pow_add, low_neg_one_pow,
    low_neg_one_pow (_ + _ + (_ + _))] at hs
  have key : ∀ a b : ℕ, a < 2 → b < 2 → (-1 : ℤˣ) ^ a = (-1) ^ b → a = b := by
    intro a b ha hb h
    interval_cases a <;> interval_cases b <;> first | rfl | (exfalso; revert h; decide)
  have := key _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hs
  omega

/-- The lower bound: every rotation system has genus at least White's value. -/
theorem lower_bound (hn : 1 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (R : Rot l m n) :
    (l + m + n) + R.faces + 2 * W l m n ≤ (l * m + l * n + m * n) + 2 := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hl : 1 ≤ l := le_trans hm hml
  have h1 := faces_le hn hm hl R
  have h2 := faces_parity hn hm hl R
  have key : (l - 2) * (m + n - 2) + 2 * l + 2 * (m + n) = l * (m + n) + 4 := by
    rcases Nat.lt_or_ge l 2 with h | h
    · have hl1 : l = 1 := by omega
      subst hl1
      have : m = 1 := by omega
      subst this
      have : n = 1 := by omega
      subst this
      rfl
    · obtain ⟨a, rfl⟩ : ∃ a, l = a + 2 := ⟨l - 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m + n = b + 2 := ⟨m + n - 2, by omega⟩
      rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
  have hmul : l * (m + n) = l * m + l * n := mul_add _ _ _
  unfold W
  generalize (l - 2) * (m + n - 2) = p at *
  generalize l * (m + n) = A at *
  generalize l * m = B at *
  generalize l * n = C at *
  generalize m * n = E at *
  omega

end WhiteGenus
