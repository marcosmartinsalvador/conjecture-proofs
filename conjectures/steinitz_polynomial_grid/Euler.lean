import conjectures.steinitz_polynomial_grid.Convex

/-! The number of facets of a convex polyhedron with triangular faces, by sweeping a plane over it: every corner except
the first and the last is the middle corner of exactly two facets. -/

namespace PolyhedraGrid

open Finset Classical Sphere

def dt (u r : Fin 3 → ℝ) : ℝ := u 0 * r 0 + u 1 * r 1 + u 2 * r 2

/-- three rays in a plane cannot all be edges of one angle -/
theorem planar {u : Fin 3 → ℝ} {k : Fin 3} (hu : u k ≠ 0) {N1 N2 N3 r1 r2 r3 : Fin 3 → ℝ} (u1 : dt u r1 = 0) (u2 : dt u r2 = 0)
    (u3 : dt u r3 = 0) (h11 : dt N1 r1 = 0) (h22 : dt N2 r2 = 0) (h33 : dt N3 r3 = 0) (h12 : 0 < dt N1 r2) (h13 : 0 < dt N1 r3)
    (h21 : 0 < dt N2 r1) (h23 : 0 < dt N2 r3) (h31 : 0 < dt N3 r1) (h32 : 0 < dt N3 r2) : False := by
  obtain ⟨D, hD⟩ : ∃ D, D = r1 0 * (r2 1 * r3 2 - r2 2 * r3 1) - r1 1 * (r2 0 * r3 2 - r2 2 * r3 0) +
    r1 2 * (r2 0 * r3 1 - r2 1 * r3 0) := ⟨_, rfl⟩
  have hD0 : D = 0 := by
    refine (mul_eq_zero.1 (?_ : u k * D = 0)).resolve_left hu
    rw [hD]; unfold dt at u1 u2 u3
    fin_cases k
    · show u 0 * _ = 0
      linear_combination (r2 1 * r3 2 - r2 2 * r3 1) * u1 - (r1 1 * r3 2 - r1 2 * r3 1) * u2 + (r1 1 * r2 2 - r1 2 * r2 1) * u3
    · show u 1 * _ = 0
      linear_combination -(r2 0 * r3 2 - r2 2 * r3 0) * u1 + (r1 0 * r3 2 - r1 2 * r3 0) * u2 - (r1 0 * r2 2 - r1 2 * r2 0) * u3
    · show u 2 * _ = 0
      linear_combination (r2 0 * r3 1 - r2 1 * r3 0) * u1 - (r1 0 * r3 1 - r1 1 * r3 0) * u2 + (r1 0 * r2 1 - r1 1 * r2 0) * u3
  have key : dt N1 r1 * (dt N2 r2 * dt N3 r3 - dt N2 r3 * dt N3 r2) - dt N1 r2 * (dt N2 r1 * dt N3 r3 - dt N2 r3 * dt N3 r1) +
      dt N1 r3 * (dt N2 r1 * dt N3 r2 - dt N2 r2 * dt N3 r1) =
      (N1 0 * (N2 1 * N3 2 - N2 2 * N3 1) - N1 1 * (N2 0 * N3 2 - N2 2 * N3 0) + N1 2 * (N2 0 * N3 1 - N2 1 * N3 0)) * D := by
    rw [hD]; unfold dt; ring
  rw [hD0, h11, h22, h33] at key
  have e1 := mul_pos h12 (mul_pos h23 h31); have e2 := mul_pos h13 (mul_pos h21 h32)
  linarith

variable {n : ℕ} {p : Fin n → Fin 3 → ℝ}

/-- a direction in which all corners have different heights -/
theorem exists_generic (H : IsTriangulatedPolyhedron p) : ∃ u : Fin 3 → ℝ, ∀ i j, i ≠ j → af u p i j ≠ 0 := by
  let f : {q : Fin n × Fin n // q.1 ≠ q.2} → Module.Dual ℝ (Fin 3 → ℝ) := fun q =>
    (p q.1.2 0 - p q.1.1 0) • LinearMap.proj 0 + (p q.1.2 1 - p q.1.1 1) • LinearMap.proj 1 + (p q.1.2 2 - p q.1.1 2) • LinearMap.proj 2
  have hf : ∀ q u, f q u = af u p q.1.1 q.1.2 := fun q u => by simp [f, af]; ring
  obtain ⟨u, hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (fun q => by
    obtain ⟨g, hg⟩ := corner_af H q.1.1
    exact ⟨g, by rw [hf]; exact (hg _ q.2.symm).ne'⟩)
  exact ⟨u, fun i j h => by rw [← hf ⟨(i, j), h⟩]; exact hu _⟩

/-- the point where the plane through `v` meets the edge `y z` -/
def ray (p : Fin n → Fin 3 → ℝ) (u : Fin 3 → ℝ) (v y z : Fin n) : Fin 3 → ℝ := fun k =>
  af u p v z * (p y k - p v k) + (-af u p v y) * (p z k - p v k)

theorem dt_ray (N u : Fin 3 → ℝ) (v y z : Fin n) : dt N (ray p u v y z) = af u p v z * af N p v y + (-af u p v y) * af N p v z := by
  unfold dt ray; simp only [af]; ring

theorem ray_pos {u : Fin 3 → ℝ} {v a b y z : Fin n} (h : Fac p v a b) (hy : af u p v y < 0) (hz : 0 < af u p v z)
    (hne : ¬(y = a ∨ y = b) ∨ ¬(z = a ∨ z = b)) : 0 < dt (nrm p v a b) (ray p u v y z) := by
  rw [dt_ray, af_nrm, af_nrm]
  have yv : y ≠ v := by rintro rfl; rw [af_self] at hy; exact lt_irrefl _ hy
  have zv : z ≠ v := by rintro rfl; rw [af_self] at hz; exact lt_irrefl _ hz
  have e1 := h.nonneg y; have e2 := h.nonneg z
  rcases hne with h' | h' <;> push Not at h'
  · have := mul_pos hz (h.2.2.2 y yv h'.1 h'.2); have := mul_nonneg (neg_nonneg.2 hy.le) e2; linarith
  · have := mul_pos (neg_pos.2 hy) (h.2.2.2 z zv h'.1 h'.2); have := mul_nonneg hz.le e1; linarith

/-- the plane through a corner goes up through its link only once -/
theorem up_uniq (H : IsTriangulatedPolyhedron p) {u : Fin 3 → ℝ} {v y1 z1 y2 z2 y3 z3 : Fin n}
    (h1 : Fac p v y1 z1) (a1 : af u p v y1 < 0) (b1 : 0 < af u p v z1)
    (h2 : Fac p v y2 z2) (a2 : af u p v y2 < 0) (b2 : 0 < af u p v z2)
    (h3 : Fac p v z3 y3) (a3 : af u p v y3 < 0) (b3 : 0 < af u p v z3) : y1 = y2 := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    unfold af at a1; rw [hcon, hcon, hcon] at a1; linarith
  have hd : ∀ {y z : Fin n}, af u p v y < 0 → 0 < af u p v z → y ≠ z := by rintro y z hy hz rfl; linarith
  have hu : ∀ y z, dt u (ray p u v y z) = 0 := fun y z => by rw [dt_ray]; ring
  have h3ne : ∀ y z, Fac p v y z → af u p v y < 0 → 0 < af u p v z → ¬(y3 = y ∧ z3 = z) := by
    rintro y z h - - ⟨rfl, rfl⟩
    exact Pre.ne (P := facPre H) h h3 rfl
  refine planar hk (hu y1 z1) (hu y2 z2) (hu y3 z3) (N1 := nrm p v y1 z1) (N2 := nrm p v y2 z2) (N3 := nrm p v z3 y3)
    (by rw [dt_ray, af_nrm, af_nrm, vol_2, vol_3]; ring) (by rw [dt_ray, af_nrm, af_nrm, vol_2, vol_3]; ring)
    (by rw [dt_ray, af_nrm, af_nrm, vol_2, vol_3]; ring)
    (ray_pos h1 a2 b2 (Or.inl ?_)) (ray_pos h1 a3 b3 ?_) (ray_pos h2 a1 b1 (Or.inl ?_)) (ray_pos h2 a3 b3 ?_)
    (ray_pos h3 a1 b1 ?_) (ray_pos h3 a2 b2 ?_)
  · rintro (h | h)
    exacts [hne h.symm, hd a2 b1 h]
  · have := h3ne y1 z1 h1 a1 b1; have := hd a3 b1; have := hd a1 b3; have := Ne.symm this; tauto
  · rintro (h | h)
    exacts [hne h, hd a1 b2 h]
  · have := h3ne y2 z2 h2 a2 b2; have := hd a3 b2; have := hd a2 b3; have := Ne.symm this; tauto
  · have := h3ne y1 z1 h1 a1 b1; have k1 := hd a1 b3; have k2 := (hd a3 b1).symm
    by_cases e : y3 = y1
    · right; rintro (h | h); exacts [this ⟨e, h.symm⟩, k2 h]
    · left; rintro (h | h); exacts [k1 h, e h.symm]
  · have := h3ne y2 z2 h2 a2 b2; have k1 := hd a2 b3; have k2 := (hd a3 b2).symm
    by_cases e : y3 = y2
    · right; rintro (h | h); exacts [this ⟨e, h.symm⟩, k2 h]
    · left; rintro (h | h); exacts [k1 h, e h.symm]

/-- `2 n - 4` facets -/
theorem fac_count (H : IsTriangulatedPolyhedron p) (x0 : Fin n) :
    #{t : Fin n × Fin n × Fin n | Fac p t.1 t.2.1 t.2.2} + 12 = 6 * n := by
  obtain ⟨u, hu⟩ := exists_generic H
  let r : Fin n → ℝ := fun i => af u p x0 i
  have hr' : ∀ v y, af u p v y = r y - r v := fun v y => by simp only [r]; unfold af; ring
  have hr : Function.Injective r := fun i j h => by
    by_contra hne; exact hu i j hne (by rw [hr', h, sub_self])
  obtain ⟨a, -, ha⟩ := exists_min_image univ r ⟨x0, mem_univ _⟩
  obtain ⟨b, -, hb⟩ := exists_max_image univ r ⟨x0, mem_univ _⟩
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨y, z, h⟩ := exists_fac H a
    exact h.1 (hr (le_antisymm (ha y (mem_univ _)) (hb y (mem_univ _))))
  have hlow : ∀ v, v ≠ a → ∃ y z, Fac p v y z ∧ r y < r v := by
    intro v hv
    by_contra hcon
    push Not at hcon
    obtain ⟨y0, z0, h0⟩ := exists_fac H v
    have := cone (P := facPre H) (p := p) (fun h => h) h0 (u := u) (fun y z h => by
      rw [hr']; have := lt_of_le_of_ne (hcon y z h) (hr.ne h.1); linarith) a hv.symm
    rw [hr'] at this; linarith [ha v (mem_univ _)]
  have hhigh : ∀ v, v ≠ b → ∃ y z, Fac p v y z ∧ r v < r y := by
    intro v hv
    by_contra hcon
    push Not at hcon
    obtain ⟨y0, z0, h0⟩ := exists_fac H v
    have e : ∀ w, af (fun k => (-1) * u k + 0 * u k) p v w = r v - r w := fun w => by rw [af_lin, hr']; ring
    have := cone (P := facPre H) (p := p) (fun h => h) h0 (u := fun k => (-1) * u k + 0 * u k) (fun y z h => by
      rw [e]; have := lt_of_le_of_ne (hcon y z h) (hr.ne h.1).symm; linarith) b hv.symm
    rw [e] at this; linarith [hb v (mem_univ _)]
  have hs : ∀ v, (facPre H).s r v + (if v = a then 1 else 0) + (if v = b then 1 else 0) = 1 := by
    intro v
    by_cases hva : v = a
    · subst hva
      rw [if_pos rfl, if_neg hab]
      have : (facPre H).s r v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => by linarith [ha q.1 (mem_univ _), h.2.1])
      rw [this]
    by_cases hvb : v = b
    · subst hvb
      rw [if_pos rfl, if_neg hva]
      have : (facPre H).s r v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => by linarith [hb q.2 (mem_univ _), h.2.2])
      rw [this]
    rw [if_neg hva, if_neg hvb, add_zero, add_zero]
    have h1 : 1 ≤ (facPre H).s r v := by
      by_contra hcon
      have h0 : (facPre H).s r v = 0 := by omega
      have h0' := filter_eq_empty_iff.1 (card_eq_zero.1 h0)
      obtain ⟨y, z, hy, hyv⟩ := hlow v hva
      obtain ⟨y', z', hy', hyv'⟩ := hhigh v hvb
      have := fac_link H v {y | r y < r v} ⟨y, z, hyv, hy⟩ (fun a b h ha => by
        by_contra hb'
        have hb' : ¬r b < r v := hb'
        exact h0' (mem_univ (a, b)) ⟨h, ha, lt_of_le_of_ne (not_lt.1 hb') (hr.ne h.2.2.1).symm⟩) y' z' hy'
      exact lt_asymm hyv' this
    refine le_antisymm ?_ h1
    have h2 := h1
    rw [Pre.s_eq_s' hr] at h2
    obtain ⟨⟨z3, y3⟩, h3⟩ := card_pos.1 h2
    simp only [mem_filter, mem_univ, true_and] at h3
    refine card_le_one.2 ?_
    rintro ⟨y1, z1⟩ hq1 ⟨y2, z2⟩ hq2
    simp only [mem_filter, mem_univ, true_and] at hq1 hq2
    have e := up_uniq H (u := u) hq1.1 (by rw [hr']; linarith [hq1.2.1]) (by rw [hr']; linarith [hq1.2.2])
      hq2.1 (by rw [hr']; linarith [hq2.2.1]) (by rw [hr']; linarith [hq2.2.2])
      h3.1 (by rw [hr']; linarith [h3.2.1]) (by rw [hr']; linarith [h3.2.2])
    subst e
    rw [(facPre H).uniq hq1.1 hq2.1]
  have hsum := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun v _ => hs v)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have := Pre.card_T (S := facPre H) hr
  have e : #{t : Fin n × Fin n × Fin n | Fac p t.1 t.2.1 t.2.2} = 6 * ∑ v, (facPre H).s r v := this
  omega

/-- a convex polyhedron with triangular faces is a triangulated sphere -/
theorem exists_sphere (H : IsTriangulatedPolyhedron p) (x0 : Fin n) : ∃ S : Sphere (Fin n), ∀ x y z, S.T x y z ↔ Fac p x y z :=
  ⟨{ T := Fac p
     cyc := (facPre H).cyc
     uniq := (facPre H).uniq
     irr := (facPre H).irr
     back := (facPre H).back
     link := fun x A hA hcl y z h => fac_link H x A hA hcl y z h
     conn := fun A hA hcl x => fac_conn H A hA hcl x
     count := by
       have := fac_count H x0
       rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin]; exact this },
    fun _ _ _ => Iff.rfl⟩

end PolyhedraGrid
