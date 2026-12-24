import conjectures.polyhedra_simple_grid.Vec

/-! Section 6 of `PROOF.md`: a right-hand side that meets all congruences at the new face. -/

namespace PolyhedraGrid

open Finset

section vec

variable {R : Type*} [CommRing R]

/-- the numerator of the point on three planes `n . v = d` -/
def nu (x y z : Fin 3 → R) (a b c : R) : Fin 3 → R := fun k => a * cr y z k + b * cr z x k + c * cr x y k

theorem nu_cyc (x y z : Fin 3 → R) (a b c : R) : nu y z x b c a = nu x y z a b c := by
  funext k; unfold nu; ring

theorem d3_cyc (x y z : Fin 3 → R) : d3 y z x = d3 x y z := by unfold d3 ip; simp; ring

theorem d3_swap (x y z : Fin 3 → R) : d3 y x z = -d3 x y z := by unfold d3 ip; simp; ring

theorem ip_nu_1 (x y z : Fin 3 → R) (a b c : R) : ip x (nu x y z a b c) = a * d3 x y z := by
  unfold nu d3 ip; simp; ring

theorem ip_nu_2 (x y z : Fin 3 → R) (a b c : R) : ip y (nu x y z a b c) = b * d3 x y z := by
  unfold nu d3 ip; simp; ring

theorem ip_nu_3 (x y z : Fin 3 → R) (a b c : R) : ip z (nu x y z a b c) = c * d3 x y z := by
  unfold nu d3 ip; simp; ring

/-- the core of section 6 -/
theorem nu_zero {f g h v : Fin 3 → R} {a b c : R} (hD : d3 f g h = 0) (hv : ip v (cr g h) = 1)
    (ha : a = -ip v (fun k => b * cr h f k + c * cr f g k)) (k : Fin 3) : nu f g h a b c k = 0 := by
  have h1 : ip v (nu f g h a b c) = 0 := by
    have : ip v (nu f g h a b c) = a * ip v (cr g h) + ip v (fun k => b * cr h f k + c * cr f g k) := by unfold nu ip; ring
    rw [this, hv, ha]; ring
  have h2 := ip_nu_2 f g h a b c; have h3 := ip_nu_3 f g h a b c
  rw [hD, mul_zero] at h2 h3
  generalize nu f g h a b c = X at *
  have e : ∀ k, X k * ip v (cr g h) = cr g h k * ip v X -
      cr v (fun l => h l * ip g X - g l * ip h X) k := by
    rw [forall3]; unfold ip; simp only [cr_0, cr_1, cr_2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have := e k
  rw [hv, h1, h2, h3] at this
  rw [mul_one] at this; rw [this]
  revert k; rw [forall3]; simp

theorem map_ip {S : Type*} [CommRing S] (φ : R →+* S) (u v : Fin 3 → R) : φ (ip u v) = ip (fun i => φ (u i)) (fun i => φ (v i)) := by
  unfold ip; simp

theorem map_cr {S : Type*} [CommRing S] (φ : R →+* S) (u v : Fin 3 → R) (k : Fin 3) :
    φ (cr u v k) = cr (fun i => φ (u i)) (fun i => φ (v i)) k := by
  revert k; rw [forall3]; simp

theorem map_d3 {S : Type*} [CommRing S] (φ : R →+* S) (x y z : Fin 3 → R) :
    φ (d3 x y z) = d3 (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i)) := by
  unfold d3; rw [map_ip]; congr 1; funext k; exact map_cr φ x y k

theorem map_nu {S : Type*} [CommRing S] (φ : R →+* S) (x y z : Fin 3 → R) (a b c : R) (k : Fin 3) :
    φ (nu x y z a b c k) = nu (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i)) (φ a) (φ b) (φ c) k := by
  unfold nu; simp only [map_add, map_mul, map_cr]

end vec

/-- a vector without a common prime factor with `e` has an inverse modulo `e` -/
theorem exists_inv {e : ℕ} (he : e ≠ 0) {w : Fin 3 → ℤ} (h : ∀ p : ℕ, p.Prime → p ∣ e → ∃ k, ¬(p : ℤ) ∣ w k) :
    ∃ v : Fin 3 → ℤ, ((ip v w : ℤ) : ZMod e) = 1 := by
  let I : Ideal ℤ := Ideal.span {w 0, w 1, w 2, (e : ℤ)}
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
    have hg' : ¬IsUnit g := fun hu => hne (by rw [hg]; exact Ideal.span_singleton_eq_top.2 hu)
    have hmem : ∀ x ∈ I, g ∣ x := fun x hx => by rw [hg] at hx; exact Ideal.mem_span_singleton.1 hx
    have hge : g ∣ (e : ℤ) := hmem _ (Ideal.subset_span (by simp))
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := g.natAbs) (fun h1 => hg' (Int.isUnit_iff_natAbs_eq.2 h1))
    have hpg' : (p : ℤ) ∣ g := Int.natCast_dvd.2 hpg
    obtain ⟨k, hk⟩ := h p hp (by exact_mod_cast hpg'.trans hge)
    apply hk
    refine hpg'.trans (hmem _ (Ideal.subset_span ?_))
    fin_cases k <;> simp
  have h1 : (1 : ℤ) ∈ I := by rw [hI]; trivial
  simp only [I, Ideal.mem_span_insert, Ideal.mem_span_singleton'] at h1
  obtain ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, h1⟩ := h1
  refine ⟨![a, b, c], ?_⟩
  have : ip ![a, b, c] w = 1 - d * e := by unfold ip; simp; linarith
  rw [this]; simp

/-- Section 6: one number `d` that is good for all triangles at the new face `f`. -/
theorem exists_height {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : Fin 3 → ℤ) (g h : ι → Fin 3 → ℤ) (dg dh : ι → ℤ) (e : ι → ℕ)
    (he : ∀ i ∈ t, e i ≠ 0) (hD : ∀ i ∈ t, (e i : ℤ) ∣ d3 f (g i) (h i))
    (hw : ∀ i ∈ t, ∀ p : ℕ, p.Prime → p ∣ e i → ∃ k, ¬(p : ℤ) ∣ cr (g i) (h i) k)
    (hco : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Nat.Coprime (e i) (e j)) (S : ℤ) :
    ∃ d : ℤ, S ≤ d ∧ d < S + ∏ i ∈ t, (e i : ℤ) ∧ ∀ i ∈ t, ∀ k, (e i : ℤ) ∣ nu f (g i) (h i) d (dg i) (dh i) k := by
  have h1 : ∀ i, ∃ v : Fin 3 → ℤ, i ∈ t → ((ip v (cr (g i) (h i)) : ℤ) : ZMod (e i)) = 1 := fun i => by
    by_cases hi : i ∈ t
    · obtain ⟨v, hv⟩ := exists_inv (he i hi) (hw i hi); exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose v hv using h1
  let r : ι → ℤ := fun i => -ip (v i) (fun k => dg i * cr (h i) f k + dh i * cr f (g i) k) - S
  let a : ι → ℕ := fun i => (r i % e i).toNat
  have ha : ∀ i ∈ t, ((a i : ℕ) : ZMod (e i)) = (r i : ZMod (e i)) := by
    intro i hi
    have h0 : 0 ≤ r i % e i := Int.emod_nonneg _ (by exact_mod_cast he i hi)
    have h1 : ((a i : ℕ) : ℤ) = r i % e i := Int.toNat_of_nonneg h0
    have h2 : (((a i : ℕ) : ℤ) : ZMod (e i)) = (r i : ZMod (e i)) := by
      rw [h1]; exact ZMod.intCast_mod _ _
    simpa using h2
  let x := Nat.chineseRemainderOfFinset a e t he (fun i hi j hj hij => hco i hi j hj hij)
  have hx := Nat.chineseRemainderOfFinset_lt_prod a e he (fun i hi j hj hij => hco i hi j hj hij)
  refine ⟨S + (x.1 : ℕ), by have : (0 : ℤ) ≤ (x.1 : ℕ) := Int.natCast_nonneg _; linarith, ?_, fun i hi k => ?_⟩
  · have : ((x.1 : ℕ) : ℤ) < ((∏ i ∈ t, e i : ℕ) : ℤ) := by exact_mod_cast hx
    push_cast at this; linarith
  · have h2 : ((x.1 : ℕ) : ZMod (e i)) = (r i : ZMod (e i)) := by
      rw [← ha i hi]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (x.2 i hi)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 := map_nu (Int.castRingHom (ZMod (e i))) f (g i) (h i) (S + (x.1 : ℕ)) (dg i) (dh i) k
    simp only [eq_intCast] at h3
    rw [h3]
    refine nu_zero (v := fun k => (v i k : ZMod (e i))) ?_ ?_ ?_ k
    · have h4 := map_d3 (Int.castRingHom (ZMod (e i))) f (g i) (h i)
      simp only [eq_intCast] at h4
      rw [← h4]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hD i hi)
    · have h4 := map_ip (Int.castRingHom (ZMod (e i))) (v i) (cr (g i) (h i))
      simp only [eq_intCast] at h4
      rw [hv i hi] at h4
      rw [h4]; congr 1; funext k; exact (map_cr (Int.castRingHom (ZMod (e i))) (g i) (h i) k).symm
    · have h4 := map_ip (Int.castRingHom (ZMod (e i))) (v i) (fun k => dg i * cr (h i) f k + dh i * cr f (g i) k)
      simp only [eq_intCast] at h4
      push_cast
      rw [h2]
      simp only [r]
      push_cast
      rw [h4]
      have h5 : (fun k => ((dg i * cr (h i) f k + dh i * cr f (g i) k : ℤ) : ZMod (e i))) = fun k =>
          (dg i : ZMod (e i)) * cr (fun k => (h i k : ZMod (e i))) (fun k => (f k : ZMod (e i))) k +
          (dh i : ZMod (e i)) * cr (fun k => (f k : ZMod (e i))) (fun k => (g i k : ZMod (e i))) k := by
        funext k
        have a1 := map_cr (Int.castRingHom (ZMod (e i))) (h i) f k
        have a2 := map_cr (Int.castRingHom (ZMod (e i))) f (g i) k
        simp only [eq_intCast] at a1 a2
        push_cast; rw [a1, a2]
      rw [h5]; ring

end PolyhedraGrid
