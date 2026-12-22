import conjectures.stanley_lmn_scd.Deep

/-!
# Any number of tokens can be brought to any places of the slab
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

/-- the short coordinates -/
def shr (z : Fin (f + 3) → ℕ) : Fin (f + 2) → ℕ := fun a => z a.castSucc

theorem tl_shr {n i : ℕ} {z : Fin (f + 3) → ℕ} (hz : z ∈ srt n (f + 3) (i : ℤ)) : tl i (shr z) = z := by
  apply tl_ext
  · intro a; rw [tl_cast]; rfl
  · have : ∑ c, z c = i := by exact_mod_cast (mem_srt.1 hz).2.1
    rw [Fin.sum_univ_castSucc] at this
    rw [tl_last]
    simp only [rL, shr]; omega

theorem shr_sum {n i : ℕ} {z : Fin (f + 3) → ℕ} (hz : z ∈ srt n (f + 3) (i : ℤ)) :
    ∑ a, shr z a + z (rL f) = i := by
  have : ∑ c, z c = i := by exact_mod_cast (mem_srt.1 hz).2.1
  rw [Fin.sum_univ_castSucc] at this
  exact this

theorem shr_way {R H1 : ℕ} {z : Fin (f + 3) → ℕ} (hz : Dp R z) {t : Fin (f + 2) → ℕ} (ht : Monotone t)
    (h1 : t (sL f) = H1) (hR : H1 < R) : Way R t (shr z) := by
  have h : ∀ j, t j < R := fun j => lt_of_le_of_lt ((ht (Fin.le_last j)).trans h1.le) hR
  refine ⟨fun j => ((h j).trans_le (dp_low hz _)).le, fun j k hjk _ => ⟨?_, (h k).trans_le (dp_low hz _)⟩⟩
  exact dp_mono hz (Fin.castSucc_lt_castSucc_iff.2 hjk)

theorem shr_room {M R n i : ℕ} {z : Fin (f + 3) → ℕ} (hd : Dp R z) (hz : z ∈ srt n (f + 3) (i : ℤ))
    (hR : 3 * M + 3 ≤ R) : Room M i (shr z) := by
  refine ⟨fun a b hab => (mem_srt.1 hz).2.2 (Fin.castSucc_le_castSucc_iff.2 hab), ?_⟩
  have h1 := shr_sum hz
  have h2 : z (sL f).castSucc + R ≤ z (rL f) := dp_mono hd (Fin.castSucc_lt_last _)
  have h3 : shr z (sL f) = z (sL f).castSucc := rfl
  omega

theorem last_big {n i : ℕ} {z : Fin (f + 3) → ℕ} (hz : z ∈ srt n (f + 3) (((f + 3) * i : ℕ) : ℤ)) :
    i ≤ z (rL f) := by
  have h1 : ∑ c, z c = (f + 3) * i := by exact_mod_cast (mem_srt.1 hz).2.1
  have h2 : ∑ c, z c ≤ (f + 3) * z (rL f) := by
    refine (sum_le_card_nsmul univ _ (z (rL f)) fun c _ => (mem_srt.1 hz).2.2 (Fin.le_last c)).trans ?_
    simp
  rw [h1] at h2
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

theorem pl_mono {M M' H2 H1 : ℕ} (h : M ≤ M') {y : Fin (f + 2) → ℕ} (hy : Pl f M' H2 H1 y) :
    Pl f M H2 H1 y := ⟨hy.1, fun b hb => by have := hy.2.1 b hb; omega, hy.2.2⟩

theorem room_ev {ι : Type*} [Fintype ι] (M : ℕ) {e : ι → Fin (f + 2) → ℕ} (he : ∀ o, Monotone (e o)) :
    ∃ J, ∀ i ≥ J, ∀ o, Room M i (e o) := by
  refine ⟨∑ o, ((∑ a, e o a) + e o (sL f)) + (3 * M + 3), fun i hi o => ⟨he o, ?_⟩⟩
  have : (∑ a, e o a) + e o (sL f) ≤ ∑ o, ((∑ a, e o a) + e o (sL f)) :=
    single_le_sum (f := fun o => (∑ a, e o a) + e o (sL f)) (fun _ _ => Nat.zero_le _) (mem_univ o)
  omega

/-- **Insertion.** -/
theorem insert_all (f : ℕ) (hf : 2 ≤ f) (q : ℕ) : ∃ M, ∀ H2 H1 : ℕ, ∀ c c' : Fin q → Fin (f + 2) → ℕ,
    Function.Injective c → Function.Injective c' → (∀ o, Pl f M H2 H1 (c o)) → (∀ o, Pl f M H2 H1 (c' o)) →
    Gd c c' {1} := by
  induction q with
  | zero =>
    obtain ⟨i0, H⟩ := st_exists f hf
    refine ⟨0, fun H2 H1 c c' _ _ _ _ => ⟨i0, fun i hi => ⟨i0 + 2 * i, fun n hn => ?_⟩⟩⟩
    obtain ⟨P, hP⟩ := H n i hi (by omega) (by nlinarith)
    exact ⟨fun o => o.elim0, fun o => o.elim0, fun o => o.elim0, fun o => o.elim0, P,
      fun σ _ => ⟨P, hP, fun o => o.elim0, fun _ _ => rfl⟩⟩
  | succ q ih =>
    obtain ⟨M1, h1⟩ := ih
    obtain ⟨M2, k0, hFS⟩ := fc_step f hf (Fin (q + 1))
    refine ⟨max M1 M2, fun H2 H1 c c' hc hc' hp hp' => ?_⟩
    have hq := fun o => pl_mono (le_max_right M1 M2) (hp o)
    have hq' := fun o => pl_mono (le_max_right M1 M2) (hp' o)
    obtain ⟨I, hI⟩ := h1 H2 H1 (fun o => c o.castSucc) (fun o => c' o.castSucc)
      (fun a b h => Fin.castSucc_injective _ (hc h)) (fun a b h => Fin.castSucc_injective _ (hc' h))
      (fun o => pl_mono (le_max_left _ _) (hp _)) (fun o => pl_mono (le_max_left _ _) (hp' _))
    set R := H1 + 1 + (3 * M2 + 3) with hR
    obtain ⟨I2, hI2⟩ := dp_ex f R
    obtain ⟨J, hJ⟩ := room_ev M2 (fun o => (hp o).1)
    obtain ⟨J', hJ'⟩ := room_ev M2 (fun o => (hp' o).1)
    refine ⟨I + I2 + J + J' + k0, fun i hi => ?_⟩
    have hle : i ≤ (f + 3) * i := Nat.le_mul_of_pos_left _ (by omega)
    obtain ⟨N, hN⟩ := hI ((f + 3) * i) (by omega)
    refine ⟨N + (f + 3) * i, fun n hn => ?_⟩
    obtain ⟨hm, hm', -, -, S0, hS0⟩ := hN n (by omega)
    obtain ⟨P, hP, hPx, -⟩ := hS0 1 rfl
    obtain ⟨z, hz, hz'⟩ := hI2 ((f + 3) * i) (by omega) n (by omega) P
    have eT : i + (f + 2) * i = (f + 3) * i := by ring
    have hT : ∀ w : Sl n (f + 3) ((f + 3) * i), ∑ a, shr w.1 a ≤ (f + 2) * i := by
      intro w
      have a1 := shr_sum w.2
      have a2 := last_big w.2
      omega
    have ndp : ∀ (e : Fin (f + 2) → ℕ), Pl f (max M1 M2) H2 H1 e → ¬ Dp R (tl ((f + 3) * i) e) := by
      intro e he hd
      have := dp_low hd (sL f).castSucc
      rw [tl_cast, he.2.2.2] at this; omega
    refine descend hFS (by omega) (show M2 + 2 ≤ R by omega) hc hc' hq hq' (Fin.last q)
      (Set.singleton_nonempty 1) (n := n) (i := i) (by omega) (hJ i (by omega)) (hJ' i (by omega))
      ((f + 2) * i) (by omega) (shr z.1) (shr (P z).1)
      (shr_way hz (hp _).1 (hp _).2.2.2 (by omega)) (shr_way hz' (hp' _).1 (hp' _).2.2.2 (by omega))
      (by rw [eT]; exact shr_room hz z.2 (by omega)) (by rw [eT]; exact shr_room hz' (P z).2 (by omega))
      ((hT z).trans (Nat.le_add_left _ _)) ((hT (P z)).trans (Nat.le_add_left _ _)) ?_
    rw [eT]
    have ul : ∀ (e : Fin (q + 1) → Fin (f + 2) → ℕ) (y : Fin (f + 2) → ℕ),
        Function.update e (Fin.last q) y (Fin.last q) = y := fun e y => Function.update_self _ _ _
    have uc : ∀ (e : Fin (q + 1) → Fin (f + 2) → ℕ) (y : Fin (f + 2) → ℕ) (o : Fin q),
        Function.update e (Fin.last q) y o.castSucc = e o.castSucc := fun e y o =>
      Function.update_of_ne (Fin.castSucc_lt_last o).ne _ _
    have mk : ∀ (e : Fin (q + 1) → Fin (f + 2) → ℕ) (w : Sl n (f + 3) ((f + 3) * i)),
        (∀ o : Fin q, tl ((f + 3) * i) (e o.castSucc) ∈ srt n (f + 3) (((f + 3) * i : ℕ) : ℤ)) →
        ∀ o, tl ((f + 3) * i) (Function.update e (Fin.last q) (shr w.1) o) ∈
          srt n (f + 3) (((f + 3) * i : ℕ) : ℤ) := by
      intro e w he o
      refine Fin.lastCases ?_ (fun o => ?_) o
      · rw [ul, tl_shr w.2]; exact w.2
      · rw [uc]; exact he o
    have inj : ∀ (e : Fin (q + 1) → Fin (f + 2) → ℕ) (w : Sl n (f + 3) ((f + 3) * i)), Function.Injective e →
        (∀ o, Pl f (max M1 M2) H2 H1 (e o)) → Dp R w.1 →
        (h : ∀ o, tl ((f + 3) * i) (Function.update e (Fin.last q) (shr w.1) o) ∈
          srt n (f + 3) (((f + 3) * i : ℕ) : ℤ)) →
        Function.Injective fun o => (⟨_, h o⟩ : Sl n (f + 3) ((f + 3) * i)) := by
      intro e w he hpe hw h a b hab
      have hab' := congrArg Subtype.val hab
      simp only at hab'
      revert hab'
      refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _; rfl
      · intro hh
        rw [ul, uc, tl_shr w.2] at hh
        exact absurd (hh ▸ hw) (ndp _ (hpe _))
      · intro hh
        rw [ul, uc, tl_shr w.2] at hh
        exact absurd (hh.symm ▸ hw) (ndp _ (hpe _))
      · intro hh
        rw [uc, uc] at hh
        exact he (tl_inj hh)
    refine ⟨mk c z hm, mk c' (P z) hm', inj c z hc hp hz _, inj c' (P z) hc' hp' hz' _, P, ?_⟩
    rintro σ rfl
    refine ⟨P, hP, fun o => ?_, fun _ _ => rfl⟩
    refine Fin.lastCases ?_ (fun o => ?_) o
    · have e1 : (⟨_, mk c z hm (Fin.last q)⟩ : Sl n (f + 3) ((f + 3) * i)) = z :=
        Subtype.ext (by simp only [ul]; exact tl_shr z.2)
      have e2 : (⟨_, mk c' (P z) hm' (Fin.last q)⟩ : Sl n (f + 3) ((f + 3) * i)) = P z :=
        Subtype.ext (by simp only [ul]; exact tl_shr (P z).2)
      simp only [Equiv.Perm.one_apply]
      rw [e1, e2]
    · have e1 : (⟨_, mk c z hm o.castSucc⟩ : Sl n (f + 3) ((f + 3) * i)) = ⟨_, hm o⟩ :=
        Subtype.ext (by simp only [uc])
      have e2 : (⟨_, mk c' (P z) hm' o.castSucc⟩ : Sl n (f + 3) ((f + 3) * i)) = ⟨_, hm' o⟩ :=
        Subtype.ext (by simp only [uc])
      simp only [Equiv.Perm.one_apply]
      rw [e1, e2]
      exact hPx o

end StanleyLmn
