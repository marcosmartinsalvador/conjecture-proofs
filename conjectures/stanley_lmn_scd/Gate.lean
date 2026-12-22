import conjectures.stanley_lmn_scd.Insert
import conjectures.stanley_lmn_scd.Prog

/-!
# All even matchings of the tokens are available
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

/-- point of the plane: the first two rows are free, the others fixed -/
def pt (f B H2 H1 a b : ℕ) : Fin (f + 2) → ℕ := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val < f then B else if j.val = f then H2 else H1

theorem pt_pl {M B H2 H1 a b : ℕ} (hf : 2 ≤ f) (h1 : a ≤ b) (h2 : b ≤ B) (h3 : B + (M + 2) ≤ H2) (h4 : H2 ≤ H1) :
    Pl f M H2 H1 (pt f B H2 H1 a b) := by
  refine ⟨fun j k hjk => ?_, fun j hj => ?_, ?_, ?_⟩
  · have h : j.val ≤ k.val := hjk
    have := k.isLt
    simp only [pt]; split_ifs <;> omega
  · have h : j.val < f := hj
    simp only [pt]; split_ifs <;> omega
  · have : (s2 f).val = f := rfl
    simp only [pt, this]; split_ifs <;> omega
  · have e : (sL f).val = f + 1 := rfl
    have e1 : f + 1 ≠ 1 := by omega
    have e2 : f ≠ 0 := by omega
    simp [pt, e2]

theorem pt_inj {B H2 H1 a b a' b' : ℕ} (h : pt f B H2 H1 a b = pt f B H2 H1 a' b') : a = a' ∧ b = b' := by
  constructor
  · simpa [pt] using congrFun h ⟨0, by omega⟩
  · simpa [pt] using congrFun h ⟨1, by omega⟩

theorem pt_a (B H2 H1 a b : ℕ) : pt f B H2 H1 (a + 1) b = ad (pt f B H2 H1 a b) ⟨0, by omega⟩ := by
  funext j
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj; rw [ad_self]; simp [pt]
  · have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [ad_ne _ hj]; simp [pt, this]

theorem pt_b (B H2 H1 a b : ℕ) : pt f B H2 H1 a (b + 1) = ad (pt f B H2 H1 a b) ⟨1, by omega⟩ := by
  funext j
  by_cases hj : j = ⟨1, by omega⟩
  · subst hj; rw [ad_self]; simp [pt]
  · have : j.val ≠ 1 := fun h => hj (Fin.ext h)
    rw [ad_ne _ hj]; simp [pt, this]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- a configuration in the plane -/
def cf (f B H2 H1 : ℕ) (a b : ι → ℕ) : ι → Fin (f + 2) → ℕ := fun o => pt f B H2 H1 (a o) (b o)

omit [Fintype ι] [DecidableEq ι] in
theorem cf_inj {B L H2 H1 : ℕ} {a b : ι → ℕ} (h : Vl L a b) : Function.Injective (cf f B H2 H1 a b) :=
  fun x y hxy => h.inj x y (pt_inj hxy).1 (pt_inj hxy).2

omit [Fintype ι] [DecidableEq ι] in
theorem cf_pl {M B H2 H1 : ℕ} (hf : 2 ≤ f) (h3 : B + (M + 2) ≤ H2) (h4 : H2 ≤ H1) {a b : ι → ℕ}
    (h : Vl B a b) (o : ι) : Pl f M H2 H1 (cf f B H2 H1 a b o) := pt_pl hf (h.le o) (h.bd o) h3 h4

/-- lowering one token by one in the plane -/
theorem ok_plane {M B H2 H1 : ℕ} (hf : 2 ≤ f) (h3 : B + (M + 2) ≤ H2) (h4 : H2 ≤ H1) {a b a' b' : ι → ℕ}
    (hV : Vl B a b) (hV' : Vl B a' b') (o : ι) (he : ∀ o', o' ≠ o → a' o' = a o' ∧ b' o' = b o')
    (i : Fin (f + 2)) (hi : cf f B H2 H1 a' b' o = ad (cf f B H2 H1 a b o) i) :
    OK M (cf f B H2 H1 a' b') (cf f B H2 H1 a b) := by
  have p := cf_pl (M := M) hf h3 h4 hV
  have p' := cf_pl (M := M) hf h3 h4 hV'
  have key := ok_move (M := M) (cf_inj (f := f) (B := B) (H2 := H2) (H1 := H1) hV') (fun o => (p' o).1) o
    (cf f B H2 H1 a b o) (p o).1 (by rw [hi]; exact le_ad _ _) (by rw [hi]; exact sum_ad _ _) ?_ ?_ ?_ ?_ ?_
  · have : Function.update (cf f B H2 H1 a' b') o (cf f B H2 H1 a b o) = cf f B H2 H1 a b := by
      funext x
      by_cases hx : x = o
      · rw [hx, Function.update_self]
      · rw [Function.update_of_ne hx]; unfold cf; rw [(he x hx).1, (he x hx).2]
    rwa [this] at key
  · intro o' ho' hh
    unfold cf at hh
    rw [(he o' ho').1, (he o' ho').2] at hh
    exact ho' (cf_inj hV hh)
  · intro t ht1 _ o' _ _
    rw [(p' o').2.2.2, (p' o).2.2.2]; omega
  · intro b hb
    rw [(p o).2.2.1]; exact (p o).2.1 b hb
  · rw [(p o).2.2.1]; omega
  · intro t ht1 _ o' _ _
    rw [(p' o').2.2.1, (p o).2.2.1]; omega

/-- `S` is available for all configurations in the plane -/
def Av (f M : ℕ) (S : Set (Equiv.Perm ι)) : Prop := ∀ L, ∃ B₀, ∀ B ≥ B₀, ∀ H2, B + (M + 2) ≤ H2 → ∀ H1 ≥ H2,
  ∀ a b : ι → ℕ, Vl L a b → ∀ c' : ι → Fin (f + 2) → ℕ, Function.Injective c' → (∀ o, Pl f M H2 H1 (c' o)) →
    Gd (cf f B H2 H1 a b) c' S

/-- **Gate.** -/
theorem av_step {M M' k0 : ℕ} (hf : 2 ≤ f) (hM : M' ≤ M) (H : FS f ι M' k0) {S : Set (Equiv.Perm ι)}
    (hS : S.Nonempty) (h : Av f M S) {γ : Equiv.Perm ι} {o1 o2 o3 : ι} (h12 : o1 ≠ o2) (h13 : o1 ≠ o3)
    (h23 : o2 ≠ o3) (g1 : γ o1 = o3) (g2 : γ o2 = o1) (g3 : γ o3 = o2)
    (go : ∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → γ o = o) :
    Av f M {τ | ∃ σ ∈ S, ∃ g ∈ ({1, γ} : Set (Equiv.Perm ι)), τ = σ * g⁻¹} := by
  intro L
  obtain ⟨E, hE⟩ := program L h12 h13 h23
  obtain ⟨B0, hB0⟩ := h (E + 1)
  refine ⟨B0 + E + 1, fun B hB H2 h2 H1 h1 a b hV c' hc' hp' => ?_⟩
  have h2' : B + (M' + 2) ≤ H2 := by omega
  obtain ⟨u, v, z, r, hzr, hrE, hV', u1, v1, u2, v2, u3, v3, hlow, hprog⟩ := hE B (by omega) a b hV
  have hSg : ({τ | ∃ σ ∈ S, ∃ g ∈ ({1, γ} : Set (Equiv.Perm ι)), τ = σ * g⁻¹}).Nonempty := by
    obtain ⟨σ, hσ⟩ := hS
    exact ⟨σ * 1⁻¹, σ, hσ, 1, by simp, rfl⟩
  have hpM' := fun o => pl_mono hM (hp' o)
  refine hprog (fun a b => Gd (cf f B H2 H1 a b) c' _) ⟨?_, ?_⟩ ?_
  · intro a b o hV hV' hG
    refine gd_ok H hSg hG (fun o => (cf_pl (M := M') hf h2' h1 hV' o).1) (fun o => (hp' o).1)
      (ok_plane hf h2' h1 hV hV' o (fun o' h => ⟨Function.update_of_ne h _ _, rfl⟩) ⟨0, by omega⟩ ?_)
      (ok_refl hc' fun o => (hp' o).1)
    unfold cf; rw [Function.update_self]; exact pt_a _ _ _ _ _
  · intro a b o hV hV' hG
    refine gd_ok H hSg hG (fun o => (cf_pl (M := M') hf h2' h1 hV' o).1) (fun o => (hp' o).1)
      (ok_plane hf h2' h1 hV hV' o (fun o' h => ⟨rfl, Function.update_of_ne h _ _⟩) ⟨1, by omega⟩ ?_)
      (ok_refl hc' fun o => (hp' o).1)
    unfold cf; rw [Function.update_self]; exact pt_b _ _ _ _ _
  · -- the gate
    let U : ι → ℕ := fun o => if o = o1 then z + 1 else if o = o3 then z + 1 else u o
    let V : ι → ℕ := fun o => if o = o1 then r else if o = o3 then r + 1 else v o
    have U1 : U o1 = z + 1 := by simp [U]
    have V1 : V o1 = r := by simp [V]
    have U2 : U o2 = z := by simp [U, h12.symm, h23, u2]
    have V2 : V o2 = r + 1 := by simp [V, h12.symm, h23, v2]
    have U3 : U o3 = z + 1 := by simp [U]
    have V3 : V o3 = r + 1 := by simp [V, h13.symm]
    have Uo : ∀ o, o ≠ o1 → o ≠ o3 → U o = u o := fun o a b => by simp [U, a, b]
    have Vo : ∀ o, o ≠ o1 → o ≠ o3 → V o = v o := fun o a b => by simp [V, a, b]
    have cases4 : ∀ o, o = o1 ∨ o = o2 ∨ o = o3 ∨ (o ≠ o1 ∧ o ≠ o2 ∧ o ≠ o3) := by
      intro o
      by_cases a1 : o = o1
      · exact Or.inl a1
      by_cases a2 : o = o2
      · exact Or.inr (Or.inl a2)
      by_cases a3 : o = o3
      · exact Or.inr (Or.inr (Or.inl a3))
      exact Or.inr (Or.inr (Or.inr ⟨a1, a2, a3⟩))
    have hUV : Vl (E + 1) U V := by
      refine ⟨fun o => ?_, fun o => ?_, fun x y hx hy => ?_⟩
      · rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · omega
        · omega
        · omega
        · rw [Uo o a1 a3, Vo o a1 a3]; exact hV'.le o
      · rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · omega
        · omega
        · omega
        · rw [Vo o a1 a3]; have := hV'.bd o; omega
      · rcases cases4 x with rfl | rfl | rfl | ⟨a1, a2, a3⟩ <;>
          rcases cases4 y with rfl | rfl | rfl | ⟨b1, b2, b3⟩ <;>
          first
          | rfl
          | omega
          | (have := hlow y b1 b2 b3; rw [Vo y b1 b3] at hy; omega)
          | (have := hlow x a1 a2 a3; rw [Vo x a1 a3] at hy; omega)
          | (rw [Uo x a1 a3, Uo y b1 b3] at hx; rw [Vo x a1 a3, Vo y b1 b3] at hy
             exact hV'.inj x y hx hy)
    have hG0 := hB0 B (by omega) H2 h2 H1 h1 U V hUV c' hc' hp'
    have hUVB : Vl B U V := ⟨hUV.le, fun o => (hUV.bd o).trans (by omega), hUV.inj⟩
    have huvB : Vl B u v := ⟨hV'.le, fun o => (hV'.bd o).trans (by omega), hV'.inj⟩
    have p := cf_pl (M := M') hf h2' h1 huvB
    have P := cf_pl (M := M') hf h2' h1 hUVB
    have c1 : cf f B H2 H1 u v o1 = pt f B H2 H1 z r := by unfold cf; rw [u1, v1]
    have c2 : cf f B H2 H1 u v o2 = pt f B H2 H1 z (r + 1) := by unfold cf; rw [u2, v2]
    have c3 : cf f B H2 H1 u v o3 = pt f B H2 H1 (z + 1) r := by unfold cf; rw [u3, v3]
    have C1 : cf f B H2 H1 U V o1 = pt f B H2 H1 (z + 1) r := by unfold cf; rw [U1, V1]
    have C2 : cf f B H2 H1 U V o2 = pt f B H2 H1 z (r + 1) := by unfold cf; rw [U2, V2]
    have C3 : cf f B H2 H1 U V o3 = pt f B H2 H1 (z + 1) (r + 1) := by unfold cf; rw [U3, V3]
    have Co : ∀ o, o ≠ o1 → o ≠ o3 → cf f B H2 H1 U V o = cf f B H2 H1 u v o := fun o a b => by
      unfold cf; rw [Uo o a b, Vo o a b]
    have ma : ∀ x y, pt f B H2 H1 x y ≤ pt f B H2 H1 (x + 1) y ∧
        ∑ i, pt f B H2 H1 (x + 1) y i ≤ (∑ i, pt f B H2 H1 x y i) + 1 := fun x y => by
      rw [pt_a]; exact ⟨le_ad _ _, (sum_ad _ _).le⟩
    have mb : ∀ x y, pt f B H2 H1 x y ≤ pt f B H2 H1 x (y + 1) ∧
        ∑ i, pt f B H2 H1 x (y + 1) i ≤ (∑ i, pt f B H2 H1 x y i) + 1 := fun x y => by
      rw [pt_b]; exact ⟨le_ad _ _, (sum_ad _ _).le⟩
    have rfl' : ∀ w : Fin (f + 2) → ℕ, w ≤ w ∧ ∑ i, w i ≤ (∑ i, w i) + 1 := fun w => ⟨le_rfl, Nat.le_succ _⟩
    refine gd_step H _ c' _ c' S {1, γ} hS hG0 (cf_inj hV') hc' (fun o => (P o).1) (fun o => (hp' o).1)
      (fun o => (p o).1) (fun o => (hp' o).1) ?_ (fun o => rfl' _) ?_ (Or.inl rfl)
    · intro g hg o
      rcases hg with rfl | hg
      · simp only [Function.comp, Equiv.Perm.one_apply]
        rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · rw [c1, C1]; exact ma _ _
        · rw [c2, C2]; exact rfl' _
        · rw [c3, C3]; exact mb _ _
        · rw [Co o a1 a3]; exact rfl' _
      · rw [Set.mem_singleton_iff.1 hg]
        simp only [Function.comp]
        rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · rw [g1, c3, C1]; exact rfl' _
        · rw [g2, c1, C2]; exact mb _ _
        · rw [g3, c2, C3]; exact ma _ _
        · rw [go o a1 a2 a3, Co o a1 a3]; exact rfl' _
    · right
      refine ⟨cf f B H2 H1 U V o3, mem_image_of_mem _ (mem_univ _), cf f B H2 H1 u v o1,
        mem_image_of_mem _ (mem_univ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx hne
        obtain ⟨o, -, rfl⟩ := mem_image.1 hx
        rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · rw [C1, ← c3]; exact mem_image_of_mem _ (mem_univ _)
        · rw [C2, ← c2]; exact mem_image_of_mem _ (mem_univ _)
        · exact absurd rfl hne
        · rw [Co o a1 a3]; exact mem_image_of_mem _ (mem_univ _)
      · intro x hx hne
        obtain ⟨o, -, rfl⟩ := mem_image.1 hx
        rcases cases4 o with rfl | rfl | rfl | ⟨a1, a2, a3⟩
        · exact absurd rfl hne
        · rw [c2, ← C2]; exact mem_image_of_mem _ (mem_univ _)
        · rw [c3, ← C1]; exact mem_image_of_mem _ (mem_univ _)
        · rw [← Co o a1 a3]; exact mem_image_of_mem _ (mem_univ _)
      · intro t ht1 _ x hx _
        obtain ⟨o, -, rfl⟩ := mem_image.1 hx
        rw [(P o).2.2.2, (P o3).2.2.2]; omega
      · intro b hb
        rw [(p o1).2.2.1]; exact (p o1).2.1 b hb
      · rw [(p o1).2.2.1]; omega
      · intro t ht1 _ x hx _
        obtain ⟨o, -, rfl⟩ := mem_image.1 hx
        rw [(p o).2.2.1, (p o1).2.2.1]; omega

omit [DecidableEq ι] in
theorem gd_sub {c c' : ι → Fin (f + 2) → ℕ} {S S' : Set (Equiv.Perm ι)} (h : Gd c c' S) (hs : S' ⊆ S) :
    Gd c c' S' := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun i hi => ?_⟩
  obtain ⟨N, hN⟩ := hI i hi
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3, h4, R, hR⟩ := hN n hn
  exact ⟨h1, h2, h3, h4, R, fun σ hσ => hR σ (hs hσ)⟩

theorem three_cyc {γ : Equiv.Perm ι} (h : γ.IsThreeCycle) : ∃ o1 o2 o3, o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
    γ o1 = o3 ∧ γ o2 = o1 ∧ γ o3 = o2 ∧ ∀ o, o ≠ o1 → o ≠ o2 → o ≠ o3 → γ o = o := by
  have h3 : #γ.support = 3 := h.card_support
  have hord : γ ^ 3 = 1 := by rw [← h.orderOf]; exact pow_orderOf_eq_one γ
  obtain ⟨o1, ho1⟩ : γ.support.Nonempty := card_pos.1 (by omega)
  have n1 : γ o1 ≠ o1 := Equiv.Perm.mem_support.1 ho1
  have hc : γ (γ (γ o1)) = o1 := by
    have := congrArg (fun g : Equiv.Perm ι => g o1) hord
    simpa [pow_succ] using this
  have n2 : γ (γ o1) ≠ γ o1 := fun h => n1 (γ.injective h)
  have n3 : γ (γ o1) ≠ o1 := fun h => by rw [h] at hc; exact n1 hc
  refine ⟨o1, γ (γ o1), γ o1, n3.symm, n1.symm, n2, rfl, hc, rfl, fun o a1 a2 a3 => ?_⟩
  by_contra hne
  have hsub : ({o, o1, γ (γ o1), γ o1} : Finset ι) ⊆ γ.support := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Equiv.Perm.mem_support.2 hne
    · exact ho1
    · exact Equiv.Perm.mem_support.2 (by rw [hc]; exact n3.symm)
    · exact Equiv.Perm.mem_support.2 n2
  have h4 : #({o, o1, γ (γ o1), γ o1} : Finset ι) = 4 := by
    rw [card_insert_of_notMem (by simp [a1, a2, a3]), card_insert_of_notMem (by simp [n3.symm, n1.symm]),
      card_insert_of_notMem (by simp [n2]), card_singleton]
  have := card_le_card hsub
  omega

/-- all even permutations -/
theorem av_alt {M M' k0 : ℕ} (hf : 2 ≤ f) (hM : M' ≤ M) (H : FS f ι M' k0) (h1 : Av f M ({1} : Set (Equiv.Perm ι))) :
    Av f M ((alternatingGroup ι : Subgroup (Equiv.Perm ι)) : Set (Equiv.Perm ι)) := by
  classical
  let F : Finset (Finset (Equiv.Perm ι)) := univ.filter fun S => 1 ∈ S ∧ Av f M (S : Set (Equiv.Perm ι))
  have hF : F.Nonempty := ⟨{1}, by simp only [F, mem_filter, mem_univ, true_and]; simpa using h1⟩
  obtain ⟨S, hSF, hmax⟩ := exists_max_image F card hF
  obtain ⟨-, hS1, hSA⟩ := mem_filter.1 hSF
  have cl : ∀ γ : Equiv.Perm ι, γ.IsThreeCycle → ∀ σ ∈ S, σ * γ⁻¹ ∈ S := by
    intro γ hγ σ hσ
    obtain ⟨o1, o2, o3, a1, a2, a3, a4, a5, a6, a7⟩ := three_cyc hγ
    have hA := av_step hf hM H ⟨1, hS1⟩ hSA a1 a2 a3 a4 a5 a6 a7
    set T := S ∪ S.image fun σ => σ * γ⁻¹ with hT
    have e : (T : Set (Equiv.Perm ι)) =
        {τ | ∃ σ ∈ (S : Set (Equiv.Perm ι)), ∃ g ∈ ({1, γ} : Set (Equiv.Perm ι)), τ = σ * g⁻¹} := by
      ext τ
      simp only [hT, coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨σ, h, rfl⟩)
        · exact ⟨τ, h, 1, Or.inl rfl, by simp⟩
        · exact ⟨σ, h, γ, Or.inr rfl, rfl⟩
      · rintro ⟨σ, h, g, rfl | rfl, rfl⟩
        · left; simpa using h
        · right; exact ⟨σ, h, rfl⟩
    rw [← e] at hA
    have hTF : T ∈ F := mem_filter.2 ⟨mem_univ _, mem_union_left _ hS1, hA⟩
    have h2 := eq_of_subset_of_card_le (subset_union_left : S ⊆ T) (hmax T hTF)
    rw [h2]
    exact mem_union_right _ (mem_image_of_mem _ hσ)
  have cl2 : ∀ τ ∈ Subgroup.closure {σ : Equiv.Perm ι | σ.IsThreeCycle}, ∀ σ ∈ S, σ * τ ∈ S := by
    intro τ hτ
    induction hτ using Subgroup.closure_induction_right with
    | one => intro σ hσ; simpa using hσ
    | mul_right x _ y hy ih =>
      intro σ hσ
      have hy' : (y⁻¹).IsThreeCycle := Equiv.Perm.IsThreeCycle.inv hy
      have := cl _ hy' _ (ih σ hσ)
      rwa [inv_inv, mul_assoc] at this
    | mul_inv_cancel x _ y hy ih =>
      intro σ hσ
      have := cl _ hy _ (ih σ hσ)
      rwa [mul_assoc] at this
  intro L
  obtain ⟨B0, hB0⟩ := hSA L
  refine ⟨B0, fun B hB H2 h2 H1 h3 a b hV c' hc' hp' => gd_sub (hB0 B hB H2 h2 H1 h3 a b hV c' hc' hp') ?_⟩
  intro τ hτ
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hτ
  simpa using cl2 τ hτ 1 hS1

end

/-- **All even matchings.** -/
theorem alt_all (f : ℕ) (hf : 2 ≤ f) (q : ℕ) : ∃ M,
    Av f M ((alternatingGroup (Fin q) : Subgroup (Equiv.Perm (Fin q))) : Set (Equiv.Perm (Fin q))) := by
  obtain ⟨M1, h1⟩ := insert_all f hf q
  obtain ⟨M2, k0, H⟩ := fc_step f hf (Fin q)
  refine ⟨max M1 M2, av_alt hf (le_max_right _ _) H fun L => ⟨L, fun B hB H2 h2 H1 h3 a b hV c' hc' hp' => ?_⟩⟩
  have hV' : Vl B a b := ⟨hV.le, fun o => (hV.bd o).trans hB, hV.inj⟩
  exact h1 H2 H1 _ c' (cf_inj hV) hc' (fun o => pl_mono (le_max_left _ _) (cf_pl hf h2 h3 hV' o))
    fun o => pl_mono (le_max_left _ _) (hp' o)

end StanleyLmn
