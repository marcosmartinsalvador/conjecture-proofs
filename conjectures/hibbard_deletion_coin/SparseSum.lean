import conjectures.hibbard_deletion_coin.Sparse
import conjectures.hibbard_deletion_coin.SparseFar
import conjectures.hibbard_deletion_coin.Cell4

/-! The contributions of all keys of a set `S` of slots, when the old stamps are at the keys of a
set `O` of slots, averaged over the keys. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The first key of `O` at or after `z`. -/
def firstB (O : Finset (Fin n)) (c : Fin n → Fin M) (z : ℤ) : ℤ :=
  z - 1 + distB O c (z - 1) (sg true) (n * M) 1

/-- The pair that starts there and at the next key of `O` on the side `e`. -/
def pairB (O : Finset (Fin n)) (out : ℤ → Bool) (e : Bool) (c : Fin n → Fin M) (z : ℤ) :
    Fin 2 → Walker :=
  ![mk out (firstB O c z),
    mk out (firstB O c z + sg e * distB O c (firstB O c z) (sg e) (n * M) 1)]

/-- The pair, the walker of the key in slot `a` and that of the next key of `S`. -/
def quadB (S : Finset (Fin n)) (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n)
    (s : Fin 2 → Walker) : Fin 4 → Walker :=
  ![s 0, s 1, mk out (pos a (c a)),
    mk out (pos a (c a) + sg true * distB S c (pos a (c a)) (sg true) (n * M) 1)]

/-- The walker `x`, the walker of the key in slot `a` and that of the next key of `S`. -/
def tripB (S : Finset (Fin n)) (out : ℤ → Bool) (c : Fin n → Fin M) (a : Fin n) (x : Walker) :
    Fin 3 → Walker :=
  ![x, mk out (pos a (c a)),
    mk out (pos a (c a) + sg true * distB S c (pos a (c a)) (sg true) (n * M) 1)]

/-- The keys of one slot are spread out. -/
lemma slot_sum (hnM : n ≤ M) {t : ℝ} (ht : 1 ≤ t) (z : ℤ) (i : Fin n) :
    (∑ a : Fin M, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2)) / (M : ℝ) ≤ 16 / (t * n) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have t0 : 0 < t := by linarith
  have hh : (n : ℝ) / M ≤ 1 := by rw [div_le_one hM]; exact_mod_cast hnM
  have h1 : ∑ a : Fin M, 1 / (((pos i a : ℝ) / M - z / M) ^ 2 + t ^ 2) ≤ 8 / (t * (n / M)) := by
    calc _ = ∑ x ∈ range M, 1 / ((x * (n / M : ℝ) + ((i : ℕ) - z) / M) ^ 2 + t ^ 2) := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun x : ℕ => 1 / ((x * (n / M : ℝ) + ((i : ℕ) - z) / M) ^ 2 + t ^ 2))]
          refine sum_congr rfl fun a _ => ?_
          congr 3
          unfold pos; push_cast; ring
      _ ≤ _ := sum_bump ht (by positivity) hh _ _
  calc _ ≤ 8 / (t * (n / M)) / M := by gcongr
    _ = 8 / (t * n) := by field_simp
    _ ≤ _ := by gcongr; norm_num

lemma pairB_pc {O : Finset (Fin n)} {e : Bool} (out : ℤ → Bool) {A A' : Fin n → Finset (Fin M)}
    {p : ℤ} {y : ℕ} (h0 : A (slot n p) = {lev n M p}) (h : LeafB O p e A A' y) :
    PC 0 1 e A' ![mk out p, mk out (p + sg e * y)] := by
  have e1 : sg e * sg e = 1 := by cases e <;> simp [sg]
  have e2 : sg e * (p + sg e * y - p) = y := by linear_combination (y : ℤ) * e1
  refine ⟨⟨h.ne, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub_singleton (h.sub _) h0 (h.ne _)
    · exact h.land
  · intro i
    fin_cases i <;> exact mk_wf _ _
  · change 0 < sg e * (p + sg e * y - p)
    rw [e2]; have := h.one; omega
  · change sg e * (p + sg e * y - p) ≤ n * M
    rw [e2]; exact_mod_cast h.le

/-- The state after the hop to the next key of `S`. -/
lemma quadB_state {O S : Finset (Fin n)} (hOS : Disjoint O S) (out : ℤ → Bool)
    {A : Fin n → Finset (Fin M)} {a : Fin n} (ha : a ∈ S) {u : Fin M} {s : Fin 2 → Walker}
    (h0 : ∀ i, slot n (s i).loc ∈ O) {e : Bool} (hs : PC 0 1 e A s)
    {A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : LeafB S (pos a u) true (update A a {u}) A' z) :
    let s' : Fin 4 → Walker := ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * z)]
    PC 0 1 e A' s' ∧ (s' 2).loc ≤ (s' 3).loc ∧ gp M (s' ∘ g23) = (z : ℝ) / M ∧
      slots n s' = insert (slot n (pos a u + sg true * z)) (insert a (slots n s)) := by
  intro s'
  have hsl : slots n s' = insert (slot n (pos a u + sg true * z)) (insert a (slots n s)) := by
    ext j
    rw [mem_slots, mem_insert, mem_insert, mem_slots]
    simp only [s', Fin.exists_fin_succ, IsEmpty.exists_iff]
    simp [mk, slot_pos, eq_comm]
    tauto
  have hocc : ∀ i, update A a {u} (slot n (s i).loc) = {lev n M (s i).loc} := by
    intro i
    rw [update_of_ne (by intro hi; exact disjoint_left.1 hOS (h0 i) (by rw [hi]; exact ha))]
    exact hs.ok.occ i
  refine ⟨⟨⟨h.ne, ?_⟩, ?_, hs.pos, hs.le⟩, ?_, ?_, hsl⟩
  · intro i
    fin_cases i
    · exact sub_singleton (h.sub _) (hocc 0) (h.ne _)
    · exact sub_singleton (h.sub _) (hocc 1) (h.ne _)
    · have h2 : update A a {u} a = {u} := update_self ..
      change A' (slot n (pos a u)) = {lev n M (pos a u)}
      rw [slot_pos, lev_pos]
      exact sub_singleton (h.sub _) h2 (h.ne _)
    · exact h.land
  · intro i
    fin_cases i
    · exact hs.wf 0
    · exact hs.wf 1
    · exact mk_wf _ _
    · exact mk_wf _ _
  · change pos a u ≤ pos a u + sg true * z
    simp [sg]
  · unfold gp
    change (((pos a u + sg true * z : ℤ) : ℝ) - (pos a u : ℤ)) / M = _
    simp [sg]

/-- The average over the key of `a` and over the next key of `S`, when the pair is known. -/
lemma sparse_key {n M : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) {S : Finset (Fin n)}
    (hS : S.Nonempty) {out : ℤ → Bool} {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    {a : Fin n} (haS : a ∈ S) (hAa : A a = univ) {s : Fin 2 → Walker} {z : ℤ} {μ K : ℝ}
    (hμ : 1 ≤ μ) (hK : 0 ≤ K) (F : (Fin n → Fin M) → (Fin 4 → Walker) → ℝ)
    (h : ∀ (u : Fin M) A' y, LeafB S (pos a u) true (update A a {u}) A' y →
      cav A' (fun c => F c ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
        1 / (((pos a u : ℝ) / M - z / M) ^ 2 + μ ^ 2) * K * Real.exp (1 / 4 *
          D (insert (slot n (pos a u + sg true * y)) (insert a (slots n s))) A')) :
    cav A (fun c => F c (quadB S out c a s)) ≤
      16 / (μ * n) * (K * (2 * Real.exp (1 / 4 * D (slots n s) A))) := by
  set R := K * (2 * Real.exp (1 / 4 * D (slots n s) A)) with hR
  have hR0 : 0 ≤ R := by positivity
  rw [cav_reveal hA a]
  have h1 : ∀ u ∈ A a, cav (update A a {u}) (fun c => F c (quadB S out c a s)) ≤
      1 / (((pos a u : ℝ) / M - z / M) ^ 2 + μ ^ 2) * R := by
    intro u hu
    set g := 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + μ ^ 2) with hg
    have hg0 : 0 ≤ g := by positivity
    have hA1ne : ∀ i, (update A a {u} i).Nonempty := by
      intro i
      by_cases hi : i = a
      · subst hi; simp
      · simpa [hi] using hA i
    have e1 : cav (update A a {u}) (fun c => F c (quadB S out c a s)) =
        hopB S (pos a u) true (update A a {u}) (fun A' y => cav A' fun c =>
          F c ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y)]) := by
      rw [← cav_hopB S (pos a u) true (update A a {u})
        (fun c y => F c ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y)])]
      refine cav_congr fun c hc => ?_
      have h1 := hc a
      rw [update_self, mem_singleton] at h1
      unfold quadB
      rw [h1]
    rw [e1]
    refine (hopB_mono hS hA1ne fun A' y hl => h u A' y hl).trans ?_
    rw [hopB_mul]
    have h5 := hopB_exp (θ := 1 / 4) (by norm_num) (by norm_num) S (pos a u) true
      (insert a (slots n s)) (update A a {u})
    rw [D_update_mem A {u} (mem_insert_self _ _)] at h5
    have h6 : D (insert a (slots n s)) A ≤ D (slots n s) A := D_anti (subset_insert _ _) A
    calc _ ≤ g * K * (2 * Real.exp (1 / 4 * D (slots n s) A)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
          gcongr
      _ = _ := by rw [hR]; ring
  have h2 : (∑ u ∈ A a, cav (update A a {u}) (fun c => F c (quadB S out c a s))) / ((A a).card : ℝ) ≤
      (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + μ ^ 2) * R) / ((A a).card : ℝ) := by
    gcongr with u hu
    exact h1 u hu
  refine h2.trans ?_
  rw [hAa, card_univ, Fintype.card_fin, ← sum_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (slot_sum hnM hμ z a) hR0

set_option maxHeartbeats 1000000 in
/-- What one cell contributes, when the old stamps are at the keys of `O`. -/
theorem sparse_far : ∃ N : ℕ, ∃ C : ℝ, 4 * L0 + 4 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n + 1 ≤ M → ∀ (out : ℤ → Bool) (e : Bool) (w : ℕ) (z : ℤ) (O S : Finset (Fin n)),
      O.Nonempty → Disjoint O S → O.card ≤ S.card → S.card ≤ 2 * O.card →
      cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a ∈ S,
        ((QQ 1 1 true out 0 1 e)^[w] (farF4 (tt n w + n / O.card) z)) c
          (quadB S out c a (pairB O out e c z))) ≤ C := by
  obtain ⟨N, C, hN, hC, hE⟩ := E_farL
  refine ⟨N, 256 * C, hN, by linarith, ?_⟩
  intro n M _ _ hNn hnM out e w z O S hO hOS hc1 hc2
  have hn := hN.trans hNn
  have hnM' : n ≤ M := by omega
  have hS : S.Nonempty := card_pos.1 (hO.card_pos.trans_le hc1)
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hO0 : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hOn : (O.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ O).trans_eq (Fintype.card_fin n)
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  set l : ℝ := n / O.card with hl
  have hl1 : 1 ≤ l := by rw [hl, one_le_div hO0]; exact hOn
  have hlS : (n : ℝ) / S.card ≤ l := by
    rw [hl]; gcongr
  set μ := tt n w + l with hμ
  have hμ1 : 1 ≤ μ := by have := one_le_tt n w; linarith
  have hμ0 : 0 < μ := by linarith
  set K := C * (μ * l) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [cav_sum]
  have key : ∀ a ∈ S, cav (fun _ => univ) (fun c : Fin n → Fin M =>
      ((QQ 1 1 true out 0 1 e)^[w] (farF4 μ z)) c (quadB S out c a (pairB O out e c z))) ≤
      16 / (μ * n) * (K * 8) := by
    intro a ha
    set G : (Fin n → Fin M) → (Fin 4 → Walker) → ℝ :=
      fun c s => ((QQ 1 1 true out 0 1 e)^[w] (farF4 μ z)) c s with hG
    unfold pairB firstB
    rw [cav_hopB O (z - 1) true (fun _ => univ) (fun c y => G c (quadB S out c a
      ![mk out (z - 1 + y), mk out (z - 1 + y + sg e * distB O c (z - 1 + y) (sg e) (n * M) 1)]))]
    have h1 : hopB O (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => cav A'
        (fun c : Fin n → Fin M => G c (quadB S out c a ![mk out (z - 1 + y),
          mk out (z - 1 + y + sg e * distB O c (z - 1 + y) (sg e) (n * M) 1)]))) ≤
        hopB O (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y =>
          16 / (μ * n) * (K * 4) *
            Real.exp (1 / 4 * D (insert (slot n (z - 1 + sg true * y)) ∅) A')) := by
      refine hopB_mono hO hA fun A1 y hl1' => ?_
      have e0 : z - 1 + sg true * (y : ℤ) = z - 1 + y := by simp [sg]
      have hland := hl1'.land
      have hmem := hl1'.mem
      rw [e0] at hland hmem ⊢
      set p := z - 1 + (y : ℤ) with hp
      rw [cav_hopB O p e A1 (fun c y' => G c (quadB S out c a ![mk out p, mk out (p + sg e * y')]))]
      have h2 : hopB O p e A1 (fun A' y' => cav A' fun c =>
          G c (quadB S out c a ![mk out p, mk out (p + sg e * y')])) ≤
          hopB O p e A1 (fun A' y' => 16 / (μ * n) * (K * 2) *
            Real.exp (1 / 4 * D (insert (slot n (p + sg e * y')) (insert (slot n p) ∅)) A')) := by
        refine hopB_mono hO hl1'.ne fun A2 y' hl2 => ?_
        have hpc := pairB_pc out hland hl2
        set s : Fin 2 → Walker := ![mk out p, mk out (p + sg e * y')] with hs
        have hsl : slots n s = insert (slot n (p + sg e * y')) (insert (slot n p) ∅) := by
          rw [hs, slots_pair]
        have haO : a ∉ O := fun h => disjoint_left.1 hOS h ha
        have hAa : A2 a = univ := by rw [hl2.same a haO, hl1'.same a haO]
        have hsO : ∀ i, slot n (s i).loc ∈ O := by
          intro i
          fin_cases i
          · exact hmem
          · exact hl2.mem
        rw [← hsl]
        have h3 := sparse_key hnM' hS (out := out) hl2.ne ha hAa (s := s) (z := z) hμ1 hK0 G
          (fun u A3 y3 hl3 => by
            obtain ⟨k1, k2, k3, k4⟩ := quadB_state hOS out ha hsO hpc hl3
            set s' : Fin 4 → Walker :=
              ![s 0, s 1, mk out (pos a u), mk out (pos a u + sg true * y3)] with hs'
            have hd0 := DD_nonneg A3 s'
            have hcard : (slots n s').card ≤ 4 := by
              have := card_slots_le (n := n) s'
              rwa [Fintype.card_fin] at this
            have hsub : ∀ i, i ∈ O → A3 i ⊆ A2 i := by
              intro i hi x hx
              have := hl3.sub i hx
              rwa [update_of_ne (by rintro rfl; exact haO hi)] at this
            have b1 : (y : ℝ) / M ≤ 8 * l * (1 + DD A3 s') := distB_le_of hl1'.one hl1'.le
              (fun x x1 x2 xO hx => hl1'.swept x x1 x2 xO (hl2.sub _ (hsub _ xO hx))) hO hnM hcard
            have b2 : (y' : ℝ) / M ≤ 8 * l * (1 + DD A3 s') := distB_le_of hl2.one hl2.le
              (fun x x1 x2 xO hx => hl2.swept x x1 x2 xO (hsub _ xO hx)) hO hnM hcard
            have b3 : (y3 : ℝ) / M ≤ 8 * l * (1 + DD A3 s') := by
              have := distB_le_of hl3.one hl3.le hl3.swept hS hnM hcard
              refine this.trans ?_
              unfold DD at hd0 ⊢
              gcongr
            have b4 : |((s' 1).rest : ℝ) / M - z / M| ≤ 16 * l * (1 + DD A3 s') := by
              have e1 : ((s' 1).rest : ℝ) / M - z / M = (y - 1) / M + (sg e : ℝ) * (y' / M) := by
                change (((z - 1 + y + sg e * y' : ℤ)) : ℝ) / M - z / M = _
                push_cast; ring
              have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hl1'.one
              have b5 : (0 : ℝ) ≤ (y - 1) / M := div_nonneg (by linarith) hM.le
              have b6 : ((y : ℝ) - 1) / M ≤ y / M := by gcongr; linarith
              have b7 : (0 : ℝ) ≤ (y' : ℝ) / M := by positivity
              rw [e1, abs_le]
              cases e <;> simp only [sg] <;> push_cast <;> constructor <;> linarith
            have h4 := hE n M hNn hnM' out e w z l A3 s' hl1 k1 k2 (by rw [k3]; exact b3) b4
            refine le_trans h4 (le_of_eq ?_)
            rw [← hμ]
            have e2 : ((s' 2).rest : ℝ) = (pos a u : ℤ) := rfl
            unfold DD
            rw [k4, e2, hK]
            ring)
        refine h3.trans (le_of_eq ?_)
        ring
      refine h2.trans ?_
      rw [hopB_mul]
      have h5 := hopB_exp (θ := 1 / 4) (by norm_num) (by norm_num) O p e (insert (slot n p) ∅) A1
      calc _ ≤ 16 / (μ * n) * (K * 2) * (2 * Real.exp (1 / 4 * D (insert (slot n p) ∅) A1)) := by
            gcongr
        _ = _ := by ring
    refine h1.trans ?_
    rw [hopB_mul]
    have h5 := hopB_exp (θ := 1 / 4) (by norm_num) (by norm_num) O (z - 1) true ∅
      (fun _ : Fin n => (univ : Finset (Fin M)))
    rw [D_univ_zero] at h5
    simp only [mul_zero, Real.exp_zero, mul_one] at h5
    calc _ ≤ 16 / (μ * n) * (K * 4) * 2 := by gcongr
      _ = _ := by ring
  refine (sum_le_sum key).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 : (S.card : ℝ) ≤ 2 * O.card := by exact_mod_cast hc2
  have e1 : 16 / (μ * n) * (K * 8) = 128 * C / O.card := by
    rw [hK, hl]; field_simp; norm_num
  rw [e1]
  calc (S.card : ℝ) * (128 * C / O.card) ≤ 2 * O.card * (128 * C / O.card) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The mean contribution of the keys nearby. -/
theorem sparse_near (hn : 4 * L0 + 4 ≤ n) (hnM : n + 1 ≤ M) (out : ℤ → Bool) (w : ℕ)
    {S : Finset (Fin n)} (hS : S.Nonempty) {l : ℝ} (hl : 1 ≤ l) (hlS : (n : ℝ) / S.card ≤ l) :
    cav (fun _ => univ) (fun c : Fin n → Fin M => ∑ a ∈ S,
      ((Q out)^[w] (nearF (tt n w + l))) c (tripB S out c a (mk out (pos a (c a))))) ≤
      S.card * (256 * (129 * Cv16 + 1 + Kr 3) * (4 * l)) := by
  have hnM' : n ≤ M := by omega
  have hM := M_pos' (M := M)
  have hCv := Cv16_pos
  have hKr := Kr_ge 3
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  set K := 256 * (129 * Cv16 + 1 + Kr 3) with hK
  have hK0 : 0 ≤ K := by positivity
  rw [cav_sum]
  have key : ∀ a ∈ S, cav (fun _ => univ) (fun c : Fin n → Fin M =>
      ((Q out)^[w] (nearF (tt n w + l))) c (tripB S out c a (mk out (pos a (c a))))) ≤
      K * (4 * l) := by
    intro a ha
    rw [cav_reveal hA a]
    have h1 : ∀ u ∈ (univ : Finset (Fin M)), cav (update (fun _ => univ) a {u})
        (fun c : Fin n → Fin M => ((Q out)^[w] (nearF (tt n w + l))) c
          (tripB S out c a (mk out (pos a (c a))))) ≤ K * (4 * l) := by
      intro u _
      set A1 : Fin n → Finset (Fin M) := update (fun _ => univ) a {u} with hA1
      have hA1ne : ∀ i, (A1 i).Nonempty := by
        intro i
        by_cases hi : i = a
        · subst hi; simp [hA1]
        · simp [hA1, hi]
      have e1 : cav A1 (fun c : Fin n → Fin M => ((Q out)^[w] (nearF (tt n w + l))) c
          (tripB S out c a (mk out (pos a (c a))))) =
          hopB S (pos a u) true A1 (fun A' y => cav A' fun c =>
            ((Q out)^[w] (nearF (tt n w + l))) c
              ![mk out (pos a u), mk out (pos a u), mk out (pos a u + sg true * y)]) := by
        rw [← cav_hopB S (pos a u) true A1 (fun c y => ((Q out)^[w] (nearF (tt n w + l))) c
          ![mk out (pos a u), mk out (pos a u), mk out (pos a u + sg true * y)])]
        refine cav_congr fun c hc => ?_
        have h1 := hc a
        rw [hA1, update_self, mem_singleton] at h1
        unfold tripB
        rw [h1]
      rw [e1]
      have hDS : D (insert a ∅) A1 = 0 := by
        rw [hA1, D_update_mem _ {u} (mem_insert_self _ _), D_univ_zero]
      have h2 : hopB S (pos a u) true A1 (fun A' y => cav A' fun c =>
            ((Q out)^[w] (nearF (tt n w + l))) c
              ![mk out (pos a u), mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
          hopB S (pos a u) true A1 (fun A' y => K * (2 * l) *
            Real.exp (1 / 16 * D (insert (slot n (pos a u + sg true * y)) (insert a ∅)) A')) := by
        refine hopB_mono hS hA1ne fun A' y hl' => ?_
        set s : Fin 3 → Walker :=
          ![mk out (pos a u), mk out (pos a u), mk out (pos a u + sg true * y)] with hs
        have hsl : slots n s = insert (slot n (pos a u + sg true * y)) (insert a ∅) := by
          ext j
          rw [mem_slots]
          simp only [s, Fin.exists_fin_succ, IsEmpty.exists_iff]
          simp [mk, slot_pos, eq_comm]
          tauto
        have hocc : A' (slot n (pos a u)) = {lev n M (pos a u)} := by
          have h2 : A1 a = {u} := update_self ..
          rw [slot_pos, lev_pos]
          exact sub_singleton (hl'.sub _) h2 (hl'.ne _)
        have hok : Ok A' s := ⟨hl'.ne, by
          intro i
          fin_cases i
          · exact hocc
          · exact hocc
          · exact hl'.land⟩
        have hwf : Wf s := by intro i; fin_cases i <;> exact mk_wf _ _
        have hle : (s 1).loc ≤ (s 2).loc := by
          change pos a u ≤ pos a u + sg true * y
          simp [sg]
        have hgp : gp M s = (y : ℝ) / M := by
          unfold gp
          change (((pos a u + sg true * y : ℤ) : ℝ) - (pos a u : ℤ)) / M = _
          simp [sg]
        have hcard : (slots n s).card ≤ 4 := by
          have := card_slots_le (n := n) s
          rw [Fintype.card_fin] at this
          omega
        have hd0 := DD_nonneg A' s
        have b3 : gp M s ≤ 8 * l * (1 + DD A' s) := by
          rw [hgp]
          refine (distB_le_of hl'.one hl'.le hl'.swept hS hnM hcard).trans ?_
          unfold DD at hd0 ⊢
          gcongr
        have h3 := E_nearL hn hnM' out w hl hok hwf hle b3
        refine le_trans h3 (le_of_eq ?_)
        unfold DD
        rw [hsl, ← hK]
        ring
      refine h2.trans ?_
      rw [hopB_mul]
      have h5 := hopB_exp (θ := 1 / 16) (by norm_num) (by norm_num) S (pos a u) true
        (insert a ∅) A1
      rw [hDS] at h5
      simp only [mul_zero, Real.exp_zero, mul_one] at h5
      calc _ ≤ K * (2 * l) * 2 := by gcongr
        _ = _ := by ring
    refine (div_le_div_of_nonneg_right (sum_le_sum h1) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]

end Coin
