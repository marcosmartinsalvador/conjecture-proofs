import conjectures.shuffle_sorting.Pass

/-! Rounds: butterflies on disjoint groups of wires, with any fixed relabelling before and after. -/

namespace ShuffleSort

open Finset

/-- One round on the wires `W`: any pass of `K` steps in each group of `2 ^ K` wires. -/
def Basic (K : ℕ) {W : Type} (F : (W → Bool) → W → Bool) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (e e' : W ≃ C × V K) (o : C → Ops K),
    ∀ x w, F x w = gb K (o (e' w).1) (fun u => x (e.symm ((e' w).1, u))) (e' w).2

/-- `T` rounds. -/
inductive Net (K : ℕ) {W : Type} : ℕ → ((W → Bool) → W → Bool) → Prop
  | nil : Net K 0 id
  | cons {T F G} : Net K T F → Basic K G → Net K (T + 1) (G ∘ F)

variable {W W' : Type}

lemma Basic.mono {K : ℕ} {F : (W → Bool) → W → Bool} (h : Basic K F) {x y : W → Bool} (hxy : x ≤ y) : F x ≤ F y := by
  obtain ⟨C, _, e, e', o, hF⟩ := h
  intro w
  rw [hF, hF]
  exact gb_mono _ _ (fun u => hxy _) _

lemma Basic.zr [Fintype W] {K : ℕ} {F : (W → Bool) → W → Bool} (h : Basic K F) (x : W → Bool) :
    ShuffleSort.zr (F x) = ShuffleSort.zr x := by
  obtain ⟨C, _, e, e', o, hF⟩ := h
  have h1 : F x = (fun s : C × V K => gb K (o s.1) (fun u => x (e.symm (s.1, u))) s.2) ∘ e' := by
    funext w; exact hF x w
  have h2 : x = (fun s : C × V K => x (e.symm s)) ∘ e := by funext w; simp
  rw [h1, zr_comp]
  conv_rhs => rw [h2, zr_comp]
  rw [zr_eq_sum, zr_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [← zr_eq_sum, ← zr_eq_sum]
  exact zr_gb K (o c) (fun u => x (e.symm (c, u)))

lemma Net.mono {K T : ℕ} {F : (W → Bool) → W → Bool} (h : Net K T F) {x y : W → Bool} (hxy : x ≤ y) : F x ≤ F y := by
  induction h with
  | nil => exact hxy
  | cons _ hG ih => exact hG.mono ih

lemma Net.zr [Fintype W] {K T : ℕ} {F : (W → Bool) → W → Bool} (h : Net K T F) (x : W → Bool) :
    ShuffleSort.zr (F x) = ShuffleSort.zr x := by
  induction h with
  | nil => rfl
  | cons _ hG ih => rw [Function.comp, hG.zr, ih]

lemma Net.on [Fintype W] {K T : ℕ} {F : (W → Bool) → W → Bool} (h : Net K T F) (x : W → Bool) :
    ShuffleSort.on (F x) = ShuffleSort.on x := by
  have h1 := h.zr x
  have h2 := zr_add_on x
  have h3 := zr_add_on (F x)
  omega

lemma Net.comp {K T T' : ℕ} {F G : (W → Bool) → W → Bool} (hF : Net K T F) (hG : Net K T' G) : Net K (T + T') (G ∘ F) := by
  induction hG with
  | nil => exact hF
  | @cons n F0 B _ hB ih =>
    have := Net.cons ih hB
    exact this

lemma Basic.net {K : ℕ} {F : (W → Bool) → W → Bool} (h : Basic K F) : Net K 1 F := Net.cons Net.nil h

/-- Groups of one dimension. -/
lemma Basic.of_prod {K g : ℕ} {J : Type} [Fintype J] (hg : g ≤ K) (hJ : 2 ^ (K - g) ∣ Fintype.card J) (e e' : W ≃ J × V g)
    {F : (W → Bool) → W → Bool} (hF : ∀ x w, F x w = bf g (fun u => x (e.symm ((e' w).1, u))) (e' w).2) : Basic K F := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, K = g + r := ⟨K - g, by omega⟩
  rw [Nat.add_sub_cancel_left] at hJ
  obtain ⟨m, hm⟩ := hJ
  let a : J ≃ Fin m × V r := Fintype.equivOfCardEq (by rw [hm]; simp [mul_comm])
  let b : J × V g ≃ Fin m × V (g + r) :=
    ((Equiv.prodCongr a (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (Equiv.refl _) (splitE g r).symm)
  have hb : ∀ j u, b (j, u) = ((a j).1, (splitE g r).symm ((a j).2, u)) := fun j u => rfl
  have hb' : ∀ i q u, b.symm (i, (splitE g r).symm (q, u)) = (a.symm (i, q), u) := by
    intro i q u; rw [Equiv.symm_apply_eq, hb]; simp
  refine ⟨Fin m, inferInstance, e.trans b, e'.trans b, fun _ => parOps g r fun _ => allOps .minmax g, fun x w => ?_⟩
  rw [bf_pad, hF]
  rcases h : e' w with ⟨j, u⟩
  simp only [Equiv.trans_apply, h, hb, Equiv.apply_symm_apply, Equiv.symm_trans_apply, hb', Prod.mk.eta, Equiv.symm_apply_apply]

/-- Any relabelling is a round. -/
lemma Basic.perm [Fintype W] {K : ℕ} (hW : 2 ^ K ∣ Fintype.card W) (σ : W ≃ W) : Basic K (fun x : W → Bool => x ∘ σ) := by
  refine Basic.of_prod (g := 0) (J := W) (Nat.zero_le _) (by simpa using hW) (Equiv.prodUnique W (V 0)).symm
    (σ.trans (Equiv.prodUnique W (V 0)).symm) ?_
  intro x w
  simp [bf]

lemma Basic.id [Fintype W] {K : ℕ} (hW : 2 ^ K ∣ Fintype.card W) : Basic K (_root_.id : (W → Bool) → W → Bool) :=
  Basic.perm hW (Equiv.refl W)

lemma Net.pad [Fintype W] {K T : ℕ} (hW : 2 ^ K ∣ Fintype.card W) {F : (W → Bool) → W → Bool} (h : Net K T F) (T' : ℕ) (hT : T ≤ T') :
    Net K T' F := by
  induction T', hT using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have := Net.cons ih (Basic.id hW)
    exact this

/-- Renaming the wires. -/
lemma Basic.conj {K : ℕ} {F : (W → Bool) → W → Bool} (h : Basic K F) (i : W' ≃ W) :
    Basic K (fun (x : W' → Bool) => F (x ∘ i.symm) ∘ i) := by
  obtain ⟨C, hC, e, e', o, h3⟩ := h
  exact ⟨C, hC, i.trans e, i.trans e', o, fun x w => h3 _ _⟩

lemma Net.conj {K T : ℕ} {F : (W → Bool) → W → Bool} (h : Net K T F) (i : W' ≃ W) :
    Net K T (fun (x : W' → Bool) => F (x ∘ i.symm) ∘ i) := by
  induction h with
  | nil => convert (Net.nil : Net K 0 (_root_.id : (W' → Bool) → W' → Bool)) using 1; funext x w; simp
  | cons _ hG ih =>
    convert Net.cons ih (hG.conj i) using 1
    funext x w
    simp [Function.comp_def]

/-- Rounds side by side, on the parts of a partition of the wires. -/
def glue {N : Type} (bag : W → N) (G : (v : N) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool) (x : W → Bool) : W → Bool :=
  fun w => G (bag w) (fun u => x u.1) ⟨w, rfl⟩

lemma glue_apply {N : Type} (bag : W → N) (G : (v : N) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool) (x : W → Bool)
    (v : N) (w : {w // bag w = v}) : glue bag G x w.1 = G v (fun u => x u.1) w := by
  obtain ⟨w, rfl⟩ := w
  rfl

lemma Basic.glue {N : Type} [Fintype N] {K : ℕ} (bag : W → N) (G : (v : N) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool)
    (h : ∀ v, Basic K (G v)) : Basic K (glue bag G) := by
  classical
  choose C hC e e' o h3 using h
  let r : W ≃ Σ v, {w // bag w = v} := (Equiv.sigmaFiberEquiv bag).symm
  let a : (Σ v, C v × V K) ≃ (Σ v, C v) × V K := (Equiv.sigmaProdDistrib C (V K)).symm
  refine ⟨Σ v, C v, inferInstance, (r.trans (Equiv.sigmaCongrRight e)).trans a,
    (r.trans (Equiv.sigmaCongrRight e')).trans a, fun s => o s.1 s.2, fun x w => ?_⟩
  exact h3 (bag w) (fun u => x u.1) ⟨w, rfl⟩

lemma Net.inv {K T : ℕ} {F : (W → Bool) → W → Bool} (h : Net K T F) :
    (T = 0 ∧ F = _root_.id) ∨ ∃ T' F' B, T = T' + 1 ∧ Net K T' F' ∧ Basic K B ∧ F = B ∘ F' := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hF hB => exact Or.inr ⟨_, _, _, rfl, hF, hB, rfl⟩

lemma glue_id {N : Type} (bag : W → N) : glue bag (fun _ => _root_.id) = (_root_.id : (W → Bool) → W → Bool) := rfl

lemma glue_comp {N : Type} (bag : W → N) (F G : (v : N) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool) :
    glue bag (fun v => G v ∘ F v) = glue bag G ∘ glue bag F := by
  funext x w
  simp only [Function.comp, glue]
  congr 1
  funext u
  exact (glue_apply bag F x _ u).symm

lemma Net.glue {N : Type} [Fintype N] {K T : ℕ} (bag : W → N) (G : (v : N) → ({w // bag w = v} → Bool) → {w // bag w = v} → Bool)
    (h : ∀ v, Net K T (G v)) : Net K T (glue bag G) := by
  induction T generalizing G with
  | zero =>
    have : G = fun _ => _root_.id := by
      funext v
      rcases (h v).inv with h | ⟨_, _, _, h, _⟩
      · exact h.2
      · omega
    rw [this, glue_id]
    exact Net.nil
  | succ T ih =>
    have : ∀ v, ∃ F B, Net K T F ∧ Basic K B ∧ G v = B ∘ F := by
      intro v
      rcases (h v).inv with h | ⟨T', F, B, h, hF, hB, e⟩
      · omega
      · obtain rfl : T = T' := by omega
        exact ⟨F, B, hF, hB, e⟩
    choose F B hF hB hG using this
    have h2 : G = fun v => B v ∘ F v := funext hG
    rw [h2, glue_comp]
    exact Net.cons (ih F hF) (Basic.glue bag B hB)

end ShuffleSort
