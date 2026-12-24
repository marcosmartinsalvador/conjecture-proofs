import conjectures.evasiveness_general_bound.OmaChain

/-!
# Part 3: a shallow decision tree makes the complex acyclic

Copied, unchanged except for the split into files, from
`proofs/wpc-evasiveness-conjecture.R1.H1.R1.H1.lean` in the repository
github.com/lefttosolve2/open-math-agents (Left to Solve), under the Apache License 2.0:
see `OLIVER_LICENSE.txt` and `OLIVER_NOTICE.md` in this folder.
Parts 1 to 7 of that file are credited there to @IvanWest33 (copied by @Semyazi from their
`reductions/wpc-evasiveness-conjecture.R1.lean`).
Our only changes: the file was cut into several files at its part boundaries, and each piece
opens the namespace again; the line that opened the namespace of their own problem statement
was dropped, since nothing here uses it.
-/

namespace OMA.Ev6

open scoped BigOperators Classical

/-! ### Part 3: Decision trees on finite ground sets and acyclicity of non-evasive complexes -/

section NonEvasive

variable {E R : Type*} [DecidableEq E] [CommRing R]

/-- Abstract Boolean decision tree querying membership in a finset `A : Finset E`. -/
inductive BTree (E : Type*) : Type _
  | leaf : Bool → BTree E
  | node : E → BTree E → BTree E → BTree E

def BTree.eval : BTree E → Finset E → Bool
  | .leaf b, _ => b
  | .node e l r, A => if e ∈ A then r.eval A else l.eval A

def BTree.depth : BTree E → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Specialize a decision tree assuming `e ∈ A`. -/
def BTree.fixTrue (e : E) : BTree E → BTree E
  | .leaf b => .leaf b
  | .node f l r => if f = e then r.fixTrue e else .node f (l.fixTrue e) (r.fixTrue e)

lemma BTree.depth_fixTrue_le (e : E) (t : BTree E) :
    (t.fixTrue e).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [BTree.fixTrue, BTree.depth]
  | node f l r ihl ihr =>
    simp only [BTree.fixTrue]
    split_ifs
    · simp only [BTree.depth]; omega
    · simp only [BTree.depth]; omega

lemma BTree.eval_fixTrue (e : E) (t : BTree E) (A : Finset E) :
    (t.fixTrue e).eval A = t.eval (insert e A) := by
  induction t with
  | leaf b => rfl
  | node f l r ihl ihr =>
    by_cases hfe : f = e
    · subst hfe
      simp [BTree.fixTrue, BTree.eval, ihr]
    · by_cases hfA : f ∈ A
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihr]
      · simp [BTree.fixTrue, BTree.eval, hfe, hfA, ihl]

def DownClosed (Δ : Finset (Finset E)) : Prop :=
  ∀ A ∈ Δ, ∀ B : Finset E, B ⊆ A → B ∈ Δ

/-- **Non-evasive implies `R`-acyclic**: if `t` decides a nonempty downward-closed family `Δ`
on ground set `S` in depth `< |S|`, then `sd Δ` is `R`-acyclic for every commutative ring `R`. -/
lemma acyclic_sd_of_btree_aux (d : ℕ) :
    ∀ (t : BTree E) (S : Finset E) (Δ : Finset (Finset E)),
      t.depth ≤ d →
      (∀ A ∈ Δ, A ⊆ S) → DownClosed Δ → ∅ ∈ Δ →
      (∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ)) →
      t.depth < S.card →
      Acyclic R (sd Δ) := by
  induction d with
  | zero =>
    intro t S Δ htd hsub _ hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node _ _ _ => simp [BTree.depth] at htd
  | succ d ih =>
    intro t S Δ htd hsub hdown hempty heval hdepth
    cases t with
    | leaf b =>
      rcases Finset.card_pos.mp hdepth with ⟨s, hs⟩
      have hb : b = true := (heval ∅ (Finset.empty_subset S)).mpr hempty
      have hcone : ∀ A ∈ Δ, insert s A ∈ Δ := fun A hA =>
        (heval (insert s A) (Finset.insert_subset hs (hsub A hA))).mp hb
      exact acyclic_sd_of_cone hempty hcone
    | node e l r =>
      have hl_le : l.depth ≤ d := by simp only [BTree.depth] at htd; omega
      have hr_le : r.depth ≤ d := by simp only [BTree.depth] at htd; omega
      by_cases heS : e ∈ S
      · have hl_depth : l.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        have hr_depth : r.depth < (S.erase e).card := by
          simp only [BTree.depth] at hdepth
          rw [Finset.card_erase_of_mem heS]; omega
        let Δ_del : Finset (Finset E) := Δ.filter (fun A => e ∉ A)
        have hdel_sub : ∀ A ∈ Δ_del, A ⊆ S.erase e := by
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.subset_erase.mpr ⟨hsub A hAΔ, heA⟩
        have hdel_down : DownClosed Δ_del := by
          intro A hA B hBA
          rcases Finset.mem_filter.mp hA with ⟨hAΔ, heA⟩
          exact Finset.mem_filter.mpr ⟨hdown A hAΔ B hBA, fun heB => heA (hBA heB)⟩
        have hdel_empty : ∅ ∈ Δ_del := Finset.mem_filter.mpr ⟨hempty, by simp⟩
        have hdel_eval : ∀ A : Finset E, A ⊆ S.erase e → (l.eval A = true ↔ A ∈ Δ_del) := by
          intro A hA
          have heA : e ∉ A := (Finset.subset_erase.mp hA).2
          have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
          have hte := heval A hAS
          simp only [BTree.eval, heA, ↓reduceIte] at hte
          rw [hte, Finset.mem_filter]
          exact ⟨fun h => ⟨h, heA⟩, fun h => h.1⟩
        have hAc_del : Acyclic R (sd Δ_del) :=
          ih l (S.erase e) Δ_del hl_le hdel_sub hdel_down hdel_empty hdel_eval hl_depth
        by_cases hsing : ({e} : Finset E) ∈ Δ
        · let Δ_lk : Finset (Finset E) := (Δ.filter (fun A => e ∈ A)).image (fun A => A.erase e)
          have hlk_iff : ∀ A : Finset E, A ∈ Δ_lk ↔ e ∉ A ∧ insert e A ∈ Δ := by
            intro A
            simp only [Δ_lk, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨B, ⟨hBΔ, heB⟩, rfl⟩
              exact ⟨Finset.notMem_erase e B, by rwa [Finset.insert_erase heB]⟩
            · rintro ⟨heA, hins⟩
              exact ⟨insert e A, ⟨hins, Finset.mem_insert_self e A⟩, Finset.erase_insert heA⟩
          have hlk_sub : ∀ A ∈ Δ_lk, A ⊆ S.erase e := by
            intro A hA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact Finset.subset_erase.mpr
              ⟨(Finset.subset_insert e A).trans (hsub _ hins), heA⟩
          have hlk_down : DownClosed Δ_lk := by
            intro A hA B hBA
            rcases (hlk_iff A).mp hA with ⟨heA, hins⟩
            exact (hlk_iff B).mpr ⟨fun heB => heA (hBA heB),
              hdown _ hins _ (Finset.insert_subset_insert e hBA)⟩
          have hlk_empty : ∅ ∈ Δ_lk := (hlk_iff ∅).mpr ⟨by simp, by simpa using hsing⟩
          have hlk_eval : ∀ A : Finset E, A ⊆ S.erase e →
              ((r.fixTrue e).eval A = true ↔ A ∈ Δ_lk) := by
            intro A hA
            have heA : e ∉ A := (Finset.subset_erase.mp hA).2
            have hAS : A ⊆ S := (Finset.subset_erase.mp hA).1
            have hinsS : insert e A ⊆ S := Finset.insert_subset heS hAS
            have hte := heval (insert e A) hinsS
            simp only [BTree.eval, Finset.mem_insert_self, ↓reduceIte] at hte
            rw [BTree.eval_fixTrue, hte, hlk_iff]
            exact ⟨fun h => ⟨heA, h⟩, fun h => h.2⟩
          have hAc_lk : Acyclic R (sd Δ_lk) :=
            ih (r.fixTrue e) (S.erase e) Δ_lk
              ((BTree.depth_fixTrue_le e r).trans hr_le)
              hlk_sub hlk_down hlk_empty hlk_eval
              (lt_of_le_of_lt (BTree.depth_fixTrue_le e r) hr_depth)
          let Δ_st : Finset (Finset E) := Δ_lk ∪ Δ_lk.image (insert e)
          have hst_iff : ∀ A : Finset E, A ∈ Δ_st ↔ insert e A ∈ Δ := by
            intro A
            simp only [Δ_st, Finset.mem_union, Finset.mem_image, hlk_iff]
            constructor
            · rintro (⟨_, hins⟩ | ⟨B, ⟨_, hins⟩, rfl⟩)
              · exact hins
              · simpa using hins
            · intro hins
              by_cases heA : e ∈ A
              · right
                refine ⟨A.erase e, ⟨Finset.notMem_erase e A, ?_⟩, Finset.insert_erase heA⟩
                rw [Finset.insert_erase heA]
                rwa [Finset.insert_eq_of_mem heA] at hins
              · left; exact ⟨heA, hins⟩
          have hst_sub : ∀ A ∈ Δ_st, A ∈ Δ := fun A hA =>
            hdown _ ((hst_iff A).mp hA) A (Finset.subset_insert e A)
          have hst_down : DownClosed Δ_st := fun A hA B hBA =>
            (hst_iff B).mpr (hdown _ ((hst_iff A).mp hA) _ (Finset.insert_subset_insert e hBA))
          have hst_empty : ∅ ∈ Δ_st := (hst_iff ∅).mpr (by simpa using hsing)
          have hst_cone : ∀ A ∈ Δ_st, insert e A ∈ Δ_st := fun A hA => by
            rw [hst_iff] at hA ⊢; simpa using hA
          have hAc_st : Acyclic R (sd Δ_st) := acyclic_sd_of_cone hst_empty hst_cone
          have hsd_union : sd Δ = sd Δ_del ∪ sd Δ_st := by
            ext L
            simp only [Set.mem_union, sd]
            constructor
            · rintro ⟨hp, hmem⟩
              by_cases hall : ∀ A ∈ L, e ∉ A
              · left
                exact ⟨hp, fun A hA => ⟨Finset.mem_filter.mpr ⟨(hmem A hA).1, hall A hA⟩,
                  (hmem A hA).2⟩⟩
              · right
                push Not at hall
                rcases hall with ⟨A₀, hA₀L, heA₀⟩
                refine ⟨hp, fun A hA => ⟨?_, (hmem A hA).2⟩⟩
                have hneL : L ≠ [] := List.ne_nil_of_mem hA₀L
                let M := L.getLast hneL
                have hML : M ∈ L := List.getLast_mem hneL
                have hsub_M : ∀ B ∈ L, B ⊆ M := by
                  intro B hB
                  rw [List.mem_iff_getElem] at hB
                  rcases hB with ⟨i, hi, rfl⟩
                  have hMget : M = L[L.length - 1]'(by have := List.length_pos_of_ne_nil hneL; omega) :=
                    List.getLast_eq_getElem hneL
                  rw [hMget]
                  by_cases hil : i = L.length - 1
                  · subst hil; exact Finset.Subset.refl _
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hp) i (L.length - 1) hi
                      (by omega) (by omega))
                have heM : e ∈ M := hsub_M A₀ hA₀L heA₀
                have hMst : M ∈ Δ_st := (hst_iff M).mpr (by
                  rw [Finset.insert_eq_of_mem heM]; exact (hmem M hML).1)
                exact hst_down M hMst A (hsub_M A hA)
            · rintro (⟨hp, hmem⟩ | ⟨hp, hmem⟩)
              · exact ⟨hp, fun A hA => ⟨(Finset.mem_filter.mp (hmem A hA).1).1, (hmem A hA).2⟩⟩
              · exact ⟨hp, fun A hA => ⟨hst_sub A (hmem A hA).1, (hmem A hA).2⟩⟩
          have hsd_inter : sd Δ_del ∩ sd Δ_st = sd Δ_lk := by
            ext L
            simp only [Set.mem_inter_iff, sd]
            constructor
            · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
              refine ⟨hp, fun A hA => ⟨?_, (h1 A hA).2⟩⟩
              rw [hlk_iff]
              exact ⟨(Finset.mem_filter.mp (h1 A hA).1).2, (hst_iff A).mp (h2 A hA).1⟩
            · rintro ⟨hp, hmem⟩
              refine ⟨⟨hp, fun A hA => ?_⟩, ⟨hp, fun A hA => ?_⟩⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨heA, hins⟩
                exact ⟨Finset.mem_filter.mpr ⟨hdown _ hins A (Finset.subset_insert e A), heA⟩,
                  (hmem A hA).2⟩
              · rcases (hlk_iff A).mp (hmem A hA).1 with ⟨_, hins⟩
                exact ⟨(hst_iff A).mpr hins, (hmem A hA).2⟩
          rw [hsd_union]
          refine acyclic_union_of_acyclic (isSubcomplex_sd Δ_del) (isSubcomplex_sd Δ_st)
            hAc_del hAc_st ?_
          rw [hsd_inter]
          exact hAc_lk
        · have hEq : Δ = Δ_del := by
            ext A
            simp only [Δ_del, Finset.mem_filter]
            refine ⟨fun hA => ⟨hA, fun heA => hsing (hdown A hA {e}
              (Finset.singleton_subset_iff.mpr heA))⟩, fun h => h.1⟩
          rw [hEq]
          exact hAc_del
      · have hl_depth : l.depth < S.card := by
          simp only [BTree.depth] at hdepth; omega
        refine ih l S Δ hl_le hsub hdown hempty (fun A hAS => ?_) hl_depth
        have heA : e ∉ A := fun h => heS (hAS h)
        have hte := heval A hAS
        simpa [BTree.eval, heA] using hte

lemma acyclic_sd_of_btree (t : BTree E) (S : Finset E) (Δ : Finset (Finset E))
    (hsub : ∀ A ∈ Δ, A ⊆ S) (hdown : DownClosed Δ) (hempty : ∅ ∈ Δ)
    (heval : ∀ A : Finset E, A ⊆ S → (t.eval A = true ↔ A ∈ Δ))
    (hdepth : t.depth < S.card) :
    Acyclic R (sd Δ) :=
  acyclic_sd_of_btree_aux t.depth t S Δ (le_refl _) hsub hdown hempty heval hdepth

end NonEvasive

end OMA.Ev6
