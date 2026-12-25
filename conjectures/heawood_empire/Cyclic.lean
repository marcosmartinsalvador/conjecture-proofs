import conjectures.heawood_empire.Darts

/-!
# Maps that look the same from every empire

The directed borders are pairs of an empire `x : ZMod n` and one of finitely many sides `s`.  Side
`s` of a triangle runs from `x` to `x + c s`, and `nx` and `g` say what comes next in the triangle
and on the other side, the same for every `x`.
-/

open Function

namespace HeawoodEmpire

structure Cyc (n : ℕ) (S : Type) where
  c : S → ZMod n
  nx : S → S
  nx3 : ∀ s, nx (nx (nx s)) = s
  nx_ne : ∀ s, nx s ≠ s
  sum : ∀ s, c s + c (nx s) + c (nx (nx s)) = 0
  g : S → S
  g_g : ∀ s, g (g s) = s
  tw : S → Bool
  tw_g : ∀ s, tw (g s) = tw s
  c_g0 : ∀ s, tw s = false → c (g s) = -c s
  c_g1 : ∀ s, tw s = true → c (g s) = c s
  g_ne : ∀ s, g s = s → tw s = false ∧ c s ≠ 0
  root : S
  /-- the place of the start of a side in its triangle -/
  pos : S → ZMod n
  pos_nx : ∀ s, pos (nx s) = pos s + c s

namespace Cyc
variable {n : ℕ} {S : Type} (E : Cyc n S)

/-- the shift when stepping over a side -/
def sh (s : S) : ZMod n := if E.tw s then 0 else E.c s

theorem sh_g (s : S) : E.sh (E.g s) = - E.sh s := by
  rcases h : E.tw s <;> simp [sh, E.tw_g, h, E.c_g0]

/-- One side of the group of a triangle, moved to the place of the triangle. -/
def Joined (w : S → Bool) (F : ZMod n × S → Bool) : Prop :=
  (∀ x s, F (x + E.c s, E.nx s) = F (x, s)) ∧ ∀ x s, F (x + E.sh s, E.g s) = xor (w s) (F (x, s))

def toDarts (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root)) :
    Darts (ZMod n × S) where
  nxt := fun d => (d.1 + E.c d.2, E.nx d.2)
  nxt3 := fun ⟨x, s⟩ => by
    simp only [E.nx3, Prod.mk.injEq, and_true]
    linear_combination E.sum s
  nxt_ne := fun ⟨x, s⟩ h => E.nx_ne s (congrArg Prod.snd h)
  rev := fun d => (d.1 + E.sh d.2, E.g d.2)
  rev_rev := fun ⟨x, s⟩ => by simp [E.sh_g, E.g_g]
  rev_ne := fun ⟨x, s⟩ h => by
    obtain ⟨h1, h2⟩ := E.g_ne s (congrArg Prod.snd h)
    have h3 := congrArg Prod.fst h
    simp [sh, h1] at h3
    exact h2 h3
  tw := fun d => E.tw d.2
  tw_rev := fun d => E.tw_g d.2
  root := (0, E.root)
  conn := by
    classical
    intro G h1 h2 d
    have := hconn (fun d => decide (G d)) ⟨fun x s => ?_, fun x s => ?_⟩ d
    · simpa using this
    · have := h1 (x, s); simp only at this; simp only [this]
    · have := h2 (x, s); simp only at this; simp only [this, Bool.false_xor]

/-- The three new joins of the star round the triangle of side `s` at `0`. -/
def jA (s : S) : Fin 3 → ZMod n := ![-E.c (E.nx (E.nx s)), 0, E.c s]
def jB (s : S) : Fin 3 → ZMod n :=
  ![E.sh s - E.c (E.nx (E.nx (E.g s))),
    E.c s + E.sh (E.nx s) - E.c (E.nx (E.nx (E.g (E.nx s)))),
    -E.c (E.nx (E.nx s)) + E.sh (E.nx (E.nx s)) - E.c (E.nx (E.nx (E.g (E.nx (E.nx s)))))]

theorem c2 (s : S) : E.c s + E.c (E.nx s) = -E.c (E.nx (E.nx s)) := by
  linear_combination E.sum s

/-- The sides at which the four triangles of a star are entered. -/
def four (s : S) : List S := [s, E.g s, E.g (E.nx (E.nx s)), E.g (E.nx s)]

/-- From the data of one empire to a map. -/
theorem possible [NeZero n] [Fintype S] {m : ℕ} {K : Type} (k : S → K) (hk : ∀ s, k (E.nx s) = k s)
    (hconn : ∀ F, E.Joined (fun _ => false) F → ∀ d, F d = F (0, E.root))
    (κ : S → Fin m)
    (hv0 : ∀ s, E.tw s = false → κ (E.g s) = κ (E.nx s))
    (hv1 : ∀ s, E.tw s = true → κ (E.g s) = κ s)
    (hv2 : ∀ s, E.tw s = true → κ (E.nx (E.g s)) = κ (E.nx s))
    (hsur : Surjective κ)
    (hsep : ∀ G : S → Prop, (∀ s, E.tw s = false → G (E.g s) = G (E.nx s)) →
      (∀ s, E.tw s = true → G (E.g s) = G s) →
      (∀ s, E.tw s = true → G (E.nx (E.g s)) = G (E.nx s)) → ∀ s s', κ s = κ s' → G s = G s')
    (L : List (ZMod n × S))
    (h1 : ∀ a ∈ L, ((E.four a.2).map k).Nodup)
    (h2 : L.Pairwise fun a b => a.2 = b.2 ∧ a.1 ≠ b.1 ∨
      ∀ x ∈ E.four a.2, ∀ y ∈ E.four b.2, k x ≠ k y)
    (h3 : L ≠ [] ∨ ∀ F, ¬ E.Joined E.tw F)
    (h4 : ∀ x : ZMod n, x ≠ 0 → (∃ s, E.c s = x) ∨ (∃ s, E.c s = -x) ∨
      (∀ y, ∃ a ∈ L, ∃ i, (a.1 + E.jA a.2 i = y ∧ a.1 + E.jB a.2 i = y + x) ∨
        (a.1 + E.jB a.2 i = y ∧ a.1 + E.jA a.2 i = y + x))) :
    ∃ χ : ℤ, 12 * χ = 12 * (m * n) - (2 * (n * Fintype.card S) + 12 * L.length) ∧
      Possible false χ m n := by
  classical
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).symm.toEquiv
  let D := E.toDarts hconn
  let τ : ZMod n × S → ZMod n × K := fun d => (d.1 - E.pos d.2, k d.2)
  have hτ : ∀ d, τ (D.nxt d) = τ d := fun ⟨x, s⟩ => by
    simp only [τ, D, toDarts, hk, E.pos_nx]; congr 1; ring
  -- the four triangles of a star
  have hfour : ∀ a : ZMod n × S, ∃ p : Fin 4 → ZMod n,
      [a, D.rev a, D.rev (D.nxt (D.nxt a)), D.rev (D.nxt a)] =
        List.ofFn (fun i => (a.1 + p i, (E.four a.2).get i)) ∧
      ∀ b : ZMod n × S, b.2 = a.2 →
        [b, D.rev b, D.rev (D.nxt (D.nxt b)), D.rev (D.nxt b)] =
        List.ofFn (fun i => (b.1 + p i, (E.four a.2).get i)) := by
    intro a
    refine ⟨![0, E.sh a.2, E.c a.2 + E.c (E.nx a.2) + E.sh (E.nx (E.nx a.2)),
      E.c a.2 + E.sh (E.nx a.2)], ?_, ?_⟩
    · simp [D, toDarts, four, List.ofFn_succ, add_assoc]
    · rintro ⟨x, s⟩ rfl
      simp [D, toDarts, four, List.ofFn_succ, add_assoc]
  have hc := D.possible τ hτ (n := n) (m := m) (fun d => (e d.1, κ d.2))
    (fun ⟨x, s⟩ h => ?_) (fun ⟨x, s⟩ h => ?_) (fun ⟨x, s⟩ h => ?_) ?_ ?_ L ?_ ?_ ?_ ?_
  · obtain ⟨χ, h, h'⟩ := hc
    refine ⟨χ, ?_, h'⟩
    rw [h, Fintype.card_prod, ZMod.card]; push_cast; ring
  · replace h : E.tw s = false := h
    simp only [D, toDarts, hv0 s h, sh, h]; simp
  · replace h : E.tw s = true := h
    simp only [D, toDarts, hv1 s h, sh, h]; simp
  · replace h : E.tw s = true := h
    simp only [D, toDarts, hv2 s h, sh, h, E.c_g1 s h]; simp
  · rintro ⟨i, j⟩
    obtain ⟨s, hs⟩ := hsur j
    exact ⟨(e.symm i, s), by simp [hs]⟩
  · intro G g0 g1 g2 ⟨x, s⟩ ⟨x', s'⟩ h
    simp only [Prod.mk.injEq, e.injective.eq_iff] at h
    obtain ⟨rfl, h⟩ := h
    refine hsep (fun s => G (x, s)) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) s s' h
    · have := g0 (x - E.c s, s) hs
      simpa [D, toDarts, sh, hs] using this
    · have := g1 (x, s) hs
      simpa [D, toDarts, sh, hs] using this
    · have := g2 (x - E.c s, s) hs
      simpa [D, toDarts, sh, hs, E.c_g1 s hs] using this
  · intro a ha
    obtain ⟨p, hp, -⟩ := hfour a
    rw [hp]
    have := h1 a ha
    refine List.Nodup.of_map Prod.snd ?_
    rw [List.map_map]
    convert this using 1
    simp [List.ofFn_succ, four, τ]
  · refine h2.imp_of_mem fun {a b} ha hb h => ?_
    rcases h with ⟨h, h'⟩ | h
    · obtain ⟨p, hp, hp'⟩ := hfour a
      rw [hp, hp' b h.symm]
      intro x hx y hy
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      intro hxy
      simp only [τ, Prod.mk.injEq] at hxy
      have hij : i = j := by
        have h5 := h1 a ha
        have h6 := List.nodup_iff_injective_get.1 h5
          (a₁ := i.cast (by simp [four])) (a₂ := j.cast (by simp [four])) (by
            simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]; exact hxy.2)
        simpa [Fin.ext_iff] using h6
      subst hij
      apply h'
      linear_combination hxy.1
    · obtain ⟨p, hp, -⟩ := hfour a
      obtain ⟨p', hp', -⟩ := hfour b
      rw [hp, hp']
      intro x hx y hy
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      intro hxy
      exact h _ (List.get_mem _ _) _ (List.get_mem _ _) (congrArg Prod.snd hxy)
  · refine h3.imp id fun h ⟨F, f1, f2⟩ => h F ⟨fun x s => f1 (x, s), fun x s => f2 (x, s)⟩
  · intro i j hij
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    have hxy : y - x ≠ 0 := fun h => hij (by rw [sub_eq_zero.1 h])
    simp only [e.injective.eq_iff]
    rcases h4 (y - x) hxy with ⟨s, hs⟩ | ⟨s, hs⟩ | h
    · exact .inl ⟨(x, s), rfl, by simp [D, toDarts, hs]⟩
    · exact .inr (.inl ⟨(y, s), rfl, by simp [D, toDarts, hs]⟩)
    · obtain ⟨⟨z, s⟩, ha, i, h⟩ := h x
      refine .inr (.inr ⟨(z, s), ha, ?_⟩)
      rw [add_sub_cancel] at h
      have a0 : (D.nxt (D.nxt (z, s))).1 = z + E.jA s 0 := by
        simp only [D, toDarts, jA, Matrix.cons_val_zero]; linear_combination E.c2 s
      have a1 : (D.nxt (D.nxt (D.nxt (z, s)))).1 = z + E.jA s 1 := by
        rw [D.nxt3]; simp [jA]
      have a2 : (D.nxt (D.nxt (D.nxt (D.nxt (z, s))))).1 = z + E.jA s 2 := by
        rw [D.nxt3]; simp [jA, D, toDarts]
      have b0 : (D.nxt (D.nxt (D.rev (z, s)))).1 = z + E.jB s 0 := by
        simp only [D, toDarts, jB, Matrix.cons_val_zero]; linear_combination E.c2 (E.g s)
      have b1 : (D.nxt (D.nxt (D.rev (D.nxt (z, s))))).1 = z + E.jB s 1 := by
        simp only [D, toDarts, jB, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination E.c2 (E.g (E.nx s))
      have b2 : (D.nxt (D.nxt (D.rev (D.nxt (D.nxt (z, s)))))).1 = z + E.jB s 2 := by
        simp only [D, toDarts, jB, Matrix.cons_val]
        linear_combination E.c2 (E.g (E.nx (E.nx s))) + E.c2 s
      fin_cases i
      · refine ⟨(z, s), by simp, ?_⟩
        rw [a0, b0]; tauto
      · refine ⟨D.nxt (z, s), by simp, ?_⟩
        rw [a1, b1]; tauto
      · refine ⟨D.nxt (D.nxt (z, s)), by simp, ?_⟩
        rw [a2, b2]; tauto

end Cyc
end HeawoodEmpire
