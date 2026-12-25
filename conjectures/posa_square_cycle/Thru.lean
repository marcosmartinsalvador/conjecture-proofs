import conjectures.posa_square_cycle.Ring
import conjectures.posa_square_cycle.Side

/-!
**Paths through dense sets**, in the setting `Side`: `E` and `E'` are square paths in `H`, `S` is a
dense set of other points of `H`; then `E`, most of `S`, and `E'` backwards form one square path.
-/

namespace Posa

open Finset Classical

/-- a square cycle on all points of a dense set -/
theorem ring_on {V : Type} [Fintype V] {G : SimpleGraph V} (S : Finset V) (IH : Span #S)
    (hS : ∀ s ∈ S, 3 * mu G S s + 3 ≤ #S) (h0 : 1 ≤ #S) : ∃ g, CycF G #S g ∧ (∀ t, g t ∈ S) ∧
      ∀ v ∈ S, ∃ t < #S, g t = v := by
  obtain ⟨g, hg⟩ := IH S (G.comap Subtype.val) (by simp) (by
    intro v
    have h1 := hS v.1 v.2
    have h2 := Ctx.mu_split (G := G) v.2
    have h3 : #{y : S | (G.comap Subtype.val).Adj v y} = #{y ∈ S | G.Adj v.1 y} := by
      rw [card_filter, card_filter, ← sum_coe_sort S]; rfl
    have h4 : 2 * #S ≤ 3 * #{y : S | (G.comap Subtype.val).Adj v y} := by rw [h3]; omega
    convert h4)
  have hC : CycF G #S (fun t => (g t).1) := ⟨hg.three, fun t => by simp only [hg.per],
    fun s t h1 h2 h => hg.inj s t h1 h2 (Subtype.ext h), fun t => hg.adj1 t, fun t => hg.adj2 t⟩
  refine ⟨_, hC, fun t => (g t).2, fun v hv => ?_⟩
  obtain ⟨t, ht⟩ := hg.surj (by simp) ⟨v, hv⟩
  exact ⟨t % #S, Nat.mod_lt _ (by omega), by simp only [hg.mod, ht]⟩

theorem ring_misses {V : Type} {G : SimpleGraph V} {S : Finset V} {g : ℕ → V} (hg : CycF G #S g)
    (h1 : ∀ t, g t ∈ S) (h2 : ∀ v ∈ S, ∃ t < #S, g t = v) {x : V} (hx : x ∉ S) :
    ∑ i ∈ Ico 0 #S, (if G.Adj x (g i) then 0 else 1) = mu G S x :=
  mu_sum (fun i j h3 h4 => hg.inj i j h3 (by omega))
    (fun v => ⟨h2 v, by rintro ⟨i, -, rfl⟩; exact h1 i⟩) hx

/-- `S` is dense enough for a path that uses `e` of its points, when the ends miss `s` and `s'`. -/
def Good {V : Type} (G : SimpleGraph V) (S : Finset V) (s s' e : ℕ) : Prop :=
  ((∀ v ∈ S, 3 * mu G S v + 3 ≤ #S) ∧ s < #S ∧ s' < #S ∧ s + s' + 3 ≤ 2 * #S ∧ e ≤ #S ∧
    e + s + s' + 1 ≤ 2 * #S) ∨
  ((∀ v ∈ S, 3 * mu G S v + 2 ≤ #S) ∧ s + 2 ≤ #S ∧ s' + 2 ≤ #S ∧ 2 * e + s + s' ≤ 2 * #S + 1)

theorem through {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (IH : ∀ m, 3 ≤ m → m ≤ #S + 1 → Span m) {A B : List V} {a1 a2 b2 b1 : V}
    (hA : SqP G (A ++ [a1, a2])) (hB : SqP G (b2 :: b1 :: B))
    (hn : (A ++ [a1, a2] ++ (b2 :: b1 :: B)).Nodup) (hout : ∀ v ∈ A ++ [a1, a2] ++ (b2 :: b1 :: B), v ∉ S)
    {s s' e : ℕ} (hs : mu G S a1 + 2 * mu G S a2 ≤ s) (hs' : mu G S b1 + 2 * mu G S b2 ≤ s')
    (h : Good G S s s' e) :
    ∃ M : List V, (∀ v ∈ M, v ∈ S) ∧ e ≤ M.length ∧ 2 ≤ M.length ∧
      SqP G (A ++ [a1, a2] ++ (M ++ b2 :: b1 :: B)) ∧ (A ++ [a1, a2] ++ (M ++ b2 :: b1 :: B)).Nodup := by
  have o1 := hout a1 (by simp)
  have o2 := hout a2 (by simp)
  have o3 := hout b2 (by simp)
  have o4 := hout b1 (by simp)
  have nod : ∀ M : List V, M.Nodup → (∀ v ∈ M, v ∈ S) →
      (A ++ [a1, a2] ++ (M ++ b2 :: b1 :: B)).Nodup := by
    intro M h1 h2
    have h3 : (M ++ (A ++ [a1, a2] ++ (b2 :: b1 :: B))).Nodup :=
      List.Nodup.append h1 hn fun v hv hv' => hout v hv' (h2 v hv)
    refine (List.Perm.nodup_iff ?_).1 h3
    exact List.perm_append_comm_assoc M _ _
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨v, hv⟩ := card_pos.1 (show 0 < #S by omega)
    have hv3 := h1 v hv
    obtain ⟨g, g1, g2, g3⟩ := ring_on S (IH _ (by omega) (by omega)) h1 (by omega)
    have ms := fun x hx => ring_misses g1 g2 g3 (x := x) hx
    simp only [← range_eq_Ico] at ms
    obtain ⟨i, m, m1, m2, m3, m4⟩ := ring_path g1 hA hB (s := s) (s' := s')
      (by simp only [miss, sum_add_distrib, ← mul_sum, ms _ o1, ms _ o2]; exact hs)
      (by simp only [miss, sum_add_distrib, ← mul_sum, ms _ o3, ms _ o4]; exact hs') h2 h3 h4
    have m5 : ∀ v ∈ seg g i m, v ∈ S := fun v hv => by
      obtain ⟨j, -, -, rfl⟩ := mem_seg.1 hv; exact g2 j
    exact ⟨_, m5, by rw [seg_length]; omega, by rw [seg_length]; omega, m4,
      nod _ (seg_nodup g1.inj m1 _) m5⟩
  · obtain ⟨l, l1, l2, l3⟩ := path_of_span S (by omega) (IH _ (by omega) (by omega)) h1
    have hlen : l.length = #S := by
      rw [← List.toFinset_card_of_nodup l2]; congr 1; ext v; simp [l3]
    obtain ⟨P, p1, p2, p3, p4⟩ := sqP_fun l1 l2 (by intro h0; rw [h0] at hlen; simp at hlen; omega)
    rw [hlen] at p1 p2 p3 p4
    have p5 : ∀ v, v ∈ S ↔ ∃ i < #S, P i = v := fun v => by rw [← l3, p4]
    have ms := fun x hx => mu_sum (G := G) (x := x) p3 p5 hx
    obtain ⟨i, m, M, m1, m2, m3, m4, m5⟩ := line_path p1 p2 hA hB (s := s) (s' := s')
      (by simp only [miss, sum_add_distrib, ← mul_sum, ms _ o1, ms _ o2]; exact hs)
      (by simp only [miss, sum_add_distrib, ← mul_sum, ms _ o3, ms _ o4]; exact hs') h2 h3
    have n1 : (seg P i m).Nodup := by
      rw [seg]
      refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
      intro s hs t ht hst
      simp only [List.mem_range'_1] at hs ht
      rcases lt_trichotomy s t with h | h | h
      · exact absurd hst (p3 s t h (by omega))
      · exact h
      · exact absurd hst.symm (p3 t s h (by omega))
    have n2 : ∀ v ∈ seg P i m, v ∈ S := fun v hv => by
      obtain ⟨j, -, h8, rfl⟩ := mem_seg.1 hv; exact (p5 _).2 ⟨j, by omega, rfl⟩
    have n3 : M.length = m ∧ M.Nodup ∧ ∀ v ∈ M, v ∈ S := by
      rcases m4 with rfl | rfl
      · exact ⟨by simp, n1, n2⟩
      · exact ⟨by simp, List.nodup_reverse.2 n1, fun v hv => n2 v (List.mem_reverse.1 hv)⟩
    exact ⟨M, n3.2.2, by rw [n3.1]; omega, by rw [n3.1]; omega, m5, nod _ n3.2.1 n3.2.2⟩

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

/-- An end of a path in `H`: a square path that starts `p, q`, and its last two points miss at most
`s` points of `S`, the last one counted twice. -/
structure End (G : SimpleGraph V) (H S : Finset V) (p q : V) (s : ℕ) (E : List V) : Prop where
  start : ∃ M, E = p :: q :: M
  fin : ∃ A a1 a2, E = A ++ [a1, a2] ∧ mu G S a1 + 2 * mu G S a2 ≤ s
  path : SqP G E
  nodup : E.Nodup
  mem : ∀ v ∈ E, v ∈ H ∧ v ∉ S

theorem path_ends (h : Side G k u c f H) {S : Finset V} (hS : S ⊆ H) {p q p' q' : V} {s s' e : ℕ}
    {E E' : List V} (hE : End G H S p q s E) (hE' : End G H S p' q' s' E')
    (hd : ∀ v ∈ E, v ∉ E') (hg : Good G S s s' e) :
    ∃ P, Path G f p q q' p' P ∧ e + E.length + E'.length ≤ P.length ∧
      ∀ v ∈ P, v ∈ S ∨ v ∈ E ∨ v ∈ E' := by
  obtain ⟨⟨M1, st⟩, ⟨A, a1, a2, hA, hs⟩, sq, nd, mE⟩ := hE
  obtain ⟨⟨M1', st'⟩, ⟨A', b1, b2, hA', hs'⟩, sq', nd', mE'⟩ := hE'
  have hr : E'.reverse = b2 :: b1 :: A'.reverse := by rw [hA']; simp
  have hSc := card_le_card hS
  have hH := h.card
  have hc3 := h.opt.three
  have hsq := sqP_reverse sq'
  rw [hr] at hsq
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := through (fun m h1 h2 => h.span m h1 (by omega))
    (A := A) (a1 := a1) (a2 := a2) (by rw [← hA]; exact sq) hsq
    (by
      rw [← hA, ← hr]
      exact List.Nodup.append nd (List.nodup_reverse.2 nd') fun v hv hv' =>
        hd v hv (List.mem_reverse.1 hv'))
    (by
      rw [← hA, ← hr]
      intro v hv
      rcases List.mem_append.1 hv with hv | hv
      · exact (mE v hv).2
      · exact (mE' v (List.mem_reverse.1 hv)).2) hs hs' hg
  rw [← hA, ← hr] at m4 m5
  have mem : ∀ v ∈ E ++ (M ++ E'.reverse), v ∈ S ∨ v ∈ E ∨ v ∈ E' := by
    intro v hv
    simp only [List.mem_append, List.mem_reverse] at hv
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inl (m1 v hv)
    · exact Or.inr (Or.inr hv)
  refine ⟨E ++ (M ++ E'.reverse), ⟨⟨M1 ++ (M ++ E'.reverse), by rw [st]; rfl⟩,
    ⟨E ++ (M ++ M1'.reverse), by rw [st']; simp⟩, m5, fun v hv => ?_, m4⟩, by simp; omega, mem⟩
  rcases mem v hv with h1 | h1 | h1
  · exact h.out (hS h1)
  · exact h.out (mE v h1).1
  · exact h.out (mE' v h1).1

end Side

end Posa
