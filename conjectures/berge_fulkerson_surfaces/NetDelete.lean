import conjectures.berge_fulkerson_surfaces.NetToCubic

/-!
# Deleting a matching

Deleting an edge merges the labels on its two sides. So a smallest cubic graph `G` without the six matchings
has the property: if `S` is a matching and `G - S` is connected without bridges, then `G - S` has a colouring.
-/

namespace BFS

open Finset Classical

section
variable {D V L : Type} {S : Finset D} {a : D → D} {v : D → V} {lam : D → Sym2 L}

/-- The two labels `j`, `k` become one. -/
noncomputable def mrg (j k : L) : L → L := Function.update id k j

theorem mrg_j (j k : L) : mrg j k j = j := by
  unfold mrg
  by_cases h : j = k
  · subst h; simp
  · rw [Function.update_of_ne h]; rfl

theorem mrg_k (j k : L) : mrg j k k = j := by simp [mrg]

theorem mrg_o {j k l : L} (h : l ≠ k) : mrg j k l = l := by simp [mrg, h]

theorem tri (N : Net S a v lam) {x : V} {p q r : D} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r)
    (hs : star S v x = {p, q, r}) {j k : L} (hp : lam p = s(j, k)) :
    (lam q).map (mrg j k) = (lam r).map (mrg j k) ∧ j ∈ (lam q).map (mrg j k) := by
  obtain ⟨i, j', k', e1, e2, e3⟩ := N.lam3 p q r h1 h2 h3 x hs
  rw [e1] at hp
  rw [e2, e3]
  simp only [Sym2.map_mk, Prod.map_apply]
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [mrg_j, mrg_k]
  · simp [mrg_j, mrg_k]

theorem star_del {p : D} {y : V} (h1 : y ≠ v p) (h2 : y ≠ v (a p)) : star (cS S a p) v y = star S v y := by
  ext d
  simp only [mem_star, mem_cS]
  constructor
  · rintro ⟨⟨_, _, h⟩, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨?_, ?_, h⟩, h'⟩
    · rintro rfl; exact h2 h'.symm
    · rintro rfl; exact h1 h'.symm

theorem star_del1 {p : D} (hne : v p ≠ v (a p)) : star (cS S a p) v (v p) = (star S v (v p)).erase p := by
  ext d
  simp only [mem_star, mem_cS, mem_erase]
  constructor
  · rintro ⟨⟨_, h, h'⟩, h''⟩; exact ⟨h, h', h''⟩
  · rintro ⟨h, h', h''⟩
    refine ⟨⟨?_, h, h'⟩, h''⟩
    rintro rfl; exact hne h''.symm

theorem star_del2 {p : D} (hne : v p ≠ v (a p)) :
    star (cS S a p) v (v (a p)) = (star S v (v (a p))).erase (a p) := by
  ext d
  simp only [mem_star, mem_cS, mem_erase]
  constructor
  · rintro ⟨⟨h, _, h'⟩, h''⟩; exact ⟨h, h', h''⟩
  · rintro ⟨h, h', h''⟩
    refine ⟨⟨h, ?_, h'⟩, h''⟩
    rintro rfl; exact hne h''

theorem erase_tri {x : V} {p : D} (h3 : (star S v x).card = 3) (hp : p ∈ star S v x) :
    ∃ q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ star S v x = {p, q, r} ∧ (star S v x).erase p = {q, r} := by
  have : ((star S v x).erase p).card = 2 := by rw [card_erase_of_mem hp, h3]
  obtain ⟨q, r, hqr, h⟩ := card_eq_two.mp this
  have hq : q ∈ (star S v x).erase p := by rw [h]; simp
  have hr : r ∈ (star S v x).erase p := by rw [h]; simp
  refine ⟨q, r, (ne_of_mem_erase hq).symm, (ne_of_mem_erase hr).symm, hqr, ?_, h⟩
  rw [← h, insert_erase hp]

theorem net_del [Fintype V] [Fintype L] (N : Net S a v lam) {p : D} (hp : p ∈ S)
    (h1 : (star S v (v p)).card = 3) (h2 : (star S v (v (a p))).card = 3) (hne : v p ≠ v (a p)) :
    ∃ lam' : D → Sym2 L, Net (cS S a p) a v lam' ∧
      (used S lam).card ≤ (used (cS S a p) lam').card + 1 ∧
      (cub S v).card = (cub (cS S a p) v).card + 2 := by
  obtain ⟨⟨j, k⟩, hjk⟩ := Quot.exists_rep (lam p)
  have hjk : lam p = s(j, k) := hjk.symm
  have hjk' : lam (a p) = s(j, k) := by rw [N.lama p hp, hjk]
  have hp' := N.mem p hp
  obtain ⟨q, r, u1, u2, u3, u4, u5⟩ := erase_tri h1 (mem_star.mpr ⟨hp, rfl⟩)
  obtain ⟨q', r', w1, w2, w3, w4, w5⟩ := erase_tri h2 (mem_star.mpr ⟨hp', rfl⟩)
  have t1 := tri N u1 u2 u3 u4 hjk
  have t2 := tri N w1 w2 w3 w4 hjk'
  have s1 : star (cS S a p) v (v p) = {q, r} := by rw [star_del1 hne, u5]
  have s2 : star (cS S a p) v (v (a p)) = {q', r'} := by rw [star_del2 hne, w5]
  have hq : q ∈ cS S a p := (mem_star.mp (by rw [s1]; simp : q ∈ star (cS S a p) v (v p))).1
  refine ⟨fun d => (lam d).map (mrg j k), ⟨N.inv, N.ne, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d hd
    rw [mem_cS] at hd ⊢
    refine ⟨fun h => hd.2.1 ?_, fun h => hd.1 ?_, N.mem _ hd.2.2⟩
    · rw [← N.inv d, h, N.inv]
    · rw [← h, N.inv]
  · intro d hd
    by_cases c1 : v d = v p
    · left; rw [c1, s1, card_pair u3]
    · by_cases c2 : v d = v (a p)
      · left; rw [c2, s2, card_pair w3]
      · rw [star_del c1 c2]
        exact N.deg d (mem_cS.mp hd).2.2
  · intro d hd
    show (lam (a d)).map _ = (lam d).map _
    rw [N.lama d (mem_cS.mp hd).2.2]
  · intro d e hde y hy
    show (lam d).map _ = (lam e).map _
    by_cases c1 : y = v p
    · subst c1
      rw [s1] at hy
      have hd : d ∈ ({q, r} : Finset D) := by rw [hy]; simp
      have he : e ∈ ({q, r} : Finset D) := by rw [hy]; simp
      simp only [mem_insert, mem_singleton] at hd he
      rcases hd with rfl | rfl <;> rcases he with rfl | rfl
      · rfl
      · exact t1.1
      · exact t1.1.symm
      · rfl
    · by_cases c2 : y = v (a p)
      · subst c2
        rw [s2] at hy
        have hd : d ∈ ({q', r'} : Finset D) := by rw [hy]; simp
        have he : e ∈ ({q', r'} : Finset D) := by rw [hy]; simp
        simp only [mem_insert, mem_singleton] at hd he
        rcases hd with rfl | rfl <;> rcases he with rfl | rfl
        · rfl
        · exact t2.1
        · exact t2.1.symm
        · rfl
      · rw [star_del c1 c2] at hy
        rw [N.lam2 d e hde y hy]
  · intro d e f h1 h2 h3 y hy
    have hc : (star (cS S a p) v y).card = 3 := by
      rw [hy, card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
    by_cases c1 : y = v p
    · rw [c1, s1, card_pair u3] at hc; omega
    · by_cases c2 : y = v (a p)
      · rw [c2, s2, card_pair w3] at hc; omega
      · rw [star_del c1 c2] at hy
        obtain ⟨i', j', k', e1, e2, e3⟩ := N.lam3 d e f h1 h2 h3 y hy
        exact ⟨mrg j k i', mrg j k j', mrg j k k', by simp [e1], by simp [e2], by simp [e3]⟩
  · have : used S lam ⊆ insert k (used (cS S a p) (fun d => (lam d).map (mrg j k))) := by
      intro l hl
      rw [mem_insert]
      by_cases hk : l = k
      · exact Or.inl hk
      · right
        simp only [used, mem_filter, mem_univ, true_and] at hl ⊢
        obtain ⟨d, hd, h⟩ := hl
        by_cases hd' : d ∈ cS S a p
        · exact ⟨d, hd', Sym2.mem_map.mpr ⟨l, h, mrg_o hk⟩⟩
        · have : lam d = s(j, k) := by
            rw [mem_cS] at hd'
            by_cases e1 : d = p
            · rw [e1, hjk]
            · by_cases e2 : d = a p
              · rw [e2, hjk']
              · exact absurd ⟨e2, e1, hd⟩ hd'
          rw [this, Sym2.mem_iff] at h
          rcases h with rfl | h
          · exact ⟨q, hq, t1.2⟩
          · exact absurd h hk
    exact (card_le_card this).trans (card_insert_le _ _)
  · have e : cub (cS S a p) v = ((cub S v).erase (v p)).erase (v (a p)) := by
      ext y
      simp only [cub, mem_filter, mem_univ, true_and, mem_erase]
      by_cases c1 : y = v p
      · rw [c1, s1, card_pair u3]; simp
      · by_cases c2 : y = v (a p)
        · rw [c2, s2, card_pair w3]; simp
        · rw [star_del c1 c2]; simp [c1, c2]
    have m1 : v p ∈ cub S v := by simp [cub, h1]
    have m2 : v (a p) ∈ (cub S v).erase (v p) := by simp [cub, h2, hne.symm]
    rw [e, card_erase_of_mem m2, card_erase_of_mem m1]
    have := card_pos.mpr ⟨_, m2⟩
    rw [card_erase_of_mem m1] at this
    omega

end

section
variable {V : Type} [Fintype V]

/-- A set of darts that is a matching: with each dart the other end, at each vertex at most one. -/
structure Mat (G : Cubic V) (T : Finset (Dart V)) : Prop where
  mem : ∀ d ∈ T, G.mate d ∈ T
  one : ∀ d ∈ T, ∀ e ∈ T, d.1 = e.1 → d = e

theorem star_full (x : V) : star (univ : Finset (Dart V)) Prod.fst x = {(x, 0), (x, 1), (x, 2)} := by
  ext ⟨y, i⟩
  simp only [mem_star, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro rfl
    fin_cases i <;> simp
  · rintro (h | h | h) <;> exact h.1

theorem star_compl {T : Finset (Dart V)} {x : V} (h : ∀ d ∈ T, d.1 ≠ x) :
    star Tᶜ Prod.fst x = {(x, 0), (x, 1), (x, 2)} := by
  rw [← star_full]
  ext d
  simp only [mem_star, mem_compl, mem_univ, true_and]
  exact ⟨fun h' => h'.2, fun h' => ⟨fun hd => h d hd h', h'⟩⟩

theorem triple_card (x : V) : ({(x, 0), (x, 1), (x, 2)} : Finset (Dart V)).card = 3 := by
  rw [card_insert_of_notMem (by simp), card_pair (by simp)]

/-- The labels on the sides of the edges. -/
def sides {V F : Type} (face : V × Fin 3 → F) (d : Dart V) : Sym2 F :=
  s(face (d.1, d.2 + 1), face (d.1, d.2 + 2))

theorem net_full {G : Cubic V} {F : Type} {face : V × Fin 3 → F}
    (hf : ∀ d, sides face d = sides face (G.mate d)) :
    Net (univ : Finset (Dart V)) G.mate Prod.fst (sides face) where
  inv := G.invol
  ne := G.ne
  mem := fun _ _ => mem_univ _
  deg := fun d _ => Or.inr (by rw [star_full, triple_card])
  lama := fun d _ => (hf d).symm
  lam2 := by
    intro p q hpq x h
    have h1 : (star (univ : Finset (Dart V)) Prod.fst x).card = 2 := by
      rw [h]; convert card_pair hpq
    rw [star_full, triple_card] at h1
    omega
  lam3 := by
    intro p q r h1 h2 h3 x hs
    rw [star_full] at hs
    have hp : p ∈ ({(x, 0), (x, 1), (x, 2)} : Finset (Dart V)) := by rw [hs]; simp
    have hq : q ∈ ({(x, 0), (x, 1), (x, 2)} : Finset (Dart V)) := by rw [hs]; simp
    have hr : r ∈ ({(x, 0), (x, 1), (x, 2)} : Finset (Dart V)) := by rw [hs]; simp
    simp only [mem_insert, mem_singleton] at hp hq hr
    refine ⟨face p, face q, face r, ?_, ?_, ?_⟩ <;>
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact rfl
      | exact Sym2.eq_swap

/-- Deleting a matching from a cubic graph with labelled corners. -/
theorem net_mat {G : Cubic V} {F : Type} [Fintype F] {face : V × Fin 3 → F} (hs : Function.Surjective face)
    (hf : ∀ d, sides face d = sides face (G.mate d)) :
    ∀ (n : ℕ) (T : Finset (Dart V)), T.card = n → Mat G T →
      ∃ lam : Dart V → Sym2 F, Net Tᶜ G.mate Prod.fst lam ∧
        2 * Fintype.card F ≤ 2 * (used Tᶜ lam).card + T.card ∧
        (cub Tᶜ (Prod.fst : Dart V → V)).card + T.card = Fintype.card V := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn M
    rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · refine ⟨sides face, by simpa using net_full hf, ?_, ?_⟩
      · have : used (∅ : Finset (Dart V))ᶜ (sides face) = univ := by
          ext l
          simp only [used, compl_empty, mem_univ, true_and, mem_filter, iff_true]
          obtain ⟨⟨x, i⟩, rfl⟩ := hs l
          exact ⟨(x, i + 1), by simp [sides, show i + 1 + 2 = i by fin_cases i <;> rfl]⟩
        rw [this]
        simp
      · have : cub (∅ : Finset (Dart V))ᶜ (Prod.fst : Dart V → V) = univ := by
          ext x
          simp [cub, star_full, triple_card]
        rw [this]
        simp
    · let T' := (T.erase p).erase (G.mate p)
      have hm : G.mate p ∈ T.erase p := mem_erase.mpr ⟨G.ne p, M.mem p hp⟩
      have hc : T'.card + 2 = T.card := by
        have h1 := card_erase_of_mem hm
        have h2 := card_erase_of_mem hp
        have h3 := card_pos.mpr ⟨_, hm⟩
        simp only [T']
        omega
      have hT' : ∀ d, d ∈ T' ↔ d ≠ G.mate p ∧ d ≠ p ∧ d ∈ T := by intro d; simp [T']
      have M' : Mat G T' := by
        refine ⟨fun d hd => ?_, fun d hd e he h => M.one d ((hT' d).mp hd).2.2 e ((hT' e).mp he).2.2 h⟩
        rw [hT'] at hd ⊢
        refine ⟨fun h => hd.2.1 ?_, fun h => hd.1 ?_, M.mem _ hd.2.2⟩
        · rw [← G.invol d, h, G.invol]
        · rw [← h, G.invol]
      obtain ⟨lam, N, h1, h2⟩ := ih T'.card (by omega) T' rfl M'
      have hpS : p ∈ T'ᶜ := by rw [mem_compl, hT']; simp
      have hne : p.1 ≠ (G.mate p).1 := fun h => G.ne p (M.one _ hp _ (M.mem p hp) h).symm
      have s1 : (star T'ᶜ Prod.fst p.1).card = 3 := by
        rw [star_compl, triple_card]
        intro d hd h
        rw [hT'] at hd
        exact hd.2.1 (M.one d hd.2.2 p hp h)
      have s2 : (star T'ᶜ Prod.fst (G.mate p).1).card = 3 := by
        rw [star_compl, triple_card]
        intro d hd h
        rw [hT'] at hd
        exact hd.1 (M.one d hd.2.2 _ (M.mem p hp) h)
      obtain ⟨lam', N', e1, e2⟩ := net_del N hpS s1 s2 hne
      have hS : cS T'ᶜ G.mate p = Tᶜ := by
        ext d
        rw [mem_cS, mem_compl, mem_compl, hT']
        constructor
        · rintro ⟨g1, g2, g3⟩ h; exact g3 ⟨g1, g2, h⟩
        · intro h
          exact ⟨fun h' => h (h' ▸ M.mem p hp), fun h' => h (h' ▸ hp), fun h' => h h'.2.2⟩
      rw [hS] at N' e1 e2
      exact ⟨lam', N', by omega, by omega⟩

/-- The darts deleted by `S`. -/
def dels (S : V → Option (Fin 3)) : Finset (Dart V) := univ.filter (fun d => S d.1 = some d.2)

theorem mem_dels {S : V → Option (Fin 3)} {d : Dart V} : d ∈ dels S ↔ S d.1 = some d.2 := by simp [dels]

/-- What we need to know about a smallest graph without the six matchings. -/
theorem delBF {G : Cubic V} {c : ℕ} (hF : G.FacesC c) (hsm : Smaller c (Fintype.card V))
    (S : V → Option (Fin 3)) (hS : ∀ d, S d.1 = some d.2 → S (G.mate d).1 = some (G.mate d).2)
    (hne : ∃ x, S x ≠ none)
    (hcon : ∀ X : Finset V, X.Nonempty → X ≠ univ →
      2 ≤ (univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X ∧ S d.1 ≠ some d.2).card) :
    G.DelBF S := by
  obtain ⟨F, _, face, h1, h2, h3⟩ := hF
  have M : Mat G (dels S) := by
    refine ⟨fun d hd => mem_dels.mpr (hS d (mem_dels.mp hd)), fun d hd e he h => ?_⟩
    rw [mem_dels] at hd he
    rw [h, he] at hd
    exact Prod.ext h (Option.some.inj hd).symm
  obtain ⟨lam, N, e1, e2⟩ := net_mat h1 h2 _ (dels S) rfl M
  have hpos : 0 < (dels S).card := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hx
    exact card_pos.mpr ⟨(x, i), mem_dels.mpr hi⟩
  have C : Con (dels S)ᶜ G.mate (Prod.fst : Dart V → V) := by
    intro A ⟨d, _, hd⟩ ⟨e, _, he⟩
    refine le_trans (hcon (univ.filter (fun x => x ∈ A)) ⟨d.1, by simpa using hd⟩
      (fun h => he (by simpa using (eq_univ_iff_forall.mp h) e.1))) (card_le_card ?_)
    intro f hf
    simpa [mem_cut, mem_dels, and_assoc, and_comm, and_left_comm] using hf
  obtain ⟨c', hc⟩ := net_col hsm _ (dels S)ᶜ Prod.fst rfl N C (by omega) (by omega)
  have live : ∀ {d : Dart V}, S d.1 ≠ some d.2 → d ∈ (dels S)ᶜ := fun h => by
    rw [mem_compl, mem_dels]; exact h
  refine ⟨fun d => if S d.1 = some d.2 then ∅ else c' d, ?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h : S d.1 = some d.2
    · simp [h, hS d h]
    · have h' : S (G.mate d).1 ≠ some (G.mate d).2 := fun h' => h (by simpa [G.invol] using hS _ h')
      simp only [h, h', if_false]
      exact hc.sym d (live h)
  · intro d h
    simp only [h, if_false]
    exact hc.two d (live h)
  · intro x hx i j hij
    have hl : ∀ i, S (x, i).1 ≠ some (x, i).2 := by intro i; simp [hx]
    have hs : star (dels S)ᶜ Prod.fst x = {(x, 0), (x, 1), (x, 2)} := by
      apply star_compl
      rintro d hd rfl
      rw [mem_dels, hx] at hd
      exact absurd hd (by simp)
    have := (vok_three (by simp) (by simp) (by simp) (by convert hs) (hc.two _ (live (hl 0))) (hc.two _ (live (hl 1)))
      (hc.two _ (live (hl 2)))).mp (hc.ok x trivial)
    obtain ⟨g1, g2, g3⟩ := this
    simp only [hx, if_false, reduceCtorEq]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact g1 | exact g2 | exact g3 | exact g1.symm | exact g2.symm | exact g3.symm
  · intro x i hx j k hj hk
    by_cases hjk : j = k
    · rw [hjk]
    have hs : star (dels S)ᶜ Prod.fst x = {(x, j), (x, k)} := by
      ext ⟨y, t⟩
      simp only [mem_star, mem_compl, mem_dels, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        rw [hx] at h
        have : t ≠ i := fun h' => h (by rw [h'])
        have : t = j ∨ t = k := by
          omega
        simpa using this
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by rw [hx]; simpa using hj.symm, rfl⟩
        · exact ⟨by rw [hx]; simpa using hk.symm, rfl⟩
    have := (vok_two (p := (x, j)) (q := (x, k)) (fun h => hjk (Prod.ext_iff.mp h).2) (by convert hs)).mp (hc.ok x trivial)
    have h1 : ¬ (some i = some j) := by simpa using hj.symm
    have h2 : ¬ (some i = some k) := by simpa using hk.symm
    simp only [hx, h1, h2, if_false]
    exact this

end

end BFS
