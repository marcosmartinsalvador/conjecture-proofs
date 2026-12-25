import conjectures.infinite_chess_undecidable.Whole

/-!
# From the checks to the claim

The start positions of a program differ only in how far one queen is away. So an algorithm for chess would tell which
programs stop.
-/

namespace InfiniteChess
open Relation

/-! ### Boards as lists -/

theorem lookup_map {g : Square → Piece} {s : Square} : ∀ l : List Square,
    (l.map fun q => (q, g q)).lookup s = if s ∈ l then some (g s) else none := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.lookup_cons, ih]
    by_cases h : s = a
    · subst h; simp
    · have h1 : (s == a) = false := by simpa using h
      rw [h1]
      simp [h]

/-- The squares and pieces of a board with finitely many pieces. -/
noncomputable def pieces (F : Board) (hF : {q | F q ≠ none}.Finite) : List (Square × Piece) :=
  hF.toFinset.toList.map fun q => (q, (F q).getD (true, .king))

theorem ofList_pieces {F : Board} {hF : {q | F q ≠ none}.Finite} {p : Square} {v : Piece} :
    ofList ((p, v) :: pieces F hF) = Function.update F p (some v) := by
  funext s
  unfold ofList pieces
  rw [List.lookup_cons, lookup_map]
  by_cases h : s = p
  · subst h; simp
  · have h1 : (s == p) = false := by simpa using h
    rw [h1, Function.update_of_ne h]
    simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    cases h2 : F s <;> simp

theorem mem_pieces {F : Board} {hF : {q | F q ≠ none}.Finite} {q : Square} {v : Piece} :
    (q, v) ∈ pieces F hF ↔ F q = some v := by
  unfold pieces
  simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨q', h1, rfl, rfl⟩
    cases h2 : F q' with
    | none => exact absurd h2 h1
    | some v => rfl
  · intro h; exact ⟨q, by simp [h], rfl, by simp [h]⟩

theorem nodup_pieces {F : Board} {hF : {q | F q ≠ none}.Finite} {p : Square} {v : Piece} (hp : F p = none) :
    (((p, v) :: pieces F hF).map Prod.fst).Nodup := by
  have e : (pieces F hF).map Prod.fst = hF.toFinset.toList := by
    unfold pieces; rw [List.map_map]; exact List.map_id _
  rw [List.map_cons, e, List.nodup_cons]
  exact ⟨by simp [hp], Finset.nodup_toList _⟩

theorem filter_one {l : List (Square × Piece)} (hl : l.Nodup) {P : Square × Piece → Bool} {x : Square × Piece} (hx : x ∈ l)
    (hP : P x = true) (hu : ∀ y ∈ l, P y = true → y = x) : (l.filter P).length = 1 := by
  have h1 : (l.filter P).toFinset = {x} := by
    ext y
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu y h.1 h.2, by rintro rfl; exact ⟨hx, hP⟩⟩
  rw [← List.toFinset_card_of_nodup (hl.filter _), h1, Finset.card_singleton]

/-- A list whose board has one king of each colour, Black's not in check, is a proper position. -/
theorem valid_of {F : Board} {hF : {q | F q ≠ none}.Finite} {p : Square} {v : Piece} (hp : F p = none)
    (hk : ∀ c, ∃ q, ∀ s, Function.update F p (some v) s = some (c, .king) ↔ s = q)
    (hc : ¬ InCheck (Function.update F p (some v)) false) : Valid ((p, v) :: pieces F hF) := by
  have hn := nodup_pieces (hF := hF) (v := v) hp
  have mem : ∀ y : Square × Piece, y ∈ (p, v) :: pieces F hF ↔ Function.update F p (some v) y.1 = some y.2 := by
    rintro ⟨q, u⟩
    rw [List.mem_cons, mem_pieces]
    by_cases h : q = p
    · subst h
      rw [hp, Function.update_self]
      simp [eq_comm]
    · rw [Function.update_of_ne h]; simp [h]
  refine ⟨hn, fun c => ?_, by rw [ofList_pieces]; exact hc⟩
  obtain ⟨q, hq⟩ := hk c
  refine filter_one (List.Nodup.of_map _ hn) (x := (q, (c, .king))) ((mem _).2 ((hq q).2 rfl)) (by simp) ?_
  rintro ⟨s, u⟩ h1 h2
  obtain rfl : u = (c, .king) := by simpa using h2
  rw [(hq s).1 ((mem _).1 h1)]

/-! ### Computability -/

theorem primrec_cast : Primrec fun n : ℕ => (n : ℤ) := by
  refine Primrec.encode_iff.1 ?_
  have : (fun n : ℕ => Encodable.encode (n : ℤ)) = fun n => 2 * n := rfl
  rw [this]
  exact Primrec.nat_mul.comp (Primrec.const 2) .id

theorem primrec_list {f : ℕ → ℕ} (hf : Primrec f) (t a D : ℕ) (v : Piece) (l : List (Square × Piece)) :
    Primrec fun k => ((((t : ℤ), ((a + 2 * D * f k : ℕ) : ℤ)), v) :: l : List (Square × Piece)) := by
  refine Primrec.list_cons.comp (Primrec.pair (Primrec.pair (Primrec.const _) (primrec_cast.comp ?_)) (Primrec.const _)) (Primrec.const _)
  exact Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _) hf)

/-! ### The start positions -/

namespace Blue
variable {B : Blue} {h : ℕ} {R : List Rule}

/-- The start position without the queen that is far up. -/
def rest (B : Blue) (L : List UK) (hm : ℤ) : Board :=
  brd (B.H L) hm ((B.P.mid.k.1, B.P.mid.k.2, 6) :: B.P.mid.l) none (some ((B.C.g.s : ℤ), -(B.r0 L false)))

/-- How far up she is when the counters are 0. -/
def r1 (B : Blue) (L : List UK) : ℕ := 100 * B.w L + (B.C.g.s + B.C.g.t + 1) % 2

theorem r1_eq (B : Blue) (L : List UK) : B.r0 L true = B.r1 L := by unfold r0 r1; push_cast; simp

theorem rest_finite (h : B.Pics L) (hm : ℤ) : {q | B.rest L hm q ≠ none}.Finite := by
  have h1 : {q | B.rest L hm q ≠ none} ⊆ {((B.C.g.s : ℤ), -(B.r0 L false))} ∪
      (((((B.P.mid.k.1, B.P.mid.k.2, 6) :: B.P.mid.l : Dif).map fun d => (((d.1 : ℤ), (d.2.1 : ℤ) + hm) : Square)).toFinset : Set Square) ∪
      (((Finset.Icc (-(B.w L : ℤ)) (B.w L) ×ˢ Finset.Icc (-(B.w L : ℤ)) (B.w L) : Finset Square) : Set Square) ∪ ((B.pawns L).toFinset : Set Square))) := by
    intro q hq
    have hq : B.rest L hm q ≠ none := hq
    unfold rest brd at hq
    split at hq
    · rename_i h1
      left
      rcases h1 with h1 | h1
      · simp at h1
      · exact (Option.some.inj h1).symm
    · right
      split at hq
      · rename_i c hc
        obtain ⟨d, h2, h3, -⟩ := Dif.look_mem hc
        left
        rw [Finset.mem_coe, List.mem_toFinset]
        exact List.mem_map.2 ⟨d, h2, h3.symm⟩
      · right
        rcases (wild h).rest q hq with ⟨h2, h3, h4, h5⟩ | ⟨z, h2, h3⟩ | ⟨z, h2⟩
        · left
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨h2, h3⟩, h4, h5⟩
        · right
          rw [Finset.mem_coe, List.mem_toFinset]
          unfold pawns
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, h2, h3.symm⟩))
        · right
          rw [Finset.mem_coe, List.mem_toFinset]
          unfold pawns
          cases z
          · rw [h2]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [h2]; exact List.mem_cons_self
  refine Set.Finite.subset ?_ h1
  exact (Set.finite_singleton _).union ((Finset.finite_toSet _).union ((Finset.finite_toSet _).union (Finset.finite_toSet _)))

/-- **If all checks are right, then no algorithm tells who wins.** -/
theorem Good.claim (G : B.Good) : Claim := by
  obtain ⟨R, h, f, hR, hh, hf, hf0, hnot⟩ := universal
  rintro ⟨c, hc, hall⟩
  refine hnot ?_
  have hP := G.pics h R
  set tw := towers h R with htw
  set L := units tw with hL
  set hm : ℤ := ((B.ht L (tw false).length : ℕ) : ℤ) with hhm
  have hmid : L[(tw false).length]? = some .mid := units_get.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hS := site hP hmid
  have hF := field hP G.ctx.pos hmid
  let px : ℕ → Square := fun k => ((B.C.g.t : ℤ), ((B.r1 L + 2 * B.C.D * f k : ℕ) : ℤ))
  let bd : ℕ → Board := fun k => Function.update (B.rest L hm) (px k) (some (true, .queen))
  obtain ⟨i, V, hV, hsh, hatt, hin⟩ := G.quiet
  have hW : Win B.C.g (B.kit .mid).E V.x V.y V.ls := (G.unit .mid (by decide)).ok.views i V hV
  -- the free square of the queen
  have hpx : ∀ k, B.rest L hm (px k) = none := by
    intro k
    unfold rest brd
    have h1 : (px k).1 = B.C.g.t := rfl
    have hst := G.st
    rw [ite_eq_right]
    · have h2 : Dif.look hm ((B.P.mid.k.1, B.P.mid.k.2, 6) :: B.P.mid.l) (px k) = none := by
        cases h3 : Dif.look hm ((B.P.mid.k.1, B.P.mid.k.2, 6) :: B.P.mid.l) (px k) with
        | none => rfl
        | some c =>
          exfalso
          obtain ⟨d, h4, h5, -⟩ := Dif.look_mem h3
          have h6 := hsh.2.2.2.1 d h4
          have h7 := hW.lies.2
          have h8 := congrArg Prod.snd h5
          have h9 := hS.len
          have h10 : (px k).2 = ((B.r1 L + 2 * B.C.D * f k : ℕ) : ℤ) := rfl
          rw [h10] at h8
          have h11 : B.r1 L = 100 * B.w L + (B.C.g.s + B.C.g.t + 1) % 2 := rfl
          have h12 : 0 < B.w L := by have := w_eq B L; omega
          simp only at h8
          generalize 2 * B.C.D * f k = u at h8
          omega
      rw [h2]
      exact hS.cols true _
    · rintro (h2 | h2)
      · simp at h2
      · have := congrArg Prod.fst (Option.some.inj h2)
        rw [h1] at this
        simp only at this
        omega
  have hreal : ∀ k, Real (B.H L) B.C.g (B.r0 L) (B.zs L) hm (B.w L) (dist (B.r0 L) B.C.D (f k, 0)) B.P.mid.k B.P.mid.l
      .home .home (bd k) := by
    intro k
    have e1 : dist (B.r0 L) B.C.D (f k, 0) true = ((B.r1 L + 2 * B.C.D * f k : ℕ) : ℤ) := by
      unfold dist; rw [r1_eq]; push_cast; simp
    have e2 : dist (B.r0 L) B.C.D (f k, 0) false = B.r0 L false := by unfold dist; simp
    have free : ∀ (z : Bool) (y : ℤ), (B.w L : ℤ) < y ∨ y < -20 → (Wd (B.H L) B.C.g (B.r0 L) (B.zs L)).Z ((B.C.g.col z : ℤ), y) := by
      intro z y hy
      refine ⟨hS.cols z y, ?_⟩
      rintro (h1 | ⟨x, h1, h2, -⟩)
      · exact hS.hole z (congrArg Prod.fst h1).symm
      · have h3 := hS.zs_le x h1
        simp only at h2
        omega
    have hw : 64 ≤ B.w L := by have := w_eq B L; omega
    refine ⟨some (px k), some ((B.C.g.s : ℤ), -(B.r0 L false)), ?_, ?_, ?_, ?_⟩
    · rw [e1]
      refine ⟨⟨.col true true, rfl, rfl⟩, ?_⟩
      rintro s h1 -
      obtain rfl := Option.some.inj h1
      refine free true _ (Or.inl ?_)
      have h11 : B.r1 L = 100 * B.w L + (B.C.g.s + B.C.g.t + 1) % 2 := rfl
      generalize 2 * B.C.D * f k = u
      omega
    · rw [e2]
      refine ⟨⟨.col false false, rfl, rfl⟩, ?_⟩
      rintro s h1 -
      obtain rfl := Option.some.inj h1
      refine free false _ (Or.inr ?_)
      have := r0_ge B L false
      omega
    · intro s h1 h2
      have h3 := congrArg Prod.fst ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      have : (px k).1 = B.C.g.t := rfl
      have hst := G.st
      rw [this] at h3
      simp only at h3
      omega
    · funext q
      change Function.update _ _ _ q = _
      by_cases h1 : q = px k
      · subst h1; rw [Function.update_self]; unfold brd; rw [ite_eq_left (Or.inl rfl)]
      · rw [Function.update_of_ne h1]
        unfold rest brd
        have h2 : (some (px k) = some q ∨ some ((B.C.g.s : ℤ), -(B.r0 L false)) = some q) ↔
            ((none : Option Square) = some q ∨ some ((B.C.g.s : ℤ), -(B.r0 L false)) = some q) := by
          constructor
          · rintro (h2 | h2)
            · exact absurd (Option.some.inj h2).symm h1
            · exact Or.inr h2
          · rintro (h2 | h2)
            · simp at h2
            · exact Or.inr h2
        rw [if_congr h2 rfl rfl]
  have hrel : ∀ k, ∃ pa pb, Rel (Wd (B.H L) B.C.g (B.r0 L) (B.zs L)) V.ls.raw (corner hm V.x V.y) pa pb
      (B.P.mid.st B.C.g (B.kit .mid).E V.x V.y V.ls) (bd k) pa pb := by
    intro k
    have h1 : Real (B.H L) B.C.g (B.r0 L) (B.zs L) hm (B.w L) (dist (B.r0 L) B.C.D (f k, 0)) B.P.mid.k B.P.mid.l
        B.P.mid.X B.P.mid.Y (bd k) := by rw [G.home.1, G.home.2]; exact hreal k
    obtain ⟨pa, pb, h2⟩ := live_of (by rw [G.home.1]; rfl) (by rw [G.home.2]; rfl) h1
    exact ⟨pa, pb, h2.rel hF (dist_le _ _) hW hsh⟩
  have hquiet : ∀ k, ¬ InCheck (bd k) false := by
    intro k
    obtain ⟨pa, pb, h1⟩ := hrel k
    exact att_sound hW.good h1 hin hatt
  have hvalid : ∀ k, Valid ((px k, (true, .queen)) :: pieces (B.rest L hm) (rest_finite hP hm)) := by
    intro k
    refine valid_of (hpx k) (fun c => ?_) (hquiet k)
    obtain ⟨pa, pb, h1⟩ := hrel k
    cases c with
    | false => exact ⟨_, h1.king⟩
    | true =>
      have h2 := h1.box (hS.hasBox V.x V.y)
      refine ⟨B.C.g.c, fun s => ⟨h2.king s, ?_⟩⟩
      rintro rfl
      have := h2.val (0, 0) (by decide)
      rw [show B.C.g.c + (0, 0) = B.C.g.c from add_zero _] at this
      exact this
  refine ComputablePred.computable_iff.2 ⟨fun k => c ((px k, (true, .queen)) :: pieces (B.rest L hm) (rest_finite hP hm)),
    hc.comp (primrec_list hf _ _ _ _ _).to_comp, ?_⟩
  funext k
  rw [eq_iff_iff, hall _ (hvalid k), ofList_pieces]
  exact (G.wins_iff hh hR (hf0 k) (hreal k) (hquiet k)).symm

end Blue

end InfiniteChess
