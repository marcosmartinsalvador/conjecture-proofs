import conjectures.posa_square_cycle.Link

/-!
A path that replaces a stretch of the cycle, where the last point before the gap or the first one after
it may change places with its neighbour, when it is joined to the whole cycle.
-/

namespace Posa

open Finset Classical

variable {V : Type} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

theorem sqP_swap_head {a b d e : V} {R : List V} (h : SqP G (a :: b :: d :: e :: R)) (ae : G.Adj a e) :
    SqP G (b :: a :: d :: e :: R) := by
  simp only [sqP_cons] at h ⊢
  exact ⟨h.1.symm, h.2.2.1, h.2.1, ae, h.2.2.2.2⟩

theorem sqP_swap_last {a b d e : V} {R : List V} (h : SqP G (R ++ [e, d, b, a])) (ae : G.Adj a e) :
    SqP G (R ++ [e, d, a, b]) := by
  have h1 := sqP_reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at h1
  have h2 := sqP_reverse (sqP_swap_head h1 ae)
  simpa using h2

/-- a square path and an arc close to a square cycle -/
theorem sqCyc_close {A P : List V} {a1 a2 b1 b2 p q q' p' : V} (hA1 : ∃ R, A = a1 :: a2 :: R)
    (hA2 : ∃ R, A = R ++ [b1, b2]) (hP1 : ∃ R, P = p :: q :: R) (hP2 : ∃ R, P = R ++ [q', p'])
    (hA : SqP G A) (hP : SqP G P) (hn : (A ++ P).Nodup) (e1 : G.Adj b1 p) (e2 : G.Adj b2 p)
    (e3 : G.Adj b2 q) (e4 : G.Adj q' a1) (e5 : G.Adj p' a1) (e6 : G.Adj p' a2) : SqCyc G (A ++ P) := by
  obtain ⟨R1, h1⟩ := hA1
  obtain ⟨R2, h2⟩ := hA2
  obtain ⟨R3, h3⟩ := hP1
  obtain ⟨R4, h4⟩ := hP2
  refine ⟨hn, by rw [h1, h3]; simp; omega, ?_⟩
  have ht : (A ++ P).take 2 = [a1, a2] := by rw [h1]; simp
  rw [ht]
  have a12 : G.Adj a1 a2 := by rw [h1] at hA; cases R1 <;> simp at hA <;> tauto
  have k1 : SqP G (P ++ [a1, a2]) := by
    rw [h4] at hP ⊢
    have := sqP_snoc (sqP_snoc (A := R4) hP e4 e5 |> fun g => (by simpa using g : SqP G ((R4 ++ [q']) ++ [p', a1]))) e6 a12
    simpa using this
  have k2 : SqP G (b1 :: b2 :: (P ++ [a1, a2])) := by
    have b12 : G.Adj b1 b2 := by rw [h2] at hA; exact sqP_right R2 hA
    rw [h3] at k1 ⊢
    simp only [List.cons_append, sqP_cons] at k1 ⊢
    exact ⟨b12, e1, e2, e3, k1⟩
  rw [h2] at hA ⊢
  have := sqP_glue R2 b1 b2 (P ++ [a1, a2]) hA k2
  simpa using this

/-- **The link with swaps.** -/
theorem Opt.link_swap (hC : Opt G c f) {p q q' p' : V} {P : List V} (hP : Path G f p q q' p' P)
    {t s : ℕ} (h1 : t + 2 ≤ s) (h2 : s + 6 ≤ t + c) (a1 : G.Adj p (f t)) (a2 : G.Adj p (f (t + 1)))
    (a3 : G.Adj q (f (t + 1)) ∨ G.Adj q (f t) ∧ ∀ i, 0 < i → i < c → G.Adj (f (t + 1)) (f (t + 1 + i)))
    (b1 : G.Adj p' (f s)) (b2 : G.Adj p' (f (s + 1)))
    (b3 : G.Adj q' (f s) ∨ G.Adj q' (f (s + 1)) ∧ ∀ i, 0 < i → i < c → G.Adj (f s) (f (s + i))) :
    P.length + (t + 2) ≤ s := by
  obtain ⟨n, hn⟩ : ∃ n, t + c + 2 = s + (4 + n + 4) := ⟨t + c - 6 - s, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, e = s + (4 + n) := ⟨_, rfl⟩
  have ft : f (e + 2) = f t := by rw [show e + 2 = t + c by omega, hC.per]
  have ft1 : f (e + 3) = f (t + 1) := by rw [show e + 3 = t + 1 + c by omega, hC.per]
  have seg0 : seg f s (4 + n + 4) =
      [f s, f (s + 1), f (s + 2), f (s + 3)] ++ seg f (s + 4) n ++ [f e, f (e + 1), f t, f (t + 1)] := by
    rw [seg_add, seg_add, ← he, ← ft, ← ft1]
    simp [seg, List.range']
  have hsq := sqP_seg hC.adj1 hC.adj2 (4 + n + 4) s
  have hnd := seg_nodup hC.inj (m := 4 + n + 4) (by omega) s
  have hout : ∀ v ∈ seg f s (4 + n + 4), v ∉ P := by
    intro v hv hvP
    obtain ⟨i, -, -, rfl⟩ := mem_seg.1 hv
    exact hP.out _ hvP i rfl
  rw [seg0] at hsq hnd hout
  -- the head
  obtain ⟨x1, x2, X, hX, hXs, hXp, hq'⟩ : ∃ x1 x2, ∃ X : List V, X = [x1, x2, f (s + 2), f (s + 3)] ∧
      SqP G (X ++ seg f (s + 4) n ++ [f e, f (e + 1), f t, f (t + 1)]) ∧
      List.Perm X [f s, f (s + 1), f (s + 2), f (s + 3)] ∧ G.Adj q' x1 ∧ G.Adj p' x1 ∧ G.Adj p' x2 := by
    rcases b3 with b3 | ⟨b3, b4⟩
    · exact ⟨_, _, _, rfl, hsq, List.Perm.refl _, b3, b1, b2⟩
    · refine ⟨f (s + 1), f s, _, rfl, ?_, List.Perm.swap _ _ _, b3, b2, b1⟩
      exact sqP_swap_head (R := seg f (s + 4) n ++ [f e, f (e + 1), f t, f (t + 1)]) (by simpa using hsq)
        (b4 3 (by omega) (by omega)) |> fun g => by simpa using g
  obtain ⟨y1, y2, Y, hY, hYs, hYp, hq⟩ : ∃ y1 y2, ∃ Y : List V, Y = [f e, f (e + 1), y1, y2] ∧
      SqP G (X ++ seg f (s + 4) n ++ Y) ∧
      List.Perm Y [f e, f (e + 1), f t, f (t + 1)] ∧ G.Adj y1 p ∧ G.Adj y2 p ∧ G.Adj y2 q := by
    rcases a3 with a3 | ⟨a3, a4⟩
    · exact ⟨_, _, _, rfl, hXs, List.Perm.refl _, a1.symm, a2.symm, a3.symm⟩
    · refine ⟨f (t + 1), f t, _, rfl, sqP_swap_last hXs ?_, ?_, a2.symm, a1.symm, a3.symm⟩
      · have := a4 (c - 3) (by omega) (by omega)
        rwa [show t + 1 + (c - 3) = e by omega] at this
      · exact ((List.Perm.swap _ _ _).cons _).cons _
  have hperm : List.Perm (X ++ seg f (s + 4) n ++ Y)
      ([f s, f (s + 1), f (s + 2), f (s + 3)] ++ seg f (s + 4) n ++ [f e, f (e + 1), f t, f (t + 1)]) :=
    (hXp.append_right _).append hYp
  have hcyc : SqCyc G (X ++ seg f (s + 4) n ++ Y ++ P) := by
    refine sqCyc_close (a1 := x1) (a2 := x2) (b1 := y1) (b2 := y2) ⟨_, by rw [hX]; simp; rfl⟩
      ⟨X ++ seg f (s + 4) n ++ [f e, f (e + 1)], by rw [hY]; simp⟩ hP.start hP.fin hYs hP.path ?_
      hq.1 hq.2.1 hq.2.2 hq'.1 hq'.2.1 hq'.2.2
    exact List.Nodup.append (hperm.nodup_iff.2 hnd) hP.nodup fun v hv hv' => hout v (hperm.mem_iff.1 hv) hv'
  have := hC.longest _ hcyc
  rw [hX, hY] at this
  simp only [List.length_append, List.length_cons, List.length_nil, seg_length] at this
  omega

end Posa
