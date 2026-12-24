import conjectures.winter_cycles_six.Swap
import conjectures.winter_cycles_six.Sym

/-!
# From two cycles in a graph to the chord model

The common vertices cut each cycle into arcs: the chords. Their lengths give `x`, and every
dart sequence of the chord model becomes a walk in the graph.
-/

namespace WinterSix

open SimpleGraph

/-! ## Going round a cycle -/

section Cyc

variable {V : Type} {G : SimpleGraph V} {a : V}

/-- The vertex at position `i` of a closed walk, going round and round. -/
def cyc (C : G.Walk a a) (i : ℕ) : V := C.getVert (i % C.length)

theorem mk_getVert_mem_edges {u v : V} (w : G.Walk u v) {i : ℕ} (hi : i < w.length) :
    s(w.getVert i, w.getVert (i + 1)) ∈ w.edges := by
  induction w generalizing i with
  | nil => cases hi
  | cons hxy p ih =>
    cases i with
    | zero => simp [Walk.getVert, Walk.edges_cons]
    | succ i =>
      simp only [Walk.edges_cons, List.mem_cons, Walk.getVert_cons_succ]
      right; exact ih (by simp at hi; omega)

theorem succ_mod_of_lt {i L : ℕ} (h : i % L + 1 < L) : (i + 1) % L = i % L + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt h]

theorem succ_mod_of_eq {i L : ℕ} (hL : 0 < L) (h : i % L + 1 = L) : (i + 1) % L = 0 := by
  rcases L with _ | L
  · omega
  rw [Nat.add_mod]
  rcases L with _ | L
  · simp [Nat.mod_one]
  rw [Nat.mod_eq_of_lt (show 1 < L + 2 by omega), h, Nat.mod_self]

variable (C : G.Walk a a) (hC : C.IsCycle)
include hC

theorem cyc_adj (i : ℕ) : G.Adj (cyc C i) (cyc C (i + 1)) := by
  have hL := hC.three_le_length
  have h1 := Nat.mod_lt i (show 0 < C.length by omega)
  unfold cyc
  by_cases h : i % C.length + 1 < C.length
  · rw [succ_mod_of_lt h]; exact C.adj_getVert_succ (by omega)
  · rw [succ_mod_of_eq (by omega) (by omega)]
    have := C.adj_getVert_succ (i := i % C.length) (by omega)
    rw [show i % C.length + 1 = C.length by omega, Walk.getVert_length] at this
    rwa [Walk.getVert_zero]

theorem cyc_edge (i : ℕ) : s(cyc C i, cyc C (i + 1)) ∈ C.edges := by
  have hL := hC.three_le_length
  have h1 := Nat.mod_lt i (show 0 < C.length by omega)
  unfold cyc
  by_cases h : i % C.length + 1 < C.length
  · rw [succ_mod_of_lt h]; exact mk_getVert_mem_edges C (by omega)
  · rw [succ_mod_of_eq (by omega) (by omega)]
    have := mk_getVert_mem_edges C (i := i % C.length) (by omega)
    rw [show i % C.length + 1 = C.length by omega, Walk.getVert_length] at this
    rwa [Walk.getVert_zero]

theorem cyc_inj {i j : ℕ} (h : cyc C i = cyc C j) : i % C.length = j % C.length := by
  have hL := hC.three_le_length
  have h1 := Nat.mod_lt i (show 0 < C.length by omega)
  have h2 := Nat.mod_lt j (show 0 < C.length by omega)
  exact hC.getVert_injOn' (show i % C.length ≤ C.length - 1 by omega)
    (show j % C.length ≤ C.length - 1 by omega) h

omit hC in
theorem cyc_mem (i : ℕ) : cyc C i ∈ C.support := C.getVert_mem_support _

theorem cyc_surj {v : V} (hv : v ∈ C.support) : ∃ i < C.length, cyc C i = v := by
  have hL := hC.three_le_length
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rcases Nat.lt_or_ge n C.length with h | h
  · exact ⟨n, h, by simp [cyc, Nat.mod_eq_of_lt h, hn]⟩
  · refine ⟨0, by omega, ?_⟩
    simp only [cyc, Nat.zero_mod, Walk.getVert_zero]
    rw [← hn, show n = C.length by omega, Walk.getVert_length]

end Cyc

/-! ## A cycle seen from a starting position `r` -/

section Rot

variable {V : Type} {G : SimpleGraph V} {a : V} (C : G.Walk a a) (r : ℕ)

/-- Position `i` counted from position `r`. -/
def rot (i : ℕ) : V := cyc C (r + i)

variable (hC : C.IsCycle) (hr : r < C.length)
include hC

theorem rot_adj (i : ℕ) : G.Adj (rot C r i) (rot C r (i + 1)) := by
  have := cyc_adj C hC (r + i); simpa [rot, Nat.add_assoc] using this

theorem rot_edge (i : ℕ) : s(rot C r i, rot C r (i + 1)) ∈ C.edges := by
  have := cyc_edge C hC (r + i); simpa [rot, Nat.add_assoc] using this

theorem rot_eq {i j : ℕ} (hi : i ≤ C.length) (hj : j ≤ C.length) (h : rot C r i = rot C r j) :
    i = j ∨ (i = 0 ∧ j = C.length) ∨ (i = C.length ∧ j = 0) := by
  have hL := hC.three_le_length
  have h1 := cyc_inj C hC h
  have h2 : i % C.length = j % C.length := Nat.ModEq.add_left_cancel' r h1
  rcases Nat.lt_or_ge i C.length with hi' | hi' <;> rcases Nat.lt_or_ge j C.length with hj' | hj'
  · left; rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h2
  · rw [Nat.mod_eq_of_lt hi', show j = C.length by omega, Nat.mod_self] at h2
    right; left; omega
  · rw [Nat.mod_eq_of_lt hj', show i = C.length by omega, Nat.mod_self] at h2
    right; right; omega
  · left; omega

omit hC in
theorem rot_len : rot C r C.length = rot C r 0 := by
  simp [rot, cyc, Nat.add_mod_right]

include hr in
theorem rot_surj {v : V} (hv : v ∈ C.support) : ∃ i < C.length, rot C r i = v := by
  obtain ⟨j, hj, rfl⟩ := cyc_surj C hC hv
  by_cases hrj : r ≤ j
  · exact ⟨j - r, by omega, by simp [rot, show r + (j - r) = j by omega]⟩
  · refine ⟨j + C.length - r, by omega, ?_⟩
    simp only [rot, cyc]
    rw [show r + (j + C.length - r) = j + C.length by omega, Nat.add_mod_right]

omit hC in
theorem rot_mem (i : ℕ) : rot C r i ∈ C.support := cyc_mem C _

end Rot

/-! ## Positions of the common vertices -/

section Pos

variable {V : Type} (f : ℕ → V) (L : ℕ) (W : Set V)

open Classical in
/-- Positions `0 ≤ i < L` whose vertex is in `W`. -/
noncomputable def posF : Finset ℕ := (Finset.range L).filter (fun i => f i ∈ W)

/-- The `e`-th of them, and `L` after the last. -/
noncomputable def pos (e : ℕ) : ℕ :=
  if h : e < (posF f L W).card then (posF f L W).orderEmbOfFin rfl ⟨e, h⟩ else L

theorem pos_spec {e : ℕ} (he : e < (posF f L W).card) : pos f L W e < L ∧ f (pos f L W e) ∈ W := by
  classical
  have := (posF f L W).orderEmbOfFin_mem rfl ⟨e, he⟩
  have h2 : ∀ i ∈ posF f L W, i < L ∧ f i ∈ W := by
    intro i hi
    simp only [posF, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1, by convert hi.2⟩
  unfold pos; rw [dif_pos he]; exact h2 _ this

theorem pos_last : pos f L W (posF f L W).card = L := by simp [pos]

theorem pos_strict {e e' : ℕ} (h : e < e') (he' : e' ≤ (posF f L W).card) :
    pos f L W e < pos f L W e' := by
  rcases Nat.lt_or_ge e' (posF f L W).card with h' | h'
  · unfold pos; rw [dif_pos h', dif_pos (by omega)]
    exact ((posF f L W).orderEmbOfFin rfl).strictMono (show (⟨e, by omega⟩ : Fin _) < ⟨e', h'⟩ from h)
  · rw [show e' = (posF f L W).card by omega, pos_last]
    exact (pos_spec f L W (by omega)).1

theorem pos_le {e e' : ℕ} (h : e ≤ e') (he' : e' ≤ (posF f L W).card) :
    pos f L W e ≤ pos f L W e' := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact (pos_strict f L W h he').le

theorem pos_le_L {e : ℕ} (he : e ≤ (posF f L W).card) : pos f L W e ≤ L := by
  have := pos_le f L W he le_rfl; rwa [pos_last] at this

theorem pos_lt_iff {e e' : ℕ} (he : e ≤ (posF f L W).card) (he' : e' ≤ (posF f L W).card) :
    pos f L W e < pos f L W e' ↔ e < e' := by
  constructor
  · intro h; by_contra h'; have := pos_le f L W (not_lt.mp h') he; omega
  · intro h; exact pos_strict f L W h he'

theorem pos_inj {e e' : ℕ} (he : e ≤ (posF f L W).card) (he' : e' ≤ (posF f L W).card)
    (h : pos f L W e = pos f L W e') : e = e' := by
  have h1 := pos_lt_iff f L W he he'; have h2 := pos_lt_iff f L W he' he; omega

theorem pos_surj {i : ℕ} (hi : i < L) (hw : f i ∈ W) :
    ∃ e < (posF f L W).card, pos f L W e = i := by
  classical
  have hm : i ∈ posF f L W := by
    simp only [posF, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, by convert hw⟩
  have hm' : i ∈ ((posF f L W : Finset ℕ) : Set ℕ) := Finset.mem_coe.mpr hm
  rw [← Finset.range_orderEmbOfFin (posF f L W) rfl] at hm'
  obtain ⟨⟨e, he⟩, rfl⟩ := hm'
  exact ⟨e, he, by unfold pos; rw [dif_pos he]⟩

theorem pos_zero (hL : 0 < L) (h0 : f 0 ∈ W) : pos f L W 0 = 0 := by
  obtain ⟨e, he, h⟩ := pos_surj f L W hL h0
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · exact h
  · have := pos_strict f L W hpos he.le; omega

theorem pos_gap {e i : ℕ} (he : e < (posF f L W).card) (h1 : pos f L W e < i)
    (h2 : i < pos f L W (e + 1)) : f i ∉ W := by
  intro hw
  have hiL : i < L := lt_of_lt_of_le h2 (pos_le_L f L W he)
  obtain ⟨e', he', rfl⟩ := pos_surj f L W hiL hw
  rw [pos_lt_iff f L W he.le he'.le] at h1
  rw [pos_lt_iff f L W he'.le he] at h2
  omega

end Pos

/-! ## The walk along a sequence of darts -/

section Walks

variable {V : Type} {G : SimpleGraph V} (x : ℕ → ℕ) (dpt : ℕ → ℕ → V) (vend : V)

/-- The walk along the darts `Z`: dart `δ` is run through by `dpt δ 0, ..., dpt δ (x (δ / 2))`;
after the last dart comes `vend`. -/
def zw : List ℕ → ℕ → V
  | [], _ => vend
  | δ :: Z, i => if i < x (δ / 2) then dpt δ i else zw Z (i - x (δ / 2))

theorem len_nil : len x [] = 0 := rfl

theorem len_cons (δ : ℕ) (Z : List ℕ) : len x (δ :: Z) = x (δ / 2) + len x Z := by
  simp [len, sumL]

theorem len_append' (A B : List ℕ) : len x (A ++ B) = len x A + len x B := by
  simp [len, sumL, List.sum_append]

theorem zw_append (A B : List ℕ) (i : ℕ) :
    zw x dpt vend (A ++ B) (len x A + i) = zw x dpt vend B i := by
  induction A with
  | nil => simp [len_nil]
  | cons δ A ih =>
    rw [List.cons_append, zw, len_cons, if_neg (by omega),
      show x (δ / 2) + len x A + i - x (δ / 2) = len x A + i by omega, ih]

theorem zw_len (Z : List ℕ) : zw x dpt vend Z (len x Z) = vend := by
  have := zw_append x dpt vend Z [] 0
  simpa [zw] using this

theorem getD_mem'' {l : List ℕ} {t : ℕ} (h : t < l.length) : l.getD t 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem zw_decode : ∀ (Z : List ℕ) (i : ℕ), i < len x Z → ∃ t < Z.length, ∃ o < x (Z.getD t 0 / 2),
    zw x dpt vend Z i = dpt (Z.getD t 0) o ∧ i = len x (Z.take t) + o
  | [], i, h => by simp [len_nil] at h
  | δ :: Z, i, h => by
      rw [len_cons] at h
      by_cases hi : i < x (δ / 2)
      · exact ⟨0, by simp, i, by simpa using hi, by simp [zw, hi], by simp [len_nil]⟩
      · obtain ⟨t, ht, o, ho, h1, h2⟩ := zw_decode Z (i - x (δ / 2)) (by omega)
        refine ⟨t + 1, by simp; omega, o, by simpa using ho, ?_, ?_⟩
        · simp only [zw, if_neg hi, h1, List.getD_cons_succ]
        · simp only [List.take_succ_cons, len_cons]; omega

theorem nodup_map_idx {g : ℕ → ℕ} {Z : List ℕ} (h : (Z.map g).Nodup) {t t' : ℕ}
    (ht : t < Z.length) (ht' : t' < Z.length) (he : g (Z.getD t 0) = g (Z.getD t' 0)) : t = t' := by
  rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at he
  have := (List.Nodup.getElem_inj_iff h (i := t) (j := t') (hi := by simpa using ht)
    (hj := by simpa using ht')).mp (by simpa using he)
  exact this

theorem len_take_mono (Z : List ℕ) {t t' : ℕ} (h : t ≤ t') : len x (Z.take t) ≤ len x (Z.take t') := by
  have e : Z.take t = (Z.take t').take t := by rw [List.take_take, Nat.min_eq_left h]
  have := len_append' x ((Z.take t').take t) ((Z.take t').drop t)
  rw [List.take_append_drop] at this
  rw [e, this]; omega

variable (s : ℕ) (π : List ℕ) (vt : ℕ → V)

theorem chainOK_tail {t0 δ : ℕ} {Z : List ℕ} (h : chainOK s π t0 (δ :: Z) = true) (hZ : Z ≠ []) :
    chainOK s π t0 Z = true := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons ε l => simp only [chainOK, Bool.and_eq_true] at h; exact h.2

theorem zw_cons_le {t0 δ : ℕ} {Z : List ℕ} (hch : chainOK s π t0 (δ :: Z) = true)
    (hv : vend = vt t0) (hx : ∀ ε ∈ Z, 1 ≤ x (ε / 2)) (hst : ∀ ε ∈ Z, dpt ε 0 = vt (tl s π ε))
    (hen : dpt δ (x (δ / 2)) = vt (hd s π δ)) {i : ℕ} (hi : i ≤ x (δ / 2)) :
    zw x dpt vend (δ :: Z) i = dpt δ i := by
  rcases Nat.lt_or_ge i (x (δ / 2)) with h | h
  · simp [zw, h]
  · have hi' : i = x (δ / 2) := by omega
    subst hi'
    simp only [zw, lt_irrefl, if_false, Nat.sub_self]
    rw [hen]
    cases Z with
    | nil =>
      simp only [chainOK, Nat.beq_eq] at hch
      simp [zw, hv, hch]
    | cons ε l =>
      simp only [chainOK, Bool.and_eq_true, Nat.beq_eq] at hch
      have := hx ε (by simp)
      simp only [zw, show 0 < x (ε / 2) by omega, if_true]
      rw [hst ε (by simp), hch.1]

theorem zw_adj (t0 : ℕ) (hv : vend = vt t0) : ∀ (Z : List ℕ), chainOK s π t0 Z = true →
    (∀ δ ∈ Z, 1 ≤ x (δ / 2)) → (∀ δ ∈ Z, ∀ o < x (δ / 2), G.Adj (dpt δ o) (dpt δ (o + 1))) →
    (∀ δ ∈ Z, dpt δ 0 = vt (tl s π δ)) → (∀ δ ∈ Z, dpt δ (x (δ / 2)) = vt (hd s π δ)) →
    ∀ i < len x Z, G.Adj (zw x dpt vend Z i) (zw x dpt vend Z (i + 1))
  | [], _, _, _, _, _, i, hi => by simp [len_nil] at hi
  | δ :: Z, hch, hx, hadj, hst, hen, i, hi => by
      rw [len_cons] at hi
      by_cases h : i < x (δ / 2)
      · rw [zw_cons_le x dpt vend s π vt hch hv (fun ε hε => hx ε (by simp [hε]))
          (fun ε hε => hst ε (by simp [hε])) (hen δ (by simp)) h.le,
          zw_cons_le x dpt vend s π vt hch hv (fun ε hε => hx ε (by simp [hε]))
          (fun ε hε => hst ε (by simp [hε])) (hen δ (by simp)) h]
        exact hadj δ (by simp) i h
      · have hZ : Z ≠ [] := by rintro rfl; simp [len_nil] at hi; omega
        simp only [zw, if_neg h, if_neg (show ¬ i + 1 < x (δ / 2) by omega),
          show i + 1 - x (δ / 2) = i - x (δ / 2) + 1 by omega]
        exact zw_adj t0 hv Z (chainOK_tail s π hch hZ) (fun ε hε => hx ε (by simp [hε]))
          (fun ε hε => hadj ε (by simp [hε])) (fun ε hε => hst ε (by simp [hε]))
          (fun ε hε => hen ε (by simp [hε])) _ (by omega)

theorem zw_inj (Z : List ℕ) (htl : (Z.map (tl s π)).Nodup) (hch : (Z.map (· / 2)).Nodup)
    (hst : ∀ δ ∈ Z, dpt δ 0 = vt (tl s π δ))
    (hvt : ∀ δ ∈ Z, ∀ ε ∈ Z, vt (tl s π δ) = vt (tl s π ε) → tl s π δ = tl s π ε)
    (hvx : ∀ δ ∈ Z, ∀ ε ∈ Z, ∀ o, 0 < o → o < x (δ / 2) → dpt δ o ≠ vt (tl s π ε))
    (hint : ∀ δ ∈ Z, ∀ ε ∈ Z, ∀ o o', 0 < o → o < x (δ / 2) → 0 < o' → o' < x (ε / 2) →
      dpt δ o = dpt ε o' → δ / 2 = ε / 2 ∧ (δ = ε → o = o')) :
    ∀ i < len x Z, ∀ j < len x Z, zw x dpt vend Z i = zw x dpt vend Z j → i = j := by
  intro i hi j hj he
  obtain ⟨t, ht, o, ho, h1, h2⟩ := zw_decode x dpt vend Z i hi
  obtain ⟨t', ht', o', ho', h1', h2'⟩ := zw_decode x dpt vend Z j hj
  have m1 := getD_mem'' ht; have m2 := getD_mem'' ht'
  rw [h1, h1'] at he
  rcases Nat.eq_zero_or_pos o with rfl | hpo <;> rcases Nat.eq_zero_or_pos o' with rfl | hpo'
  · rw [hst _ m1, hst _ m2] at he
    have := nodup_map_idx htl ht ht' (hvt _ m1 _ m2 he)
    subst this; omega
  · rw [hst _ m1] at he; exact absurd he.symm (hvx _ m2 _ m1 o' hpo' ho')
  · rw [hst _ m2] at he; exact absurd he (hvx _ m1 _ m2 o hpo ho)
  · obtain ⟨hc, ho2⟩ := hint _ m1 _ m2 o o' hpo ho hpo' ho' he
    have := nodup_map_idx hch ht ht' hc
    subst this
    have := ho2 rfl
    omega

end Walks

/-! ## Two cycles and their common vertices -/

/-- Two edge-disjoint cycles of the same length, each read from a common vertex. -/
structure Sit {V : Type} (G : SimpleGraph V) where
  a : V
  b : V
  C : G.Walk a a
  D : G.Walk b b
  r : ℕ
  r' : ℕ
  W : Set V
  hC : C.IsCycle
  hD : D.IsCycle
  hlen : D.length = C.length
  hdisj : ∀ e ∈ C.edges, e ∉ D.edges
  hW : ∀ v, v ∈ W ↔ v ∈ C.support ∧ v ∈ D.support
  hr : r < C.length
  hr' : r' < D.length
  h0 : rot C r 0 = rot D r' 0
  h0W : rot C r 0 ∈ W

namespace Sit

variable {V : Type} {G : SimpleGraph V} (S : Sit G)

def L : ℕ := S.C.length
def cf : ℕ → V := rot S.C S.r
def df : ℕ → V := rot S.D S.r'
noncomputable def P : ℕ → ℕ := pos S.cf S.L S.W
noncomputable def Q : ℕ → ℕ := pos S.df S.L S.W
noncomputable def s : ℕ := S.W.ncard
noncomputable def vtx (e : ℕ) : V := S.cf (S.P e)

theorem L3 : 3 ≤ S.L := S.hC.three_le_length

theorem cf_adj (i : ℕ) : G.Adj (S.cf i) (S.cf (i + 1)) := rot_adj S.C S.r S.hC i
theorem df_adj (i : ℕ) : G.Adj (S.df i) (S.df (i + 1)) := rot_adj S.D S.r' S.hD i
theorem cf_eq {i j : ℕ} (hi : i ≤ S.L) (hj : j ≤ S.L) (h : S.cf i = S.cf j) :
    i = j ∨ (i = 0 ∧ j = S.L) ∨ (i = S.L ∧ j = 0) := rot_eq S.C S.r S.hC hi hj h
theorem df_eq {i j : ℕ} (hi : i ≤ S.L) (hj : j ≤ S.L) (h : S.df i = S.df j) :
    i = j ∨ (i = 0 ∧ j = S.L) ∨ (i = S.L ∧ j = 0) := by
  have := rot_eq S.D S.r' S.hD (i := i) (j := j) (by rw [S.hlen]; exact hi)
    (by rw [S.hlen]; exact hj) h
  rwa [S.hlen] at this
theorem cf_L : S.cf S.L = S.cf 0 := rot_len S.C S.r
theorem df_L : S.df S.L = S.df 0 := by
  have := rot_len S.D S.r'; rwa [S.hlen] at this
theorem cf_mem (i : ℕ) : S.cf i ∈ S.C.support := rot_mem S.C S.r i
theorem df_mem (i : ℕ) : S.df i ∈ S.D.support := rot_mem S.D S.r' i
theorem cf_edge (i : ℕ) : s(S.cf i, S.cf (i + 1)) ∈ S.C.edges := rot_edge S.C S.r S.hC i
theorem df_edge (i : ℕ) : s(S.df i, S.df (i + 1)) ∈ S.D.edges := rot_edge S.D S.r' S.hD i

theorem nC : (posF S.cf S.L S.W).card = S.s := by
  symm
  refine Set.ncard_eq_of_bijective (fun e _ => S.cf (S.P e)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := rot_surj S.C S.r S.hC S.hr ((S.hW w).mp hw).1
    obtain ⟨e, he, h⟩ := pos_surj S.cf S.L S.W hi hw
    exact ⟨e, he, by simp only [P, h]; rfl⟩
  · intro e he; exact (pos_spec S.cf S.L S.W he).2
  · intro e e' he he' h
    have h1 := (pos_spec S.cf S.L S.W he).1
    have h2 := (pos_spec S.cf S.L S.W he').1
    rcases S.cf_eq h1.le h2.le h with h | h | h
    · exact pos_inj S.cf S.L S.W he.le he'.le h
    · omega
    · omega

theorem nD : (posF S.df S.L S.W).card = S.s := by
  symm
  refine Set.ncard_eq_of_bijective (fun e _ => S.df (S.Q e)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := rot_surj S.D S.r' S.hD S.hr' ((S.hW w).mp hw).2
    obtain ⟨e, he, h⟩ := pos_surj S.df S.L S.W (by rw [L, ← S.hlen]; exact hi) hw
    exact ⟨e, he, by simp only [Q, h]; rfl⟩
  · intro e he; exact (pos_spec S.df S.L S.W he).2
  · intro e e' he he' h
    have h1 := (pos_spec S.df S.L S.W he).1
    have h2 := (pos_spec S.df S.L S.W he').1
    rcases S.df_eq h1.le h2.le h with h | h | h
    · exact pos_inj S.df S.L S.W he.le he'.le h
    · omega
    · omega

theorem P_spec {e : ℕ} (he : e < S.s) : S.P e < S.L ∧ S.cf (S.P e) ∈ S.W :=
  pos_spec S.cf S.L S.W (by rw [S.nC]; exact he)
theorem Q_spec {e : ℕ} (he : e < S.s) : S.Q e < S.L ∧ S.df (S.Q e) ∈ S.W :=
  pos_spec S.df S.L S.W (by rw [S.nD]; exact he)
theorem P_last : S.P S.s = S.L := by unfold P; rw [← S.nC, pos_last]
theorem Q_last : S.Q S.s = S.L := by unfold Q; rw [← S.nD, pos_last]
theorem P_zero : S.P 0 = 0 := pos_zero S.cf S.L S.W (by have := S.L3; omega) S.h0W
theorem Q_zero : S.Q 0 = 0 :=
  pos_zero S.df S.L S.W (by have := S.L3; omega) (by have := S.h0W; rw [S.h0] at this; exact this)
theorem P_lt_iff {e e' : ℕ} (he : e ≤ S.s) (he' : e' ≤ S.s) : S.P e < S.P e' ↔ e < e' :=
  pos_lt_iff S.cf S.L S.W (by rw [S.nC]; exact he) (by rw [S.nC]; exact he')
theorem Q_lt_iff {e e' : ℕ} (he : e ≤ S.s) (he' : e' ≤ S.s) : S.Q e < S.Q e' ↔ e < e' :=
  pos_lt_iff S.df S.L S.W (by rw [S.nD]; exact he) (by rw [S.nD]; exact he')
theorem P_le_L {e : ℕ} (he : e ≤ S.s) : S.P e ≤ S.L := by
  rcases Nat.lt_or_ge e S.s with h | h
  · exact (S.P_spec h).1.le
  · rw [show e = S.s by omega, S.P_last]
theorem Q_le_L {e : ℕ} (he : e ≤ S.s) : S.Q e ≤ S.L := by
  rcases Nat.lt_or_ge e S.s with h | h
  · exact (S.Q_spec h).1.le
  · rw [show e = S.s by omega, S.Q_last]
theorem P_gap {e i : ℕ} (he : e < S.s) (h1 : S.P e < i) (h2 : i < S.P (e + 1)) : S.cf i ∉ S.W :=
  pos_gap S.cf S.L S.W (by rw [S.nC]; exact he) h1 h2
theorem Q_gap {e i : ℕ} (he : e < S.s) (h1 : S.Q e < i) (h2 : i < S.Q (e + 1)) : S.df i ∉ S.W :=
  pos_gap S.df S.L S.W (by rw [S.nD]; exact he) h1 h2
theorem P_inj {e e' : ℕ} (he : e < S.s) (he' : e' < S.s) (h : S.cf (S.P e) = S.cf (S.P e')) :
    e = e' := by
  have h1 := (S.P_spec he).1; have h2 := (S.P_spec he').1
  have i1 := S.P_lt_iff he.le he'.le; have i2 := S.P_lt_iff he'.le he.le
  rcases S.cf_eq h1.le h2.le h with h | h | h <;> omega
theorem Q_inj {e e' : ℕ} (he : e < S.s) (he' : e' < S.s) (h : S.df (S.Q e) = S.df (S.Q e')) :
    e = e' := by
  have h1 := (S.Q_spec he).1; have h2 := (S.Q_spec he').1
  have i1 := S.Q_lt_iff he.le he'.le; have i2 := S.Q_lt_iff he'.le he.le
  rcases S.df_eq h1.le h2.le h with h | h | h <;> omega

theorem s_pos : 0 < S.s := by
  classical
  rw [← S.nC]
  apply Finset.card_pos.mpr
  refine ⟨0, ?_⟩
  simp only [posF, Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := S.L3; omega, S.h0W⟩

theorem vtx_W {e : ℕ} (he : e < S.s) : S.vtx e ∈ S.W := (S.P_spec he).2
theorem vtx_inj {e e' : ℕ} (he : e < S.s) (he' : e' < S.s) (h : S.vtx e = S.vtx e') : e = e' :=
  S.P_inj he he' h

theorem vtx_surj {v : V} (hv : v ∈ S.W) : ∃ e < S.s, S.vtx e = v := by
  obtain ⟨i, hi, rfl⟩ := rot_surj S.C S.r S.hC S.hr ((S.hW v).mp hv).1
  obtain ⟨e, he, h⟩ := pos_surj S.cf S.L S.W hi hv
  exact ⟨e, by rw [← S.nC]; exact he, by simp only [vtx, P, h]; rfl⟩

open Classical in
/-- The label of the `j`-th common vertex along `D`. -/
noncomputable def pf (j : ℕ) : ℕ :=
  if h : ∃ e, e < S.s ∧ S.vtx e = S.df (S.Q j) then Nat.find h else 0

theorem pf_spec {j : ℕ} (hj : j < S.s) : S.pf j < S.s ∧ S.vtx (S.pf j) = S.df (S.Q j) := by
  classical
  have h : ∃ e, e < S.s ∧ S.vtx e = S.df (S.Q j) := by
    obtain ⟨e, he, h⟩ := S.vtx_surj (S.Q_spec hj).2; exact ⟨e, he, h⟩
  unfold pf; rw [dif_pos h]; exact Nat.find_spec h

theorem pf_zero : S.pf 0 = 0 := by
  have h := S.pf_spec S.s_pos
  have e : S.df 0 = S.cf 0 := S.h0.symm
  rw [S.Q_zero, e] at h
  exact S.vtx_inj h.1 S.s_pos (by rw [h.2]; simp only [vtx, S.P_zero])

theorem pf_inj {j j' : ℕ} (hj : j < S.s) (hj' : j' < S.s) (h : S.pf j = S.pf j') : j = j' := by
  have h1 := S.pf_spec hj; have h2 := S.pf_spec hj'
  rw [h] at h1
  exact S.Q_inj hj hj' (h1.2.symm.trans h2.2)

/-- The pattern: the labels of the common vertices in the order of `D`. -/
noncomputable def pi : List ℕ := (List.range S.s).map S.pf

theorem pi_getD {j : ℕ} (hj : j < S.s) : S.pi.getD j 0 = S.pf j := by
  rw [List.getD_eq_getElem _ _ (by simpa [pi] using hj)]; simp [pi]

theorem pi_perm : isPermN S.s S.pi = true := by
  simp only [isPermN, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq, nodupN_iff]
  refine ⟨⟨by simp [pi], ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact (S.pf_spec (List.mem_range.mp hj)).1
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj j' hj' h
    exact S.pf_inj (List.mem_range.mp hj) (List.mem_range.mp hj') h

theorem pi_eq : S.pi = 0 :: (List.range (S.s - 1)).map (fun j => S.pf (j + 1)) := by
  unfold pi
  obtain ⟨m, hm⟩ : ∃ m, S.s = m + 1 := ⟨S.s - 1, by have := S.s_pos; omega⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, S.pf_zero, List.map_map]
  simp [Function.comp_def]

/-! ## Chord lengths and the points along the chords -/

noncomputable def x (g : ℕ) : ℕ :=
  if g < S.s then S.P (g + 1) - S.P g else S.Q (g - S.s + 1) - S.Q (g - S.s)

/-- Point `o` along chord `g`, from its first end. -/
noncomputable def apt (g o : ℕ) : V :=
  if g < S.s then S.cf (S.P g + o) else S.df (S.Q (g - S.s) + o)

/-- Point `o` along dart `δ`. -/
noncomputable def dpt (δ o : ℕ) : V :=
  if δ % 2 = 0 then S.apt (δ / 2) o else S.apt (δ / 2) (S.x (δ / 2) - o)

theorem P_le {e e' : ℕ} (h : e ≤ e') (he' : e' ≤ S.s) : S.P e ≤ S.P e' := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact ((S.P_lt_iff (by omega) he').mpr h).le

theorem Q_le {e e' : ℕ} (h : e ≤ e') (he' : e' ≤ S.s) : S.Q e ≤ S.Q e' := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  · exact ((S.Q_lt_iff (by omega) he').mpr h).le

theorem P_step {e : ℕ} (he : e < S.s) : S.P e + S.x e = S.P (e + 1) ∧ S.P e < S.P (e + 1) := by
  have := (S.P_lt_iff (e := e) (e' := e + 1) he.le (by omega)).mpr (by omega)
  unfold x; rw [if_pos he]; omega

theorem Q_step {j : ℕ} (hj : j < S.s) :
    S.Q j + S.x (S.s + j) = S.Q (j + 1) ∧ S.Q j < S.Q (j + 1) := by
  have := (S.Q_lt_iff (e := j) (e' := j + 1) hj.le (by omega)).mpr (by omega)
  unfold x; rw [if_neg (by omega), show S.s + j - S.s = j by omega]; omega

theorem x_pos {g : ℕ} (hg : g < 2 * S.s) : 1 ≤ S.x g := by
  rcases Nat.lt_or_ge g S.s with h | h
  · have := S.P_step h; omega
  · have := S.Q_step (j := g - S.s) (by omega)
    rw [show S.s + (g - S.s) = g by omega] at this; omega

theorem ends_red {e : ℕ} (he : e < S.s) : ends S.s S.pi e = (e, (e + 1) % S.s) := by
  simp [ends, he]

theorem ends_blue {j : ℕ} (hj : j < S.s) :
    ends S.s S.pi (S.s + j) = (S.pf j, S.pf ((j + 1) % S.s)) := by
  have h2 : (j + 1) % S.s < S.s := Nat.mod_lt _ (by omega)
  simp only [ends, show ¬ S.s + j < S.s by omega, if_false, show S.s + j - S.s = j by omega,
    S.pi_getD hj, S.pi_getD h2]

theorem vtx_succ {e : ℕ} (he : e < S.s) : S.vtx ((e + 1) % S.s) = S.cf (S.P (e + 1)) := by
  rcases Nat.lt_or_ge (e + 1) S.s with h | h
  · rw [Nat.mod_eq_of_lt h]; rfl
  · rw [show e + 1 = S.s by omega, Nat.mod_self, S.P_last, S.cf_L]
    simp only [vtx, S.P_zero]

theorem vtx_pf_succ {j : ℕ} (hj : j < S.s) :
    S.vtx (S.pf ((j + 1) % S.s)) = S.df (S.Q (j + 1)) := by
  rcases Nat.lt_or_ge (j + 1) S.s with h | h
  · rw [Nat.mod_eq_of_lt h]; exact (S.pf_spec h).2
  · rw [show j + 1 = S.s by omega, Nat.mod_self, S.Q_last, S.df_L, S.pf_zero]
    simp only [vtx, S.P_zero]; exact S.h0

theorem apt_start {g : ℕ} (hg : g < 2 * S.s) : S.apt g 0 = S.vtx (ends S.s S.pi g).1 := by
  rcases Nat.lt_or_ge g S.s with h | h
  · rw [S.ends_red h]; simp [apt, h, vtx]
  · obtain ⟨j, rfl⟩ : ∃ j, g = S.s + j := ⟨g - S.s, by omega⟩
    rw [S.ends_blue (by omega)]
    simp only [apt, show ¬ S.s + j < S.s by omega, if_false, show S.s + j - S.s = j by omega,
      Nat.add_zero]
    exact (S.pf_spec (by omega)).2.symm

theorem apt_end {g : ℕ} (hg : g < 2 * S.s) : S.apt g (S.x g) = S.vtx (ends S.s S.pi g).2 := by
  rcases Nat.lt_or_ge g S.s with h | h
  · rw [S.ends_red h]; simp only [apt, h, if_true, (S.P_step h).1]
    exact (S.vtx_succ h).symm
  · obtain ⟨j, rfl⟩ : ∃ j, g = S.s + j := ⟨g - S.s, by omega⟩
    rw [S.ends_blue (by omega)]
    simp only [apt, show ¬ S.s + j < S.s by omega, if_false, show S.s + j - S.s = j by omega,
      (S.Q_step (j := j) (by omega)).1]
    exact (S.vtx_pf_succ (by omega)).symm

theorem apt_adj {g o : ℕ} (hg : g < 2 * S.s) (ho : o < S.x g) :
    G.Adj (S.apt g o) (S.apt g (o + 1)) := by
  unfold apt
  split_ifs with h
  · rw [← Nat.add_assoc]; exact S.cf_adj _
  · rw [← Nat.add_assoc]; exact S.df_adj _

theorem apt_int {g o : ℕ} (hg : g < 2 * S.s) (h0 : 0 < o) (ho : o < S.x g) : S.apt g o ∉ S.W := by
  unfold apt
  split_ifs with h
  · have := S.P_step h
    exact S.P_gap h (by omega) (by omega)
  · have := S.Q_step (j := g - S.s) (by omega)
    rw [show S.s + (g - S.s) = g by omega] at this
    exact S.Q_gap (e := g - S.s) (i := S.Q (g - S.s) + o) (by omega) (by omega) (by omega)

theorem apt_C {g o : ℕ} (h : g < S.s) : S.apt g o = S.cf (S.P g + o) := by simp [apt, h]
theorem apt_D {g o : ℕ} (h : S.s ≤ g) : S.apt g o = S.df (S.Q (g - S.s) + o) := by
  simp [apt, show ¬ g < S.s by omega]

theorem not_both {v : V} (h1 : v ∈ S.C.support) (h2 : v ∈ S.D.support) (h : v ∉ S.W) : False :=
  h ((S.hW v).mpr ⟨h1, h2⟩)

theorem apt_inj {g g' o o' : ℕ} (hg : g < 2 * S.s) (hg' : g' < 2 * S.s) (h0 : 0 < o)
    (ho : o < S.x g) (h0' : 0 < o') (ho' : o' < S.x g') (he : S.apt g o = S.apt g' o') :
    g = g' ∧ o = o' := by
  have hL := S.L3
  have hW := S.apt_int hg h0 ho
  rcases Nat.lt_or_ge g S.s with h | h <;> rcases Nat.lt_or_ge g' S.s with h' | h'
  · rw [S.apt_C h, S.apt_C h'] at he
    have s1 := S.P_step h; have s2 := S.P_step h'
    have l1 := S.P_le_L (e := g + 1) (by omega); have l2 := S.P_le_L (e := g' + 1) (by omega)
    rcases S.cf_eq (by omega) (by omega) he with e | e | e
    · rcases lt_trichotomy g g' with c | c | c
      · have := S.P_le (e := g + 1) (e' := g') (by omega) (by omega); omega
      · subst c; omega
      · have := S.P_le (e := g' + 1) (e' := g) (by omega) (by omega); omega
    · omega
    · omega
  · rw [S.apt_C h, S.apt_D h'] at he; rw [S.apt_C h] at hW
    exact (S.not_both (S.cf_mem _) (by rw [he]; exact S.df_mem _) hW).elim
  · rw [S.apt_D h, S.apt_C h'] at he; rw [S.apt_D h] at hW
    exact (S.not_both (by rw [he]; exact S.cf_mem _) (S.df_mem _) hW).elim
  · rw [S.apt_D h, S.apt_D h'] at he
    have s1 := S.Q_step (j := g - S.s) (by omega); have s2 := S.Q_step (j := g' - S.s) (by omega)
    rw [show S.s + (g - S.s) = g by omega] at s1
    rw [show S.s + (g' - S.s) = g' by omega] at s2
    have l1 := S.Q_le_L (e := g - S.s + 1) (by omega)
    have l2 := S.Q_le_L (e := g' - S.s + 1) (by omega)
    rcases S.df_eq (by omega) (by omega) he with e | e | e
    · rcases lt_trichotomy g g' with c | c | c
      · have := S.Q_le (e := g - S.s + 1) (e' := g' - S.s) (by omega) (by omega); omega
      · subst c; omega
      · have := S.Q_le (e := g' - S.s + 1) (e' := g - S.s) (by omega) (by omega); omega
    · omega
    · omega

theorem edge1_mem {g : ℕ} (hg : g < 2 * S.s) (hx : S.x g = 1) :
    (g < S.s → s(S.apt g 0, S.apt g 1) ∈ S.C.edges) ∧
    (S.s ≤ g → s(S.apt g 0, S.apt g 1) ∈ S.D.edges) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [S.apt_C h, S.apt_C h, Nat.add_zero]; exact S.cf_edge _
  · rw [S.apt_D h, S.apt_D h, Nat.add_zero]; exact S.df_edge _

theorem edge1_inj {g g' : ℕ} (hg : g < 2 * S.s) (hg' : g' < 2 * S.s) (hx : S.x g = 1)
    (hx' : S.x g' = 1) (he : s(S.apt g 0, S.apt g 1) = s(S.apt g' 0, S.apt g' 1)) : g = g' := by
  have hL := S.L3
  have m1 := S.edge1_mem hg hx; have m2 := S.edge1_mem hg' hx'
  rcases Nat.lt_or_ge g S.s with h | h <;> rcases Nat.lt_or_ge g' S.s with h' | h'
  · have p1 := (S.P_spec h).1; have p2 := (S.P_spec h').1
    have i1 := S.P_lt_iff (e := g) (e' := g') h.le h'.le
    have i2 := S.P_lt_iff (e := g') (e' := g) h'.le h.le
    rw [S.apt_C h, S.apt_C h, S.apt_C h', S.apt_C h', Nat.add_zero, Nat.add_zero] at he
    rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases S.cf_eq p1.le p2.le e1 with e | e | e
      · by_contra c
        rcases Nat.lt_or_gt_of_ne c with c | c
        · have := i1.mpr c; omega
        · have := i2.mpr c; omega
      · omega
      · omega
    · rcases S.cf_eq (i := S.P g) (j := S.P g' + 1) p1.le (by omega) e1 with e | e | e <;>
      rcases S.cf_eq (i := S.P g + 1) (j := S.P g') (by omega) p2.le e2 with f | f | f <;> omega
  · exact absurd (he ▸ m2.2 h') (S.hdisj _ (m1.1 h))
  · exact absurd (he ▸ m1.2 h) (S.hdisj _ (m2.1 h'))
  · have p1 := (S.Q_spec (e := g - S.s) (by omega)).1
    have p2 := (S.Q_spec (e := g' - S.s) (by omega)).1
    have i1 := S.Q_lt_iff (e := g - S.s) (e' := g' - S.s) (by omega) (by omega)
    have i2 := S.Q_lt_iff (e := g' - S.s) (e' := g - S.s) (by omega) (by omega)
    rw [S.apt_D h, S.apt_D h, S.apt_D h', S.apt_D h', Nat.add_zero, Nat.add_zero] at he
    rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rcases S.df_eq p1.le p2.le e1 with e | e | e
      · by_contra c
        rcases Nat.lt_or_gt_of_ne c with c | c
        · have := i1.mpr (by omega); omega
        · have := i2.mpr (by omega); omega
      · omega
      · omega
    · rcases S.df_eq (i := S.Q (g - S.s)) (j := S.Q (g' - S.s) + 1) p1.le (by omega) e1 with
        e | e | e <;>
      rcases S.df_eq (i := S.Q (g - S.s) + 1) (j := S.Q (g' - S.s)) (by omega) p2.le e2 with
        f | f | f <;> omega

/-! ## The lengths are admissible -/

theorem tele (f : ℕ → ℕ) : ∀ n, (∀ e < n, f e ≤ f (e + 1)) →
    ((List.range n).map (fun e => f (e + 1) - f e)).sum = f n - f 0 ∧ f 0 ≤ f n
  | 0, _ => by simp
  | n + 1, h => by
      obtain ⟨h1, h2⟩ := tele f n (fun e he => h e (by omega))
      have := h n (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

theorem sum_red : sumL S.x (List.range S.s) = S.L := by
  unfold sumL
  rw [List.map_congr_left (g := fun e => S.P (e + 1) - S.P e)
    (fun e he => by simp [x, List.mem_range.mp he])]
  rw [(tele S.P S.s (fun e he => (S.P_step he).2.le)).1, S.P_last, S.P_zero, Nat.sub_zero]

theorem sum_blue : sumL S.x ((List.range S.s).map (S.s + ·)) = S.L := by
  unfold sumL
  rw [List.map_map, List.map_congr_left (g := fun j => S.Q (j + 1) - S.Q j)
    (fun j hj => by simp [x, show S.s + j - S.s = j by omega])]
  rw [(tele S.Q S.s (fun e he => (S.Q_step he).2.le)).1, S.Q_last, S.Q_zero, Nat.sub_zero]

theorem adm : admissible S.s S.pi S.x := by
  refine ⟨fun e he => S.x_pos he, by rw [S.sum_red, S.sum_blue], ?_⟩
  intro e he j hj hp
  by_contra hlt
  have h1 := S.x_pos (g := e) (by omega); have h2 := S.x_pos (g := S.s + j) (by omega)
  have hx1 : S.x e = 1 := by omega
  have hx2 : S.x (S.s + j) = 1 := by omega
  have a1 := S.apt_start (g := e) (by omega); have a2 := S.apt_end (g := e) (by omega)
  have b1 := S.apt_start (g := S.s + j) (by omega)
  have b2 := S.apt_end (g := S.s + j) (by omega)
  rw [hx1] at a2; rw [hx2] at b2
  have := S.edge1_inj (g := e) (g' := S.s + j) (by omega) (by omega) hx1 hx2 (by
    rw [a1, a2, b1, b2]
    unfold parallel at hp
    rcases hp with hp | hp
    · rw [hp]
    · rw [hp]; simp [Sym2.eq_swap])
  omega

/-! ## Darts -/

theorem dpt_start {δ : ℕ} (hδ : δ < 4 * S.s) : S.dpt δ 0 = S.vtx (tl S.s S.pi δ) := by
  have hg : δ / 2 < 2 * S.s := by omega
  unfold dpt tl; split_ifs with h
  · exact S.apt_start hg
  · rw [Nat.sub_zero]; exact S.apt_end hg

theorem dpt_end {δ : ℕ} (hδ : δ < 4 * S.s) : S.dpt δ (S.x (δ / 2)) = S.vtx (hd S.s S.pi δ) := by
  have hg : δ / 2 < 2 * S.s := by omega
  unfold dpt hd; split_ifs with h
  · exact S.apt_end hg
  · rw [Nat.sub_self]; exact S.apt_start hg

theorem dpt_adj {δ o : ℕ} (hδ : δ < 4 * S.s) (ho : o < S.x (δ / 2)) :
    G.Adj (S.dpt δ o) (S.dpt δ (o + 1)) := by
  have hg : δ / 2 < 2 * S.s := by omega
  unfold dpt; split_ifs with h
  · exact S.apt_adj hg ho
  · have := S.apt_adj hg (o := S.x (δ / 2) - (o + 1)) (by omega)
    rw [show S.x (δ / 2) - (o + 1) + 1 = S.x (δ / 2) - o by omega] at this
    exact this.symm

theorem dpt_int {δ o : ℕ} (hδ : δ < 4 * S.s) (h0 : 0 < o) (ho : o < S.x (δ / 2)) :
    S.dpt δ o ∉ S.W := by
  have hg : δ / 2 < 2 * S.s := by omega
  unfold dpt; split_ifs with h
  · exact S.apt_int hg h0 ho
  · exact S.apt_int hg (by omega) (by omega)

theorem dpt_inj {δ ε o o' : ℕ} (hδ : δ < 4 * S.s) (hε : ε < 4 * S.s) (h0 : 0 < o)
    (ho : o < S.x (δ / 2)) (h0' : 0 < o') (ho' : o' < S.x (ε / 2))
    (he : S.dpt δ o = S.dpt ε o') : δ / 2 = ε / 2 ∧ (δ = ε → o = o') := by
  have hg : δ / 2 < 2 * S.s := by omega
  have hg' : ε / 2 < 2 * S.s := by omega
  unfold dpt at he
  split_ifs at he with h1 h2 h2
  · obtain ⟨a1, a2⟩ := S.apt_inj hg hg' h0 ho h0' ho' he
    exact ⟨a1, fun _ => a2⟩
  · obtain ⟨a1, a2⟩ := S.apt_inj hg hg' h0 ho (by omega) (by omega) he
    exact ⟨a1, fun hde => by subst hde; omega⟩
  · obtain ⟨a1, a2⟩ := S.apt_inj hg hg' (by omega) (by omega) h0' ho' he
    exact ⟨a1, fun hde => by subst hde; omega⟩
  · obtain ⟨a1, a2⟩ := S.apt_inj hg hg' (by omega) (by omega) (by omega) (by omega) he
    refine ⟨a1, fun hde => ?_⟩
    subst hde; omega

theorem dpt_edge1 {δ : ℕ} (hx : S.x (δ / 2) = 1) :
    s(S.dpt δ 0, S.dpt δ 1) = s(S.apt (δ / 2) 0, S.apt (δ / 2) 1) := by
  unfold dpt; split_ifs
  · rfl
  · rw [hx]; exact Sym2.eq_swap

/-! ## Walks of a configuration -/

theorem len_pos {Z : List ℕ} (hZ : Z ≠ []) (hx : ∀ δ ∈ Z, 1 ≤ S.x (δ / 2)) : 1 ≤ len S.x Z := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons δ l => rw [len_cons]; have := hx δ (by simp); omega

theorem getD_take' {Z : List ℕ} {f t : ℕ} (ht : t < f) : (Z.take f).getD t 0 = Z.getD t 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ht, if_true]

theorem mem_drop_one {l : List ℕ} {t : ℕ} (ht : 1 ≤ t) (ht' : t < l.length) :
    l.getD t 0 ∈ l.drop 1 := by
  cases l with
  | nil => simp at ht'
  | cons a l =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [List.getD_cons_succ, List.drop_one, List.tail_cons]
    exact getD_mem'' (by simp at ht'; omega)

theorem zw_drop (vend : V) (Z : List ℕ) (m i : ℕ) :
    zw S.x S.dpt vend Z (len S.x (Z.take m) + i) = zw S.x S.dpt vend (Z.drop m) i := by
  have := zw_append S.x S.dpt vend (Z.take m) (Z.drop m) i
  rwa [List.take_append_drop] at this

theorem len_split (Z : List ℕ) (m : ℕ) : len S.x Z = len S.x (Z.take m) + len S.x (Z.drop m) := by
  conv_lhs => rw [← List.take_append_drop m Z]
  exact len_append' S.x _ _

/-- What a cycle of the chord model gives as a closed walk in the graph. -/
theorem zfacts {Z : List ℕ} (hZ : isCyc S.s S.pi Z = true) {t0 : ℕ}
    (ht0 : tl S.s S.pi (Z.headD 0) = t0) :
    (∀ i < len S.x Z, G.Adj (zw S.x S.dpt (S.vtx t0) Z i) (zw S.x S.dpt (S.vtx t0) Z (i + 1))) ∧
    (∀ i < len S.x Z, ∀ j < len S.x Z,
      zw S.x S.dpt (S.vtx t0) Z i = zw S.x S.dpt (S.vtx t0) Z j → i = j) ∧
    zw S.x S.dpt (S.vtx t0) Z 0 = S.vtx t0 ∧
    zw S.x S.dpt (S.vtx t0) Z 1 = S.dpt (Z.headD 0) 1 := by
  have hπ := S.pi_perm
  obtain ⟨c1, c2, c3, c4, c5⟩ := (isCyc_iff _ _ _).mp hZ
  rw [ht0] at c3
  have hx : ∀ δ ∈ Z, 1 ≤ S.x (δ / 2) := fun δ hδ => S.x_pos (by have := c2 δ hδ; omega)
  obtain ⟨δ0, l, rfl⟩ : ∃ δ0 l, Z = δ0 :: l := by
    cases Z with
    | nil => simp at c1
    | cons a l => exact ⟨a, l, rfl⟩
  have hd0 := c2 δ0 (by simp)
  simp only [List.headD_cons] at ht0 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zw_adj S.x S.dpt (S.vtx t0) S.s S.pi S.vtx t0 rfl _ c3 hx
      (fun δ hδ o ho => S.dpt_adj (c2 δ hδ) ho) (fun δ hδ => S.dpt_start (c2 δ hδ))
      (fun δ hδ => S.dpt_end (c2 δ hδ))
  · refine zw_inj S.x S.dpt (S.vtx t0) S.s S.pi S.vtx _ c4 c5
      (fun δ hδ => S.dpt_start (c2 δ hδ)) ?_ ?_ ?_
    · intro δ hδ ε hε h
      exact S.vtx_inj (tl_lt hπ (c2 δ hδ)) (tl_lt hπ (c2 ε hε)) h
    · intro δ hδ ε hε o h0 ho h
      exact S.dpt_int (c2 δ hδ) h0 ho (h ▸ S.vtx_W (tl_lt hπ (c2 ε hε)))
    · intro δ hδ ε hε o o' h0 ho h0' ho' h
      exact S.dpt_inj (c2 δ hδ) (c2 ε hε) h0 ho h0' ho' h
  · have := hx δ0 (by simp)
    simp only [zw, show 0 < S.x (δ0 / 2) by omega, if_true]
    rw [S.dpt_start hd0, ht0]
  · exact zw_cons_le S.x S.dpt (S.vtx t0) S.s S.pi S.vtx c3 rfl
      (fun ε hε => hx ε (by simp [hε])) (fun ε hε => S.dpt_start (c2 ε (by simp [hε])))
      (S.dpt_end hd0) (hx δ0 (by simp))

/-- **The reduction.** A configuration that works for the lengths of the two cycles gives two
different paths of length `k` with the same ends. -/
theorem paths_of_cfg (k : ℕ) (hk : S.L = k + 1) (c : Cfg) (hv : valid S.s S.pi c = true)
    (hw : works S.s S.x c) :
    ∃ (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ p.length = k ∧ q.length = k ∧
      p ≠ q := by
  have hπ := S.pi_perm
  have hL := S.L3
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11⟩ := (valid_iff _ _ _).mp hv
  have c1 := (isCyc_iff _ _ _).mp v1
  have c2 := (isCyc_iff _ _ _).mp v2
  set t0 := tl S.s S.pi (c.z1.headD 0) with ht0
  obtain ⟨z_adj, z_inj, z_0, z_1⟩ := S.zfacts v1 ht0.symm
  obtain ⟨u_adj, u_inj, u_0, u_1⟩ := S.zfacts v2 v7.symm
  set z := zw S.x S.dpt (S.vtx t0) c.z1 with hz
  set u := zw S.x S.dpt (S.vtx t0) c.z2 with hu
  have hx1 : ∀ δ ∈ c.z1, 1 ≤ S.x (δ / 2) :=
    fun δ hδ => S.x_pos (by have := c1.2.1 δ hδ; omega)
  have hx2 : ∀ δ ∈ c.z2, 1 ≤ S.x (δ / 2) :=
    fun δ hδ => S.x_pos (by have := c2.2.1 δ hδ; omega)
  -- the lengths
  set n1 := len S.x c.z1 with hn1
  set n2 := len S.x c.z2 with hn2
  set m1 := c.z1.length - c.a
  set m2 := c.z2.length - c.a
  have hS1 : c.S = c.z1.drop m1 := rfl
  have hS2 : c.S = c.z2.drop m2 := v6
  have sp1 := S.len_split c.z1 m1
  have sp2 := S.len_split c.z2 m2
  rw [← hS1] at sp1; rw [← hS2] at sp2
  have hpos2 : 1 ≤ len S.x (c.z2.take m2) := by
    refine S.len_pos ?_ (fun δ hδ => hx2 δ (List.mem_of_mem_take hδ))
    intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  have spF := S.len_split c.z1 c.f
  have hFd : len S.x c.F = len S.x (c.z1.take c.f) := rfl
  have hLs := S.sum_red
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  rw [hLs] at w3 w4
  -- facts about the first part
  have hFmem : ∀ t < c.f, c.z1.getD t 0 ∈ c.F := by
    intro t ht
    rw [Cfg.F, ← getD_take' (Z := c.z1) ht]
    exact getD_mem'' (by simp only [List.length_take]; omega)
  have hz1len : ∀ t < c.f, t < c.z1.length := fun t ht => by omega
  refine swap_step z u n1 n2 (len S.x c.S) (len S.x c.F) k z_adj z_inj u_adj u_inj
    (z_0.trans u_0.symm) ?_ ?_ ?_ (by omega) w1 w2 (by omega) (by omega) (by omega) (by omega)
    (by omega)
  · -- the common end
    intro t ht
    have e1 : n1 - t = len S.x (c.z1.take m1) + (len S.x c.S - t) := by omega
    have e2 : n2 - t = len S.x (c.z2.take m2) + (len S.x c.S - t) := by omega
    rw [hz, hu, e1, e2, S.zw_drop, S.zw_drop, ← hS1, ← hS2]
  · -- the first part of `z` misses `u`
    intro i hi1 hi2 j hj he
    have hiF : i < n1 := by omega
    obtain ⟨t, ht, o, ho, h1, h2⟩ := zw_decode S.x S.dpt (S.vtx t0) c.z1 i hiF
    obtain ⟨t', ht', o', ho', h1', h2'⟩ := zw_decode S.x S.dpt (S.vtx t0) c.z2 j hj
    have htf : t < c.f := by
      by_contra hc
      have := len_take_mono S.x c.z1 (show c.f ≤ t by omega)
      omega
    have hδF := hFmem t htf
    have hδ := c1.2.1 _ (getD_mem'' ht)
    have hε := c2.2.1 _ (getD_mem'' ht')
    rw [hz, hu, h1, h1'] at he
    rcases Nat.eq_zero_or_pos o with rfl | hpo <;> rcases Nat.eq_zero_or_pos o' with rfl | hpo'
    · rw [S.dpt_start hδ, S.dpt_start hε] at he
      have htl := S.vtx_inj (tl_lt hπ hδ) (tl_lt hπ hε) he
      have ht1 : 1 ≤ t := by
        by_contra h0
        rw [show t = 0 by omega] at h2
        simp [len_nil] at h2; omega
      refine v11 _ ?_ (List.mem_map.mpr ⟨_, getD_mem'' ht', htl.symm⟩)
      have := mem_drop_one (l := c.F) ht1 (by unfold Cfg.F; simp only [List.length_take]; omega)
      rwa [Cfg.F, getD_take' htf] at this
    · rw [S.dpt_start hδ] at he
      exact S.dpt_int hε hpo' ho' (he ▸ S.vtx_W (tl_lt hπ hδ))
    · rw [S.dpt_start hε] at he
      exact S.dpt_int hδ hpo ho (he.symm ▸ S.vtx_W (tl_lt hπ hε))
    · have := (S.dpt_inj hδ hε hpo ho hpo' ho' he).1
      exact v10 _ hδF (List.mem_map.mpr ⟨_, getD_mem'' ht', this.symm⟩)
  · -- the second vertices differ
    obtain ⟨δ0, l1, hl1⟩ : ∃ δ0 l, c.z1 = δ0 :: l := by
      cases h : c.z1 with
      | nil => rw [h] at c1; simp at c1
      | cons a l => exact ⟨a, l, rfl⟩
    obtain ⟨ε0, l2, hl2⟩ : ∃ ε0 l, c.z2 = ε0 :: l := by
      cases h : c.z2 with
      | nil => rw [h] at c2; simp at c2
      | cons a l => exact ⟨a, l, rfl⟩
    rw [z_1, u_1, hl1, hl2]
    simp only [List.headD_cons]
    have hδ := c1.2.1 δ0 (by rw [hl1]; simp)
    have hε := c2.2.1 ε0 (by rw [hl2]; simp)
    have hδF : δ0 ∈ c.F := by
      have := hFmem 0 (by omega); rwa [hl1] at this
    have hne : δ0 / 2 ≠ ε0 / 2 := by
      intro h; exact v10 δ0 hδF (List.mem_map.mpr ⟨ε0, by rw [hl2]; simp, h.symm⟩)
    have xd := S.x_pos (g := δ0 / 2) (by omega)
    have xe := S.x_pos (g := ε0 / 2) (by omega)
    intro he
    rcases Nat.lt_or_ge 1 (S.x (δ0 / 2)) with a1 | a1 <;>
      rcases Nat.lt_or_ge 1 (S.x (ε0 / 2)) with b1 | b1
    · exact hne (S.dpt_inj hδ hε one_pos a1 one_pos b1 he).1
    · have : S.x (ε0 / 2) = 1 := by omega
      have e2 := S.dpt_end hε; rw [this] at e2
      exact S.dpt_int hδ one_pos a1 (by rw [he, e2]; exact S.vtx_W (hd_lt hπ hε))
    · have : S.x (δ0 / 2) = 1 := by omega
      have e2 := S.dpt_end hδ; rw [this] at e2
      exact S.dpt_int hε one_pos b1 (by rw [← he, e2]; exact S.vtx_W (hd_lt hπ hδ))
    · have xd1 : S.x (δ0 / 2) = 1 := by omega
      have xe1 : S.x (ε0 / 2) = 1 := by omega
      have h00 : S.dpt δ0 0 = S.dpt ε0 0 := by
        rw [S.dpt_start hδ, S.dpt_start hε]
        have e1 := ht0; have e2 := v7
        rw [hl1] at e1; rw [hl2] at e2
        simp only [List.headD_cons] at e1 e2
        rw [← e1, ← e2]
      have := S.edge1_inj (by omega) (by omega) xd1 xe1
        (by rw [← S.dpt_edge1 xd1, ← S.dpt_edge1 xe1, h00, he])
      exact hne this

end Sit

/-! ## The reduction to the chord model -/

/-- If every admissible choice of lengths in the chord model with `s` common vertices has a
configuration that works, two such cycles give two different `k`-paths with the same ends. -/
theorem winter_of_models {V : Type} (G : SimpleGraph V) (k : ℕ) (a b : V) (C : G.Walk a a)
    (D : G.Walk b b) (hC : C.IsCycle) (hD : D.IsCycle) (hCl : C.length = k + 1)
    (hDl : D.length = k + 1) (hdisj : ∀ e ∈ C.edges, e ∉ D.edges)
    (h1 : 1 ≤ {v | v ∈ C.support ∧ v ∈ D.support}.ncard)
    (hmod : ∀ s, s = {v | v ∈ C.support ∧ v ∈ D.support}.ncard → ∀ t : List ℕ,
      t.length = s - 1 → (∀ e ∈ t, e < s) → (0 :: t).Nodup → ∀ x : ℕ → ℕ,
      admissible s (0 :: t) x → ∃ c, valid s (0 :: t) c = true ∧ works s x c) :
    ∃ (u v : V) (p q : G.Walk u v), p.IsPath ∧ q.IsPath ∧ p.length = k ∧ q.length = k ∧
      p ≠ q := by
  obtain ⟨c0, hc0⟩ := Set.nonempty_of_ncard_ne_zero (s := {v | v ∈ C.support ∧ v ∈ D.support})
    (by omega)
  obtain ⟨r, hr, hrc⟩ := cyc_surj C hC hc0.1
  obtain ⟨r', hr', hrc'⟩ := cyc_surj D hD hc0.2
  have e1 : rot C r 0 = c0 := by simpa [rot] using hrc
  have e2 : rot D r' 0 = c0 := by simpa [rot] using hrc'
  let S : Sit G := ⟨a, b, C, D, r, r', {v | v ∈ C.support ∧ v ∈ D.support}, hC, hD,
    hDl.trans hCl.symm, hdisj, fun v => Iff.rfl, hr, hr', e1.trans e2.symm, e1 ▸ hc0⟩
  have hπ := S.pi_perm
  have hpe := S.pi_eq
  obtain ⟨hl, hv, hnd⟩ := isPermN_spec hπ
  rw [hpe] at hl hv hnd
  obtain ⟨c, hcv, hcw⟩ := hmod S.s rfl _ (by simp at hl ⊢) (fun e he => hv e (List.mem_cons_of_mem 0 he))
    hnd S.x (hpe ▸ S.adm)
  rw [← hpe] at hcv
  exact S.paths_of_cfg k hCl c hcv hcw

end WinterSix
