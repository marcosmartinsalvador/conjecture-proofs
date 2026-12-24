import conjectures.winter_cycles_six.Sym

/-!
# Covering every case

The computer data lists a few chord patterns and, for each, some classes of parities. Here we
check that every pattern is a relabelling of a listed one, and every parity vector is mapped by
a symmetry of its pattern onto a listed class.
-/

namespace WinterSix

/-! ## Unpacking data: a number read as bytes, lowest first, each value in base 128 with a
continuation bit -/

/-- Read `k` bytes of `n`; `acc` and `mul` carry a value that is not finished. -/
def unpackV (k : ℕ) (tl : List ℕ) : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ) (fun _ _ _ => tl)
    (fun _ ih n acc mul =>
      cond (Nat.blt (Nat.mod n 256) 128)
        (Nat.add acc (Nat.mul (Nat.mod n 256) mul) :: ih (Nat.div n 256) 0 1)
        (ih (Nat.div n 256) (Nat.add acc (Nat.mul (Nat.sub (Nat.mod n 256) 128) mul))
          (Nat.mul mul 128))) k

def unpackAll : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (k, n) :: r => unpackV k (unpackAll r) n 0 1

/-! ## All lists of a given length -/

/-- All lists of length `m` with entries below `n`. -/
def allLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, n => (List.range n).flatMap (fun a => (allLists m n).map (a :: ·))

theorem mem_allLists : ∀ (m n : ℕ) (l : List ℕ), l ∈ allLists m n ↔ l.length = m ∧ ∀ a ∈ l, a < n
  | 0, n, l => by cases l <;> simp [allLists]
  | m + 1, n, [] => by simp [allLists]
  | m + 1, n, a :: l => by
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        mem_allLists m n, List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, l', ⟨hl1, hl2⟩, rfl, rfl⟩
        exact ⟨by omega, hb, hl2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, h2, l, ⟨by omega, h3⟩, rfl, rfl⟩

/-! ## Lists as numbers, and sets of them as bits -/

/-- The list read as digits in base `b`, lowest first. -/
def numD (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.add a (Nat.mul b (numD b l))

theorem numD_inj (b : ℕ) : ∀ (l m : List ℕ), l.length = m.length → (∀ a ∈ l, a < b) →
    (∀ a ∈ m, a < b) → numD b l = numD b m → l = m
  | [], [], _, _, _, _ => rfl
  | a :: l, c :: m, hlen, hl, hm, he => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.mem_cons, forall_eq_or_imp] at hl hm
      simp only [numD, Nat.add_eq, Nat.mul_eq] at he
      have h1 : a = c := by
        have := congrArg (· % b) he
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl.1, Nat.mod_eq_of_lt hm.1] at this
        exact this
      subst h1
      have hb : 0 < b := by omega
      have h2 : numD b l = numD b m := by
        have := Nat.add_left_cancel he
        exact Nat.eq_of_mul_eq_mul_left hb this
      rw [numD_inj b l m hlen hl.2 hm.2 h2]

/-- The set of the numbers of the lists `ks`, as bits. -/
def bset (b : ℕ) (ks : List (List ℕ)) : ℕ :=
  ks.foldr (fun k acc => Nat.lor acc (Nat.pow 2 (numD b k))) 0

theorem mem_of_testBit (b : ℕ) : ∀ (ks : List (List ℕ)) (n : ℕ), (bset b ks).testBit n = true →
    ∃ k ∈ ks, numD b k = n
  | [], n, h => by simp [bset] at h
  | k :: ks, n, h => by
      simp only [bset, List.foldr_cons] at h
      change ((bset b ks) ||| 2 ^ numD b k).testBit n = true at h
      rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow] at h
      rcases h with h | h
      · obtain ⟨k', hk', he⟩ := mem_of_testBit b ks n h
        exact ⟨k', List.mem_cons_of_mem k hk', he⟩
      · exact ⟨k, List.mem_cons_self, of_decide_eq_true h⟩

/-! ## Parity classes -/

theorem getD_mem' {α : Type} {l : List α} {i : ℕ} (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

/-- The parity vector pulled back along a symmetry. -/
def pullV (s : ℕ) (A : Relab) (p : List ℕ) : List ℕ :=
  (List.range (2 * s)).map (fun e => p.getD (A.cm.getD e 0) 0)

def covLoop (s B : ℕ) (auts : List Relab) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | p :: ps, w :: ws =>
      (!Nat.beq (Nat.mod p.sum 2) 0 ||
        (Nat.blt w auts.length && B.testBit (numD 2 (pullV s (auts.getD w default) p)))) &&
      covLoop s B auts ps ws
  | _ :: _, [] => false

theorem covLoop_sound (s B : ℕ) (auts : List Relab) : ∀ (ps : List (List ℕ)) (W : List ℕ),
    covLoop s B auts ps W = true → ∀ p ∈ ps, p.sum % 2 = 0 →
      ∃ A ∈ auts, B.testBit (numD 2 (pullV s A p)) = true
  | [], _, _, p, hp, _ => by simp at hp
  | q :: ps, w :: ws, h, p, hp, hpar => by
      simp only [covLoop, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Nat.blt_eq] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases h.1 with h1 | ⟨h1, h2⟩
        · have : Nat.beq (Nat.mod p.sum 2) 0 = true := by
            rw [show Nat.mod p.sum 2 = 0 from hpar]; rfl
          rw [this] at h1; exact absurd h1 (by decide)
        · exact ⟨_, getD_mem' _ h1, h2⟩
      · exact covLoop_sound s B auts ps ws h.2 p hp hpar
  | _ :: _, [], h, _, _, _ => by simp [covLoop] at h

/-- Every parity vector with even sum is a symmetric image of a listed class. -/
def covOK (s : ℕ) (π : List ℕ) (auts : List Relab) (keys : List (List ℕ)) (W : List ℕ) : Bool :=
  auts.all (fun A => relabOK s π π A) &&
  keys.all (fun k => Nat.beq k.length (2 * s) && k.all (fun b => Nat.blt b 2)) &&
  covLoop s (bset 2 keys) auts (allLists (2 * s) 2) W

theorem sum_mod_two (x : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map (fun e => x e % 2)).sum % 2 = (l.map x).sum % 2
  | [] => rfl
  | a :: l => by
      have ih := sum_mod_two x l
      simp only [List.map_cons, List.sum_cons]
      omega

theorem cov_sound {s : ℕ} {π : List ℕ} {auts : List Relab} {keys : List (List ℕ)} {W : List ℕ}
    (h : covOK s π auts keys W = true) (x : ℕ → ℕ) (hx : admissible s π x) :
    ∃ A, relabOK s π π A = true ∧ ∃ k ∈ keys, hasPar s k (A.pull x) := by
  simp only [covOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨ha, hk⟩, hc⟩ := h
  set p := (List.range (2 * s)).map (fun e => x e % 2) with hpdef
  have hpm : p ∈ allLists (2 * s) 2 := by
    rw [mem_allLists]
    refine ⟨by simp [p], ?_⟩
    intro a ha'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha'
    omega
  have hpget : ∀ j < 2 * s, p.getD j 0 = x j % 2 := by
    intro j hj; rw [hpdef, List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have hps : p.sum % 2 = 0 := by
    have h2 := hx.2.1
    unfold sumL at h2
    rw [hpdef, sum_mod_two, show 2 * s = s + s by omega, List.range_add, List.map_append,
      List.sum_append]
    simp only [List.map_map, Function.comp_def] at h2 ⊢
    omega
  obtain ⟨A, hA, hbit⟩ := covLoop_sound s _ auts _ W hc p hpm hps
  obtain ⟨k, hk', hke⟩ := mem_of_testBit 2 keys _ hbit
  have hAok := ha A hA
  have hlenk := (hk k hk').1
  have hkv : k = pullV s A p := by
    refine numD_inj 2 k _ (by simp [pullV, hlenk]) (hk k hk').2 ?_ hke
    intro a ha'
    simp only [pullV, List.mem_map, List.mem_range] at ha'
    obtain ⟨e, he, rfl⟩ := ha'
    rw [hpget _ (cm_lt hAok he)]; omega
  refine ⟨A, hAok, k, hk', ?_⟩
  intro e he
  have hlen : e < (pullV s A p).length := by simp [pullV]; omega
  rw [hkv, List.getD_eq_getElem _ _ hlen]
  simp only [pullV, Relab.pull, List.getElem_map, List.getElem_range]
  rw [hpget _ (cm_lt hAok he)]

/-! ## One pattern -/

def tblOK (s : ℕ) (π : List ℕ) (tbl : List ℕ) : Bool :=
  (readTable tbl).all (fun cp => valid s π cp.c)

def clsOK (s : ℕ) (π : List ℕ) (tbl : List ℕ) (cls : List (List ℕ × List ℕ)) : Bool :=
  cls.all (fun q => classOK s π (readTable tbl) q.1 q.2)

theorem clsOK_append {s : ℕ} {π tbl : List ℕ} {c1 c2 : List (List ℕ × List ℕ)}
    (h1 : clsOK s π tbl c1 = true) (h2 : clsOK s π tbl c2 = true) :
    clsOK s π tbl (c1 ++ c2) = true := by
  simp only [clsOK, List.all_append, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩

theorem pat_sound {s : ℕ} {π tbl : List ℕ} {cls : List (List ℕ × List ℕ)} {auts : List Relab}
    {W : List ℕ} (ht : tblOK s π tbl = true) (hc : clsOK s π tbl cls = true)
    (hcov : covOK s π auts (cls.map Prod.fst) W = true) (x : ℕ → ℕ) (hx : admissible s π x) :
    ∃ c, valid s π c = true ∧ works s x c := by
  obtain ⟨A, hA, k, hk, hkx⟩ := cov_sound hcov x hx
  have hx' := admissible_pull hA x hx
  simp only [clsOK, List.all_eq_true] at hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  obtain ⟨c, hv, hw⟩ := classOK_sound (readTable_wf tbl) ht (hc q hq) (A.pull x) hx' hkx
  exact ⟨A.cfg c, valid_map hA hv, works_map hA x hx.2.1 c hw⟩

/-! ## Every pattern -/

/-- Every list `0 :: t` that is a permutation is a relabelling of a listed pattern. -/
def normOK (s : ℕ) (pats : List (List ℕ)) (tbl : List (List ℕ × ℕ × Relab)) : Bool :=
  tbl.all (fun q => Nat.blt q.2.1 pats.length && relabOK s (pats.getD q.2.1 []) (0 :: q.1) q.2.2) &&
  (allLists (s - 1) s).all (fun t => !nodupN (0 :: t) ||
    (bset s (tbl.map (·.1))).testBit (numD s t))

theorem norm_sound {s : ℕ} {pats : List (List ℕ)} {tbl : List (List ℕ × ℕ × Relab)}
    (h : normOK s pats tbl = true) (t : List ℕ) (ht : t.length = s - 1) (hlt : ∀ a ∈ t, a < s)
    (hnd : (0 :: t).Nodup) : ∃ π' ∈ pats, ∃ R, relabOK s π' (0 :: t) R = true := by
  simp only [normOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hm : t ∈ allLists (s - 1) s := (mem_allLists _ _ _).mpr ⟨ht, hlt⟩
  rcases h2 t hm with h3 | h3
  · rw [← Bool.not_eq_true, nodupN_iff] at h3; exact absurd hnd h3
  · obtain ⟨k, hk, hke⟩ := mem_of_testBit s _ _ h3
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hq1, hq2⟩ := h1 q hq
    obtain ⟨hl, hv, _⟩ := isPermN_spec (relabOK_spec hq2).2.1
    have hqt : q.1 = t := by
      refine numD_inj s _ _ (by simp at hl; omega) (fun a ha => hv a (List.mem_cons_of_mem 0 ha))
        hlt hke
    rw [← hqt]
    exact ⟨_, getD_mem' _ hq1, q.2.2, hq2⟩

theorem model_of {s : ℕ} {pats : List (List ℕ)} {tbl : List (List ℕ × ℕ × Relab)}
    (hpats : ∀ π' ∈ pats, ∀ x, admissible s π' x → ∃ c, valid s π' c = true ∧ works s x c)
    (hn : normOK s pats tbl = true) (t : List ℕ) (ht : t.length = s - 1) (hlt : ∀ a ∈ t, a < s)
    (hnd : (0 :: t).Nodup) (x : ℕ → ℕ) (hx : admissible s (0 :: t) x) :
    ∃ c, valid s (0 :: t) c = true ∧ works s x c := by
  obtain ⟨π', hπ', R, hR⟩ := norm_sound hn t ht hlt hnd
  obtain ⟨c, hv, hw⟩ := hpats π' hπ' (R.pull x) (admissible_pull hR x hx)
  exact ⟨R.cfg c, valid_map hR hv, works_map hR x hx.2.1 c hw⟩

end WinterSix
