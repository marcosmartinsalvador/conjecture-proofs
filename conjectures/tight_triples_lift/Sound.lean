import conjectures.tight_triples_lift.Statement
import conjectures.tight_triples_lift.Check

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem separate {x y : Nat} (h : combine x y ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ x &&& y = 0 ∧ combine x y = x ||| y := by
  by_cases a : x &&& y = 0
  · have hx : x ≠ 0 := by
      intro hx
      subst x
      simp [combine] at h
    have hy : y ≠ 0 := by
      intro hy
      subst y
      simp [combine] at h
    exact ⟨hx, hy, a, by simp [combine, a, hx, hy]⟩
  · simp [combine, a] at h

theorem noOverlap {x y i : Nat} (h : x &&& y = 0)
    (hx : x.testBit i) (hy : y.testBit i) : False := by
  have e := congrArg (fun z : Nat => z.testBit i) h
  simp [Nat.testBit_and, hx, hy] at e

theorem scanned (f : Nat → Nat) (k : Nat) (h : collectCodes f k ≠ 0) :
    (∀ i ≤ k, (collectCodes f k).testBit (f i + 1)) ∧
    ∀ i ≤ k, ∀ j ≤ k, f i = f j → i = j := by
  induction k with
  | zero =>
    constructor
    · intro i hi
      have : i = 0 := by omega
      subst i
      simp [collectCodes, Nat.shiftLeft_eq]
    · intros
      omega
  | succ k ih =>
    let x := 1 <<< (f (k+1) + 1)
    change combine x (collectCodes f k) ≠ 0 at h
    obtain ⟨_, hy, hd, he⟩ := separate h
    obtain ⟨bits, uniq⟩ := ih hy
    have hx : x.testBit (f (k+1) + 1) := by
      simp [x, Nat.shiftLeft_eq]
    have fresh : ∀ i ≤ k, f (k+1) ≠ f i := by
      intro i hi eq
      apply noOverlap hd hx
      rw [eq]
      exact bits i hi
    constructor
    · intro i hi
      change (combine x (collectCodes f k)).testBit (f i + 1) = true
      rw [he, Nat.testBit_or]
      by_cases last : i = k+1
      · simp [last, hx]
      · simp [bits i (by omega)]
    · intro i hi j hj eq
      by_cases hi' : i = k+1
      · by_contra ht
        exact fresh j (by omega) (hi' ▸ eq)
      by_cases hj' : j = k+1
      · exact (fresh i (by omega) (hj' ▸ eq.symm)).elim
      exact uniq i (by omega) j (by omega) eq

theorem rowOK {n r : Nat} (h : rowCode n r ≠ 0) :
    collectCodes (vertex n r) (n-1) ≠ 0 ∧
    rowCode n r = collectCodes (winCode n r) (n-1) := by
  by_cases hv : collectCodes (vertex n r) (n-1) = 0
  · simp [rowCode, hv] at h
  · exact ⟨hv, by simp [rowCode, hv]⟩

theorem present {n : Nat} {rows : List Nat} (h : batch n rows ≠ 0)
    (i : Nat) (hi : i < rows.length) :
    rowCode n rows[i] ≠ 0 ∧
    ∀ j < n, (batch n rows).testBit (winCode n rows[i] j + 1) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    change combine (rowCode n r) (batch n rs) ≠ 0 at h
    obtain ⟨hx, hy, _, he⟩ := separate h
    change batch n (r :: rs) = _ at he
    rw [he]
    cases i with
    | zero =>
      refine ⟨hx, fun j hj => ?_⟩
      have hw := (rowOK hx).2
      rw [Nat.testBit_or, Bool.or_eq_true]
      left
      rw [hw] at hx ⊢
      exact (scanned _ _ hx).1 j (by omega)
    | succ i =>
      obtain ⟨hr, bits⟩ := ih hy i (by simpa using hi)
      refine ⟨hr, fun j hj => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr (bits j hj)

theorem rowsUnique {n : Nat} {rows : List Nat} (h : batch n rows ≠ 0)
    (i k : Nat) (hi : i < rows.length) (hk : k < rows.length)
    (j l : Nat) (hj : j < n) (hl : l < n)
    (eq : winCode n rows[i] j = winCode n rows[k] l) : i = k := by
  induction rows generalizing i k with
  | nil => simp at hi
  | cons r rs ih =>
    change combine (rowCode n r) (batch n rs) ≠ 0 at h
    obtain ⟨hx, hy, hd, _⟩ := separate h
    have front : ∀ a < n, (rowCode n r).testBit (winCode n r a + 1) := by
      have hw := (rowOK hx).2
      rw [hw] at hx ⊢
      intro a ha
      exact (scanned _ _ hx).1 a (by omega)
    cases i <;> cases k
    · rfl
    · rename_i k
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
      apply False.elim
      apply noOverlap hd (front j hj)
      rw [eq]
      exact (present hy k (by simpa using hk)).2 l hl
    · rename_i i
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
      apply False.elim
      apply noOverlap hd (front l hl)
      rw [← eq]
      exact (present hy i (by simpa using hi)).2 j hj
    · rename_i i k
      exact congrArg Nat.succ (ih hy i k (by simpa using hi) (by simpa using hk) eq)

theorem keySymm {n : Nat} (a b c d e f : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ({a,b,c} : Finset (Fin n)) = {d,e,f}) :
    rankTriple a b c = rankTriple d e f := by
  have ha : a ∈ ({d,e,f} : Finset (Fin n)) := h ▸ (by simp : a ∈ ({a,b,c} : Finset (Fin n)))
  have hb : b ∈ ({d,e,f} : Finset (Fin n)) := h ▸ (by simp : b ∈ ({a,b,c} : Finset (Fin n)))
  have hc : c ∈ ({d,e,f} : Finset (Fin n)) := h ▸ (by simp : c ∈ ({a,b,c} : Finset (Fin n)))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  have hp : (min a.val (min b.val c.val), max a.val (max b.val c.val), a.val+b.val+c.val) =
            (min d.val (min e.val f.val), max d.val (max e.val f.val), d.val+e.val+f.val) := by
    simp only [Prod.mk.injEq]
    omega
  have sm : ∀ a b, smaller a b = min a b := by
    intro x y
    by_cases h : x ≤ y
    · simp [smaller, h]
    · simp [smaller, h, min_eq_right (by omega : y ≤ x)]
  have lg : ∀ a b, larger a b = max a b := by
    intro x y
    by_cases h : x ≤ y
    · simp [larger, h]
    · simp [larger, h, max_eq_left (by omega : y ≤ x)]
  simp only [Prod.mk.injEq] at hp
  have add : Nat.add (Nat.add a b) c = Nat.add (Nat.add d e) f := hp.2.2
  simp only [rankTriple, sm, lg, add, hp.1, hp.2.1]

section
variable {n : Nat} [NeZero n] {rows : List Nat}

def atPos (n : Nat) [NeZero n] (r : Nat) (j : Fin n) : Fin n :=
  ⟨vertex n r j.val, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem atPlus (r : Nat) (j : Fin n) (t : Nat) :
    (atPos n r (j + Fin.ofNat n t)).val = vertex n r (j.val+t) := by
  simp only [atPos, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
  have red : ∀ i, vertex n r (i % n) = vertex n r i := by
    intro i
    unfold vertex
    have hh : Nat.mod (i % n) n = Nat.mod i n := Nat.mod_mod i n
    rw [hh]
  exact red _

theorem checkSound (hn : 5 ≤ n) (h : batch n rows ≠ 0)
    (count : rows.length * n = Nat.choose n 3) : Tight n := by
  let c := fun (i : Fin rows.length) => atPos n rows[i.val]
  have bij : ∀ i, Function.Bijective (c i) := by
    intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro a b eq
    have hu := (rowOK (present h i.val i.isLt).1).1
    exact Fin.ext ((scanned _ _ hu).2 a.val (by omega) b.val (by omega) (congrArg Fin.val eq))
  have distinct (i : Fin rows.length) (j : Fin n) :
      c i j ≠ c i (j+1) ∧ c i j ≠ c i (j+2) ∧ c i (j+1) ≠ c i (j+2) := by
    have h1 : (j + 1).val = (j.val + 1) % n := by
      change (j.val + 1 % n) % n = _
      rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have h2 : (j + 2).val = (j.val + 2) % n := by
      change (j.val + 2 % n) % n = _
      rw [Nat.mod_eq_of_lt (by omega : 2 < n)]
    have modSmall : ∀ x < 2*n, x % n = if x < n then x else x-n := by
      intro x hx
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [modSmall _ (by omega)] at h1 h2
    refine ⟨(bij i).1.ne ?_, (bij i).1.ne ?_, (bij i).1.ne ?_⟩
    all_goals split at h1 <;> split at h2 <;> omega
  let w := fun q : Fin rows.length × Fin n =>
    ({c q.1 q.2, c q.1 (q.2+1), c q.1 (q.2+2)} : Finset (Fin n))
  have key (i : Fin rows.length) (j : Fin n) :
      rankTriple (c i j) (c i (j+1)) (c i (j+2)) = winCode n rows[i.val] j.val := by
    exact congrArg₂ (rankTriple (c i j)) (atPlus _ j 1) (atPlus _ j 2)
  have inj : Function.Injective w := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    obtain ⟨h₁,h₂,h₃⟩ := distinct i j
    have he := keySymm _ _ _ (c k l) (c k (l+1)) (c k (l+2)) h₁ h₂ h₃ eq
    rw [key, key] at he
    have hik : i = k := Fin.ext (rowsUnique h _ _ i.isLt k.isLt _ _ j.isLt l.isLt he)
    subst k
    have hr := (present h i.val i.isLt).1
    have hw := (rowOK hr).2
    rw [hw] at hr
    have hjl : j = l := Fin.ext ((scanned _ _ hr).2 j.val (by omega) l.val (by omega) he)
    rw [hjl]
  have cover : Finset.univ.image w = (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro T ht
      obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨h₁,h₂,h₃⟩ := distinct i j
      rw [Finset.mem_powersetCard_univ]
      simp [w, h₁, h₂, h₃]
    · rw [Finset.card_image_of_injective _ inj, Finset.card_powersetCard]
      simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
      exact count.ge
  refine ⟨rows.length, c, bij, ?_⟩
  intro T hT
  have mem : T ∈ Finset.univ.image w := by
    rw [cover, Finset.mem_powersetCard_univ]
    exact hT
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp mem
  exact ⟨p, hp.symm, fun q hq => inj (hq.symm.trans hp.symm)⟩
end
