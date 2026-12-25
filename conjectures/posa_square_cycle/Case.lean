import Mathlib.Data.List.GetD
import conjectures.posa_square_cycle.Walk

/-!
**From the checks to the theorem of one case**: clauses are good, rows are right.
-/

namespace Posa.Cert

open Finset Classical

section
variable {Y : ℕ → Prop} {N : ℕ}

theorem pk_list {vs : List ℕ} (h : ∀ v ∈ vs, v < N) :
    pk N (fun v => vs.count v) = (vs.map dig).sum := by
  induction vs with
  | nil => simp [pk]
  | cons a vs ih =>
    have e : (fun v => (a :: vs).count v) = fun v => (if v = a then 1 else 0) + vs.count v := by
      funext v
      rw [List.count_cons, add_comm]
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    rw [e, pk_add, pk_one (h a List.mem_cons_self), ih fun v hv => h v (List.mem_cons_of_mem _ hv)]
    simp

theorem sy_list {vs : List ℕ} (h : ∀ v ∈ vs, v < N) :
    sy Y N (fun v => vs.count v) = vs.countP (fun v => Y v) := by
  induction vs with
  | nil => simp [sy]
  | cons a vs ih =>
    have e : (fun v => (a :: vs).count v) = fun v => (if v = a then 1 else 0) + vs.count v := by
      funext v
      rw [List.count_cons, add_comm]
      by_cases hv : v = a
      · subst hv; simp
      · simp [hv, Ne.symm hv]
    rw [e, sy_add, sy_one (h a List.mem_cons_self), ih fun v hv => h v (List.mem_cons_of_mem _ hv),
      List.countP_cons, add_comm]
    simp

end

variable {V : Type*} {G : SimpleGraph V} {n m s t lo : ℕ} {f : ℕ → V}

theorem unp_len (k : ℕ) : ∀ C, (unp k C).length = k := by
  induction k with
  | zero => intro C; rfl
  | succ k ih => intro C; change (unp k (C / 32)).length + 1 = _; rw [ih]

theorem sq_wrap (a b : ℕ) (u : List ℕ) (h : SqP G ((a :: b :: (u ++ [a, b])).map f)) :
    SqP G ((a :: b :: u).map f ++ ((a :: b :: u).map f).take 2) := by
  simpa [-sqP_cons] using h

theorem mod_ne' {c s t : ℕ} (h1 : s < t) (h2 : t < s + c) : s % c ≠ t % c := fun e => by
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h1.le).1 e)
  omega

theorem near_true {n s t x y : ℕ} (h : near n s t x y = true) :
    ((y + n - x) % n = 1 ∨ (y + n - x) % n = 2 ∨ (y + n - x) % n + 1 = n ∨
      (y + n - x) % n + 2 = n) ∧ ¬ (x = s ∧ y = t) ∧ ¬ (x = t ∧ y = s) := by
  change nearE n ((y + n - x) % n) x y s t = true at h
  generalize (y + n - x) % n = e at h ⊢
  unfold nearE at h
  obtain ⟨h1, h2⟩ := cond_true h
  constructor
  · by_contra hc
    push Not at hc
    have hb : ∀ a b : ℕ, a ≠ b → Nat.beq a b = false := fun a b h => by
      rw [← Bool.not_eq_true]; exact fun h' => h (Nat.eq_of_beq_eq_true h')
    rw [hb _ _ hc.1, hb _ _ hc.2.1, hb _ _ hc.2.2.1, hb _ _ hc.2.2.2] at h1
    exact Bool.false_ne_true h1
  · constructor
    · rintro ⟨rfl, rfl⟩
      simp at h2
    · rintro ⟨rfl, rfl⟩
      simp at h2
      simp [h2] at h2

theorem sqP_idx {l : List ℕ} (h : SqP G (l.map f)) :
    (∀ i, i + 1 < l.length → G.Adj (f (l.getD i 0)) (f (l.getD (i + 1) 0))) ∧
    (∀ i, i + 2 < l.length → G.Adj (f (l.getD i 0)) (f (l.getD (i + 2) 0))) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      have ih' := ih (sqP_tail h)
      have hab : G.Adj (f a) (f b) := by
        cases l with
        | nil => exact h
        | cons c l => exact h.1
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using hab
        | succ i => simpa using ih'.1 i (by simpa using hi)
      · cases i with
        | zero =>
          cases l with
          | nil => simp at hi
          | cons c l => simpa using h.2.1
        | succ i => simpa using ih'.2 i (by simp at hi ⊢; omega)

/-- a cycle through all points with one missing pair, two places apart, seen from place `n - 2` -/
theorem round_of_skip {a b : ℕ} {u : List ℕ} (hn : (a :: b :: u).length = n) (h6 : 6 ≤ n)
    (h : SqP G ((a :: b :: (u ++ [a])).map f)) :
    Round G n 1 3 (fun i => f ((a :: b :: u).getD ((i + n - 2) % n) 0)) := by
  obtain ⟨h1, h2⟩ := sqP_idx h
  have hl : (a :: b :: (u ++ [a])).length = n + 1 := by simp at hn ⊢; omega
  rw [hl] at h1 h2
  have e : ∀ i, i ≤ n → (a :: b :: (u ++ [a])).getD i 0 = (a :: b :: u).getD (i % n) 0 := by
    intro i hi
    rw [show a :: b :: (u ++ [a]) = (a :: b :: u) ++ [a] by simp]
    rcases hi.lt_or_eq with h | rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt h,
        List.getElem?_append_left (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hn]
      simp
  have a1 : ∀ i j, i < n → j < n → (j = i + 1 ∨ j + n = i + 1) →
      G.Adj (f ((a :: b :: u).getD i 0)) (f ((a :: b :: u).getD j 0)) := by
    intro i j hi hj hij
    have := h1 i (by omega)
    rw [e i (by omega), e (i + 1) (by omega), Nat.mod_eq_of_lt hi] at this
    rcases hij with rfl | h
    · rwa [Nat.mod_eq_of_lt hj] at this
    · rwa [show i + 1 = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at this
  have a2 : ∀ i j, i + 1 < n → j < n → (j = i + 2 ∨ j + n = i + 2) →
      G.Adj (f ((a :: b :: u).getD i 0)) (f ((a :: b :: u).getD j 0)) := by
    intro i j hi hj hij
    have := h2 i (by omega)
    rw [e i (by omega), e (i + 2) (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rcases hij with rfl | h
    · rwa [Nat.mod_eq_of_lt hj] at this
    · rwa [show i + 2 = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at this
  have md : ∀ p, p < n → ((p + n - 2) % n = p + n - 2 ∧ p < 2) ∨ ((p + n - 2) % n = p - 2 ∧ 2 ≤ p) := by
    intro p hp
    rcases lt_or_ge p 2 with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt (by omega), h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [show p + n - 2 = p - 2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  intro p q hp hq hnear
  obtain ⟨n1, n2, n3⟩ := near_true hnear
  have me : ((q + n - p) % n = q + n - p ∧ q < p) ∨ ((q + n - p) % n = q - p ∧ p ≤ q) := by
    rcases lt_or_ge q p with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt (by omega), h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [show q + n - p = q - p + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have lp : (p + n - 2) % n < n := Nat.mod_lt _ (by omega)
  have lq : (q + n - 2) % n < n := Nat.mod_lt _ (by omega)
  generalize (q + n - p) % n = E at n1 me
  have := md p hp
  have := md q hq
  dsimp only
  generalize (p + n - 2) % n = P at *
  generalize (q + n - 2) % n = Q at *
  rcases n1 with rfl | rfl | h3 | h3
  · exact a1 P Q lp lq (by omega)
  · exact a2 P Q (by omega) lq (by omega)
  · exact (a1 Q P lq lp (by omega)).symm
  · exact (a2 Q P (by omega) lp (by omega)).symm

theorem ck_sound {al : Bool} {one H X D : ℕ} (hone : one = pk (n * m) fun _ => 1)
    (hH : H = pk (n * m) fun _ => 2 ^ 23) (hlo : 2 ≤ lo) (hn : lo < n) (h6 : 6 ≤ n)
    (hG : Round G n s t f) (hf : ∀ x y, x < n → y < n → f x = f y → x = y)
    (hlong : ∀ l, SqCyc G l → l.length ≤ lo)
    (hal : al = true → ∀ g : ℕ → V, (∀ x y, x < n → y < n → g x = g y → x = y) →
      Round G n 1 3 g → G.Adj (g 1) (g 3))
    (h : ck al n m s t lo one H (expd X) D = true) :
    Good (Y G n f) (n * m) (expd X + 2 ^ (24 * (n * m))) := by
  generalize expd X = M at h ⊢
  obtain ⟨h1, h⟩ := cond_true h
  obtain ⟨h2, h⟩ := cond_true h
  obtain ⟨h3, h5⟩ := cond_true h
  -- the length
  have hlen3 : lo + 1 ≤ D % 32 ∧
      (Nat.beq (Nat.div (Nat.mod D 64) 32) 1 = true → al = true ∧ D % 32 = n) := by
    generalize Nat.beq (Nat.div (Nat.mod D 64) 32) 1 = fl at h1
    cases fl with
    | true =>
      obtain ⟨h1, h2⟩ := cond_true h1
      have : D % 32 = n := Nat.eq_of_beq_eq_true h2
      exact ⟨by omega, fun _ => ⟨h1, this⟩⟩
    | false => exact ⟨Nat.le_of_ble_eq_true h1, fun h => absurd h (by simp)⟩
  obtain ⟨h1, hfl⟩ := hlen3
  obtain ⟨len, hl⟩ : ∃ len, D % 32 = len + 1 + 1 := ⟨D % 32 - 2, by omega⟩
  obtain ⟨n1, n2⟩ := nd_sound _ _ _ h2
  change (unp (D % 32) (D / 64)).Nodup at n1
  change ∀ z ∈ unp (D % 32) (D / 64), z < n ∧ _ at n2
  have hu : unp (D % 32) (D / 64) =
      (D / 64 % 32) :: (D / 2048 % 32) :: unp len (D / 65536) := by
    rw [hl]
    change (D / 64 % 32) :: (D / 64 / 32 % 32) :: unp len (D / 64 / 32 / 32) = _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hul := unp_len (D % 32) (D / 64)
  rw [hu] at n1 n2 hul
  have e3 : Nat.sub (Nat.mod D 32) 2 = len := by change D % 32 - 2 = len; omega
  rw [e3] at h3
  have ha := (n2 _ List.mem_cons_self).1
  have hb := (n2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
  obtain ⟨vs, ⟨p1, p2⟩, p3, -, p5⟩ := go_sound hG ha hb len (D / 65536) _ _ 0 [] ha hb
    (fun z hz => (n2 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).1)
    ⟨by simp, by simp⟩ h3
  generalize Nat.beq (Nat.div (Nat.mod D 64) 32) 1 = fl at hfl p5
  change ∀ z ∈ (D / 64 % 32) :: (D / 2048 % 32) :: unp len (D / 65536), z < n ∧ _ at n2
  change (∀ v ∈ vs, ¬ Y G n f v) → G.Adj (f (D / 64 % 32)) (f (D / 2048 % 32)) ∧
    SqP G (((D / 64 % 32) :: (D / 2048 % 32) :: (unp len (D / 65536) ++ [D / 64 % 32])).map f) ∧
    (fl = false → G.Adj (f (D / 64 % 32)) (f (D / 2048 % 32)) → SqP G (((D / 64 % 32) ::
      (D / 2048 % 32) :: (unp len (D / 65536) ++ [D / 64 % 32, D / 2048 % 32])).map f)) at p5
  generalize D / 64 % 32 = a at *
  generalize D / 2048 % 32 = b at *
  generalize unp len (D / 65536) = u at *
  have hlen : len ≤ 32 := by omega
  have h5 := Nat.eq_of_beq_eq_true h5
  change Nat.land (one + H - M) H = H at h5
  rw [p2, ← pk_list p1, hone, hH] at h5
  have key := digs (fun v => by norm_num)
    (fun v => by have := List.count_le_length (a := v) (l := vs); simp at p3; omega) h5
  have hcyc : ¬ SqP G ((a :: b :: (u ++ [a, b])).map f) := fun h6 => by
    have := hlong ((a :: b :: u).map f)
      ⟨n1.map_on fun x hx y hy => hf x y (n2 x hx).1 (n2 y hy).1, by
        rw [List.length_map, hul]; omega, sq_wrap _ _ _ h6⟩
    rw [List.length_map, hul] at this
    omega
  have hex : ∃ v ∈ vs, Y G n f v := by
    by_contra hno
    push Not at hno
    obtain ⟨q1, q2, q3⟩ := p5 hno
    cases fl with
    | false => exact hcyc (q3 rfl q1)
    | true =>
      obtain ⟨r1, r2⟩ := hfl rfl
      rw [r2] at hul
      have hR := round_of_skip hul h6 q2
      have lt : ∀ x, (x + n - 2) % n < (a :: b :: u).length := fun x => by
        rw [hul]; exact Nat.mod_lt _ (by omega)
      have hadj := hal r1 _ (fun x y hx hy h => ?_) hR
      · -- the missing pair is joined after all
        rw [show 1 + n - 2 = n - 1 by omega, Nat.mod_eq_of_lt (by omega),
          show 3 + n - 2 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadj
        have hne : a :: b :: u ≠ [] := by simp
        have hlast : (a :: b :: u).getD (n - 1) 0 = (a :: b :: u).getLast hne := by
          rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
          simp only [hul]
        have hsplit := List.dropLast_append_getLast hne
        rw [hlast] at hadj
        generalize (a :: b :: u).getLast hne = z at hadj hsplit
        generalize (a :: b :: u).dropLast = A at hsplit
        have e1 : ∀ B : List ℕ, a :: b :: (u ++ B) = A ++ z :: B := fun B => by
          rw [show a :: b :: (u ++ B) = (a :: b :: u) ++ B by simp, ← hsplit]; simp
        rw [e1, List.map_append] at q2
        apply hcyc
        rw [e1, List.map_append]
        exact sqP_glue _ _ _ _ q2 ⟨(sqP_right _ q2), by simpa using hadj, q1⟩
      · have h1 := hf _ _ (n2 _ (by
          rw [List.getD_eq_getElem _ _ (lt x)]; exact List.getElem_mem _)).1 (n2 _ (by
          rw [List.getD_eq_getElem _ _ (lt y)]; exact List.getElem_mem _)).1 h
        rw [List.getD_eq_getElem _ _ (lt x), List.getD_eq_getElem _ _ (lt y),
          n1.getElem_inj_iff] at h1
        by_contra hxy
        rcases lt_or_gt_of_ne hxy with h2 | h2
        · exact mod_ne' (c := n) (s := x + n - 2) (t := y + n - 2) (by omega) (by omega) h1
        · exact mod_ne' (c := n) (s := y + n - 2) (t := x + n - 2) (by omega) (by omega) h1.symm
  refine ⟨fun v => if v < n * m then vs.count v else 0, ?_, fun v => ?_, ?_⟩
  · have : pk (n * m) (fun v => if v < n * m then vs.count v else 0) =
        pk (n * m) (fun v => vs.count v) :=
      sum_congr rfl fun v hv => by dsimp only; rw [ite_eq_left (mem_range.1 hv)]
    rw [this, pk_list p1, ← p2]
  · dsimp only
    split_ifs with hv
    · exact key v hv
    · omega
  · have : sy (Y G n f) (n * m) (fun v => if v < n * m then vs.count v else 0) =
        sy (Y G n f) (n * m) (fun v => vs.count v) :=
      sum_congr rfl fun v hv => by dsimp only; rw [ite_eq_left (mem_range.1 (mem_filter.1 hv).1)]
    rw [this, sy_list p1]
    obtain ⟨v, hv, hY⟩ := hex
    exact List.countP_pos_iff.2 ⟨v, hv, by simpa using hY⟩

theorem ckT_sound {al : Bool} {one H : ℕ} (hone : one = pk (n * m) fun _ => 1)
    (hH : H = pk (n * m) fun _ => 2 ^ 23) (hlo : 2 ≤ lo) (hn : lo < n) (h6 : 6 ≤ n)
    (hG : Round G n s t f) (hf : ∀ x y, x < n → y < n → f x = f y → x = y)
    (hlong : ∀ l, SqCyc G l → l.length ≤ lo)
    (hal : al = true → ∀ g : ℕ → V, (∀ x y, x < n → y < n → g x = g y → x = y) →
      Round G n 1 3 g → G.Adj (g 1) (g 3)) (a : MT) : ∀ b,
    ckT al n m s t lo one H a b = true → ∀ i, Good (Y G n f) (n * m) (gm (24 * (n * m)) a i) := by
  induction a with
  | ml M =>
    intro b h i
    cases b with
    | ml D => exact ck_sound hone hH hlo hn h6 hG hf hlong hal h
    | mn p q => exact absurd h Bool.false_ne_true
  | mn a1 a2 ih1 ih2 =>
    intro b h i
    cases b with
    | ml D => exact absurd h Bool.false_ne_true
    | mn p q =>
      obtain ⟨h1, h2⟩ := cond_true h
      change Good _ _ (expd (cond (Nat.beq (i % 2) 0) (get a1 (i / 2)) (get a2 (i / 2))) + _)
      cases Nat.beq (i % 2) 0
      · exact ih2 _ h2 _
      · exact ih1 _ h1 _

/-- the number of the pair `{r, y}` -/
def code (n r y : ℕ) : ℕ := if y + 1 ≤ r then n * y + r else n * r + y

theorem code_inv {r y : ℕ} (hr : r < n) (hy : y < n) (_h : y ≠ r) :
    (if code n r y / n = r then code n r y % n else code n r y / n) = y := by
  have hn : 0 < n := by omega
  unfold code
  split_ifs with h1 h2 h2
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hr] at h2; omega
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hr]; omega
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hy] at h2; omega

def rowl (n s t r j : ℕ) : List ℕ :=
  ((List.range j).filter fun y => y ≠ r ∧ near n s t r y = false).map (code n r)

theorem rowm_eq (r j : ℕ) : rowm n s t r j = ((rowl n s t r j).map dig).sum := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : rowm n s t r (j + 1) = cond (Nat.beq j r) (rowm n s t r j) (cond (near n s t r j)
      (rowm n s t r j) (rowm n s t r j + dig (cond (Nat.ble (j + 1) r) (n * j + r) (n * r + j)))) :=
      rfl
    rw [e, ih]
    unfold rowl
    rw [List.range_succ, List.filter_append, List.map_append, List.map_append, List.sum_append]
    by_cases h1 : j = r
    · subst h1
      simp
    · have h2 : Nat.beq j r = false := by
        rw [← Bool.not_eq_true]; exact fun h => h1 (Nat.eq_of_beq_eq_true h)
      rw [h2]
      by_cases h3 : near n s t r j = true
      · simp [h3]
      · rw [Bool.not_eq_true] at h3
        have h4 : (cond (Nat.ble (j + 1) r) (n * j + r) (n * r + j)) = code n r j := by
          unfold code
          by_cases h5 : j + 1 ≤ r
          · rw [Nat.ble_eq_true_of_le h5, ite_eq_left h5]; rfl
          · rw [ite_eq_right h5]
            have : Nat.ble (j + 1) r = false := by
              rw [← Bool.not_eq_true]; exact fun h => h5 (Nat.le_of_ble_eq_true h)
            rw [this]; rfl
        rw [h3, h4]
        simp [h1, h3]

theorem rowm_sound {r p : ℕ} (hr : r < m) (hm : m ≤ n)
    (hd : #{y ∈ range n | y ≠ r ∧ ¬ G.Adj (f r) (f y)} ≤ p) :
    Row (Y G n f) (n * m) (rowm n s t r n) p := by
  have hrn : r < n := by omega
  have hmem : ∀ v ∈ rowl n s t r n, v < n * m := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy
    unfold code
    split_ifs with h1
    · calc n * y + r < n * y + n := by omega
        _ = n * (y + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    · calc n * r + y < n * r + n := by omega
        _ = n * (r + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hnd : (rowl n s t r n).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
    intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
    rw [← code_inv hrn hx.1 hx.2.1, ← code_inv hrn hy.1 hy.2.1, hxy]
  refine ⟨fun v => (rowl n s t r n).count v, ?_, fun v => List.nodup_iff_count_le_one.1 hnd v, ?_⟩
  · rw [pk_list hmem, rowm_eq]
  · rw [sy_list hmem]
    refine le_trans ?_ hd
    unfold rowl
    rw [List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
    refine card_le_card fun y hy => ?_
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Function.comp] at hy
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := hy
    refine mem_filter.2 ⟨mem_range.2 h1, h2, fun h4 => ?_⟩
    unfold code at h3
    split_ifs at h3
    · exact (Y_code hrn).1 h3 h4.symm
    · exact (Y_code h1).1 h3 h4

/-- `c` in every one of the `N` digits -/
def rep (N c : ℕ) : ℕ :=
  Nat.mul c (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 24 N)) 1) 16777215)

theorem rep_eq (N c : ℕ) : rep N c = pk N fun _ => c := by
  have h : ∀ N, 2 ^ (24 * N) - 1 = 16777215 * pk N fun _ => 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      have : 0 < 2 ^ (24 * N) := by positivity
      rw [pk_succ, show 24 * (N + 1) = 24 * N + 24 by ring, pow_add]
      omega
  change c * ((2 ^ (24 * N) - 1) / 16777215) = _
  rw [h, Nat.mul_div_cancel_left _ (by norm_num), ← pk_mul]
  simp

def rws (n s t : ℕ) : ℕ → ℕ → Ns
  | 0, _ => Ns.nz
  | c + 1, r => Ns.nc (rowm n s t r n) (rws n s t c (r + 1))

def cps (p : ℕ) : ℕ → Ns
  | 0 => Ns.nz
  | c + 1 => Ns.nc p (cps p c)

theorem rows_sound {p : ℕ} (hm : m ≤ n)
    (hd : ∀ r < m, #{y ∈ range n | y ≠ r ∧ ¬ G.Adj (f r) (f y)} ≤ p) (c : ℕ) : ∀ r, r + c ≤ m →
    Rows (Cert.Y G n f) (n * m) (rws n s t c r) (cps p c) := by
  induction c with
  | zero => intro r _; exact trivial
  | succ c ih =>
    intro r hr
    exact And.intro (rowm_sound (by omega) hm (hd r (by omega))) (ih (r + 1) (by omega))

/-- **One case.** There is no graph on `3k` points with degrees at least `2k` and no square cycle
on more than `2k` points, in which the points are in a round with one missing pair `{s, t}`. -/
def NoRound (k s t : ℕ) : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : ℕ → V),
  Fintype.card V = 3 * k → (∀ v, 2 * k ≤ #{y | G.Adj v y}) →
  (∀ x y, x < 3 * k → y < 3 * k → f x = f y → x = y) → Round G (3 * k) s t f →
  ¬ G.Adj (f s) (f t) → (∀ l, SqCyc G l → l.length ≤ 2 * k) → False

theorem noRound {al : Bool} {k m s t : ℕ} (hk : 2 ≤ k) (hm : m ≤ 3 * k) (hs : s < m) (ht : t < 3 * k)
    {mt ct : MT} {Rm Cp : Ns} (hR : Rm = rws (3 * k) s t m 0) (hC : Cp = cps (k - 1) m)
    (hck : ckT al (3 * k) m s t (2 * k) (rep (3 * k * m) 1) (rep (3 * k * m) 8388608) mt ct
      = true)
    (href : Ref mt Rm Cp (3 * k * m) 0 0
      (Ns.nc (dig (3 * k * s + t) + 2 ^ (24 * (3 * k * m))) Ns.nz))
    (hal : al = true → NoRound k 1 3) : NoRound k s t := by
  intro V _ G f hV hdeg hinj hG hst hlong
  have hbij : ∀ r < 3 * k, #{y ∈ range (3 * k) | y ≠ r ∧ ¬ G.Adj (f r) (f y)} ≤ k - 1 := by
    intro r hr
    have h1 := hdeg (f r)
    have h2 : #({y ∈ range (3 * k) | y ≠ r ∧ ¬ G.Adj (f r) (f y)}.image f) +
        #{y | G.Adj (f r) y} + #{f r} ≤ Fintype.card V := by
      rw [← card_union_of_disjoint, ← card_union_of_disjoint]
      · exact card_le_univ _
      · rw [disjoint_singleton_right, mem_union, not_or]
        refine ⟨fun h => ?_, fun h => G.irrefl (mem_filter.1 h).2⟩
        obtain ⟨y, hy, e⟩ := mem_image.1 h
        rw [mem_filter, mem_range] at hy
        exact hy.2.1 (hinj _ _ hy.1 hr e)
      · rw [disjoint_left]
        intro z hz h
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact (mem_filter.1 hy).2.2 (mem_filter.1 h).2
    rw [card_image_of_injOn (fun x hx y hy e => hinj x y
      (mem_range.1 (mem_filter.1 hx).1) (mem_range.1 (mem_filter.1 hy).1) e), hV,
      card_singleton] at h2
    omega
  refine href (Cert.Y G (3 * k) f) ?_ ?_ ?_ ?_
  · exact ckT_sound (rep_eq _ _) (rep_eq _ _) (by omega) (by omega) (by omega) hG hinj hlong
      (fun h g h1 h2 => by_contra fun h3 => hal h V G g hV hdeg h1 h2 h3 hlong) mt ct hck
  · rw [hR, hC]; exact rows_sound hm (fun r hr => hbij r (by omega)) m 0 (by omega)
  · exact ⟨fun _ => 0, by simp [pk], by simp, by simp [sy]⟩
  · refine And.intro (Good.unit ?_ ((Y_code ht).2 hst)) trivial
    calc 3 * k * s + t < 3 * k * (s + 1) := by rw [mul_add]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hs

end Posa.Cert
