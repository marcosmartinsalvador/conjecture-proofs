import conjectures.large_sets_kirkman.Rec

/-! Blocks written with whole numbers.  Points are `0 … 2vk + s - 1`, the group of `x` is `x / (2v)`; for `s = 3` the last three points are the stem (group `k`).
Members are `0 … 2vk - 1` (and `2vk`, the frame, if `s = 3`); classes are `0 … vk - 1` (and four more).  A class is a map `P c` that turns every triple of the class;
`Z x y` is the third point of the triple through `x` and `y`. -/
namespace Kirk

/-- the class `c` misses the point `x`; `t`: a member of the second kind, `r`: the group of the member -/
def Ms (v k : ℕ) (t : Bool) (r c x : ℕ) : Prop :=
  if t then (c < v * k ∧ c / v = r) ∨ (v * k ≤ c ∧ (x / (2 * v) = r ∨ x / (2 * v) = k))
  else x / (2 * v) = r ∨ x / (2 * v) = c / v ∨ c / v = r

/-- the pair `x`, `y` is in a triple of the member -/
def Al (v k : ℕ) (t : Bool) (r x y : ℕ) : Prop :=
  if t then x ≠ y ∧ ¬ ((x / (2 * v) = r ∨ x / (2 * v) = k) ∧ (y / (2 * v) = r ∨ y / (2 * v) = k))
  else x / (2 * v) ≠ r ∧ y / (2 * v) ≠ r ∧ x / (2 * v) ≠ y / (2 * v)

theorem Al.symm {v k t r x y} (h : Al v k t r x y) : Al v k t r y x := by
  cases t
  · exact ⟨h.2.1, h.1, h.2.2.symm⟩
  · exact ⟨h.1.symm, fun h' => h.2 ⟨h'.2, h'.1⟩⟩

/-- number of classes -/
def Kc (v k : ℕ) (t : Bool) : ℕ := if t then v * k + 4 else v * k

/-- one member -/
structure Mem (v k s : ℕ) (t : Bool) (r : ℕ) (P : ℕ → ℕ → ℕ) (Z : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → P c x < 2 * v * k + s
  ne : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → P c x ≠ x
  cu : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → P c (P c (P c x)) = x
  ms : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → ¬ Ms v k t r c (P c x)
  al : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → Al v k t r x (P c x)
  z : ∀ {c x}, c < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → Z x (P c x) = P c (P c x) ∧ Z x (P c (P c x)) = P c x
  ex : ∀ {x y}, x < 2 * v * k + s → y < 2 * v * k + s → Al v k t r x y → ∃ c < Kc v k t, ¬ Ms v k t r c x ∧ (y = P c x ∨ y = P c (P c x))
  un : ∀ {c c' x y}, c < Kc v k t → c' < Kc v k t → x < 2 * v * k + s → ¬ Ms v k t r c x → ¬ Ms v k t r c' x →
    (y = P c x ∨ y = P c (P c x)) → (y = P c' x ∨ y = P c' (P c' x)) → c = c'

/-- the triple `x y z` is in the class `c` -/
def Tr (v k s : ℕ) (t : Bool) (r : ℕ) (P : ℕ → ℕ → ℕ) (c x y z : ℕ) : Prop :=
  c < Kc v k t ∧ x < 2 * v * k + s ∧ ¬ Ms v k t r c x ∧ ((y = P c x ∧ z = P c (P c x)) ∨ (z = P c x ∧ y = P c (P c x)))

namespace Tr
variable {v k s r : ℕ} {t : Bool} {P Z : ℕ → ℕ → ℕ} {c c' x y z y' z' : ℕ}

theorem sw2 (h : Tr v k s t r P c x y z) : Tr v k s t r P c x z y := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.symm⟩
theorem sw1 (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : Tr v k s t r P c y x z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 := H.lt h1 h2 h3; have a2 := H.ms h1 h2 h3; have a3 := H.cu h1 h2 h3
  have b1 := H.lt h1 a1 a2; have b2 := H.ms h1 a1 a2
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, a1, a2, .inr ⟨rfl, a3.symm⟩⟩
  · exact ⟨h1, b1, b2, .inl ⟨a3.symm, by rw [a3]⟩⟩
theorem ltx (h : Tr v k s t r P c x y z) : x < 2 * v * k + s := h.2.1
theorem lty (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : y < 2 * v * k + s := (sw1 H h).2.1
theorem ltz (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : z < 2 * v * k + s := (sw1 H h.sw2).2.1
theorem al (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : Al v k t r x y := by
  have hz := h.sw1 H
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact H.al h1 h2 h3
  · have a := H.al hz.1 hz.2.1 hz.2.2.1
    rw [H.cu h1 h2 h3] at a
    exact a.symm
theorem z_eq (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : Z x y = z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (H.z h1 h2 h3).1
  · exact (H.z h1 h2 h3).2
theorem ne (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) : x ≠ y := by
  intro e
  have := al H h
  subst e
  unfold Al at this; split at this <;> simp at this
theorem cun (h : Tr v k s t r P c x y z) (h' : Tr v k s t r P c x y' z') : y' = y ∨ y' = z := by
  rcases h.2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h'.2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
theorem cla (H : Mem v k s t r P Z) (h : Tr v k s t r P c x y z) (h' : Tr v k s t r P c' x y z') : c = c' :=
  H.un h.1 h'.1 h.2.1 h.2.2.1 h'.2.2.1 (h.2.2.2.imp And.left And.right) (h'.2.2.2.imp And.left And.right)
end Tr

theorem Mem.ex' {v k s t r P Z x y} (H : Mem v k s t r P Z) (hx : x < 2 * v * k + s) (hy : y < 2 * v * k + s) (h : Al v k t r x y) :
    ∃ c, Tr v k s t r P c x y (Z x y) := by
  obtain ⟨c, hc, hm, h⟩ := H.ex hx hy h
  have hz := H.z hc hx hm
  rcases h with rfl | rfl
  · exact ⟨c, hc, hx, hm, .inl ⟨rfl, hz.1⟩⟩
  · exact ⟨c, hc, hx, hm, .inr ⟨hz.2, rfl⟩⟩

/-- the member `m` is of the second kind -/
def ty (v k s m : ℕ) : Bool := decide (s ≠ 0 ∧ m / (2 * v) ≠ k)

/-- a whole block -/
structure Fam (v k s : ℕ) (P : ℕ → ℕ → ℕ → ℕ) (Z : ℕ → ℕ → ℕ → ℕ) : Prop where
  mem : ∀ {m}, m < 2 * v * k + (if s = 0 then 0 else 1) → Mem v k s (ty v k s m) (m / (2 * v)) (P m) (Z m)
  un : ∀ {x y m m'}, x < 2 * v * k + s → y < 2 * v * k + s → m < 2 * v * k + (if s = 0 then 0 else 1) → m' < 2 * v * k + (if s = 0 then 0 else 1) →
    Al v k (ty v k s m) (m / (2 * v)) x y → Al v k (ty v k s m') (m' / (2 * v)) x y → Z m x y = Z m' x y → m = m'

/-- first kind with any number of points in a group -/
structure OLg {ι : Type*} (A C : Type*) (R : ι × A → ι × A → ι × A → ι × A → ι × C → Prop) : Prop where
  sw1 : ∀ {x y z m c}, R x y z m c → R y x z m c
  sw2 : ∀ {x y z m c}, R x y z m c → R x z y m c
  ne : ∀ {x y z m c}, R x y z m c → x.1 ≠ y.1 ∧ x.1 ≠ m.1 ∧ x.1 ≠ c.1 ∧ m.1 ≠ c.1
  un : ∀ {x y z m c m' c'}, R x y z m c → R x y z m' c' → m = m' ∧ c = c'
  pex : ∀ {x y m : ι × A}, x.1 ≠ y.1 → x.1 ≠ m.1 → y.1 ≠ m.1 → ∃ z c, R x y z m c
  pun : ∀ {x y z z' m c c'}, R x y z m c → R x y z' m c' → z = z'
  cex : ∀ {x m : ι × A} {c : ι × C}, x.1 ≠ m.1 → x.1 ≠ c.1 → m.1 ≠ c.1 → ∃ y z, R x y z m c
  cun : ∀ {x y z y' z' m c}, R x y z m c → R x y' z' m c → y' = y ∨ y' = z

theorem OLg.ex {ι A C : Type*} [Finite ι] [Finite A] {R : ι × A → ι × A → ι × A → ι × A → ι × C → Prop} (H : OLg A C R) {x y z : ι × A}
    (h1 : x.1 ≠ y.1) (h2 : x.1 ≠ z.1) (h3 : y.1 ≠ z.1) : ∃ m c, R x y z m c := by
  have h : ∀ m : {m : ι × A // x.1 ≠ m.1 ∧ y.1 ≠ m.1}, ∃ z : {m : ι × A // x.1 ≠ m.1 ∧ y.1 ≠ m.1}, ∃ c, R x y z.1 m.1 c := by
    rintro ⟨m, hm⟩
    obtain ⟨z, c, h⟩ := H.pex h1 hm.1 hm.2
    exact ⟨⟨z, (H.ne (H.sw2 h)).1, (H.ne (H.sw2 (H.sw1 h))).1⟩, c, h⟩
  choose f hf using h
  have fi : Function.Injective f := by
    intro m m' e
    obtain ⟨c, h⟩ := hf m
    obtain ⟨c', h'⟩ := hf m'
    exact Subtype.ext (H.un (e ▸ h) h').1
  obtain ⟨m, hm⟩ := Finite.surjective_of_injective fi ⟨z, h2, h3⟩
  obtain ⟨c, h⟩ := hf m
  exact ⟨m.1, c, by rw [hm] at h; exact h⟩

theorem OLg.F1 {k : ℕ} {R} (H : OLg (ι := Fin k) (Fin 6) (Fin 3) R) : F1 k := ⟨R, {
  sw1 := H.sw1, sw2 := H.sw2, mem := fun _ => ⟨trivial, trivial, trivial⟩, ne := H.ne
  ex := fun _ _ _ => H.ex, un := H.un, pex := fun _ _ _ => H.pex, pun := H.pun, cex := fun _ _ _ => H.cex, cun := H.cun }⟩

/-- the number of a point -/
def enc {k a : ℕ} (x : Fin k × Fin a) : ℕ := a * x.1 + x.2
section enc
variable {k a : ℕ}
theorem enc_div (x : Fin k × Fin a) : enc x / a = x.1 := by
  unfold enc; rw [Nat.mul_add_div (Nat.zero_lt_of_lt x.2.2), Nat.div_eq_of_lt x.2.2, add_zero]
theorem enc_mod (x : Fin k × Fin a) : enc x % a = x.2 := by
  unfold enc; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.2]
theorem enc_lt (x : Fin k × Fin a) : enc x < a * k := by
  have := x.1.2; have := x.2.2; unfold enc
  calc a * (x.1 : ℕ) + x.2 < a * x.1 + a := by omega
    _ = a * (x.1 + 1) := by ring
    _ ≤ a * k := Nat.mul_le_mul_left _ (by omega)
theorem enc_inj {x y : Fin k × Fin a} (h : enc x = enc y) : x = y :=
  Prod.ext (Fin.ext (by rw [← enc_div, h, enc_div])) (Fin.ext (by rw [← enc_mod, h, enc_mod]))
theorem enc_ex {n : ℕ} (h : n < a * k) : ∃ x : Fin k × Fin a, enc x = n := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact ⟨(⟨n / a, Nat.div_lt_of_lt_mul h⟩, ⟨n % a, Nat.mod_lt _ ha⟩), Nat.div_add_mod n a⟩
end enc

theorem Fam.OLg {v k : ℕ} {P Z} (H : Fam v k 0 P Z) :
    OLg (ι := Fin k) (Fin (2 * v)) (Fin v) fun x y z m c => Tr v k 0 false m.1 (P (enc m)) (enc c) (enc x) (enc y) (enc z) := by
  have hm : ∀ m : Fin k × Fin (2 * v), Mem v k 0 false m.1 (P (enc m)) (Z (enc m)) := fun m => by
    have := H.mem (m := enc m) (by simpa using enc_lt m)
    rwa [enc_div] at this
  have al : ∀ {x y m : Fin k × Fin (2 * v)}, Al v k false m.1 (enc x) (enc y) ↔ x.1 ≠ m.1 ∧ y.1 ≠ m.1 ∧ x.1 ≠ y.1 := by
    intro x y m; simp [Al, enc_div, Fin.ext_iff]
  have ms : ∀ {x m : Fin k × Fin (2 * v)} {c : Fin k × Fin v}, Ms v k false m.1 (enc c) (enc x) ↔ x.1 = m.1 ∨ x.1 = c.1 ∨ c.1 = m.1 := by
    intro x m c; simp [Ms, enc_div, Fin.ext_iff]
  have lt : ∀ x : Fin k × Fin (2 * v), enc x < 2 * v * k + 0 := fun x => enc_lt x
  refine ⟨fun h => h.sw1 (hm _), fun h => h.sw2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z m c h
    have a := al.mp (h.al (hm _))
    have b := h.2.2.1
    rw [ms, not_or, not_or] at b
    exact ⟨a.2.2, a.1, b.2.1, Ne.symm b.2.2⟩
  · intro x y z m c m' c' h h'
    have e : enc m = enc m' := H.un (lt x) (lt y) (lt m) (lt m') (by rw [enc_div]; exact h.al (hm _)) (by rw [enc_div]; exact h'.al (hm _))
      ((h.z_eq (hm _)).trans (h'.z_eq (hm _)).symm)
    obtain rfl := enc_inj e
    exact ⟨rfl, enc_inj (h.cla (hm _) h')⟩
  · intro x y m h1 h2 h3
    obtain ⟨c, h⟩ := (hm m).ex' (lt x) (lt y) (al.mpr ⟨h2, h3, h1⟩)
    obtain ⟨c, rfl⟩ := enc_ex h.1
    obtain ⟨z, hz⟩ := enc_ex (h.ltz (hm _))
    exact ⟨z, c, by rw [hz]; exact h⟩
  · intro x y z z' m c c' h h'
    exact enc_inj ((h.z_eq (hm _)).symm.trans (h'.z_eq (hm _)))
  · intro x m c h1 h2 h3
    have h : Tr v k 0 false m.1 (P (enc m)) (enc c) (enc x) (P (enc m) (enc c) (enc x)) (P (enc m) (enc c) (P (enc m) (enc c) (enc x))) :=
      ⟨enc_lt c, lt x, fun h => by rcases ms.mp h with h | h | h; exacts [h1 h, h2 h, h3 h.symm], .inl ⟨rfl, rfl⟩⟩
    obtain ⟨y, hy⟩ := enc_ex (h.lty (hm _))
    obtain ⟨z, hz⟩ := enc_ex (h.ltz (hm _))
    exact ⟨y, z, by rw [hz, hy]; exact h⟩
  · intro x y z y' z' m c h h'
    exact (h.cun h').imp enc_inj enc_inj

theorem Fam.F1 {k : ℕ} {P Z} (H : Fam 3 k 0 P Z) : Kirk.F1 k := OLg.F1 (R := _) H.OLg
end Kirk
