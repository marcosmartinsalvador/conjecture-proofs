import conjectures.oberwolfach_three.Statement

namespace Ober

/-- A growth region with two independent choices of where to put the
extra eight edges of each strip. With both small parts fixed, only
even numbers of steps are required. -/
def Region (a b c : ℕ) : Prop :=
  ∀ r u v : ℕ, u ≤ r → v ≤ r →
    (a < 20 → u = 0) → (b < 20 → v = 0 ∧ r % 2 = 0) →
    OP (a+8*u) (b+8*v) (c+8*(2*r-u-v))

def Base (a b c : ℕ) :=
  3 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 101 ≤ a+b+c ∧
  (a+b+c ≤ 116 ∨ (b < 20 ∧ a+b+c ≤ 132))

theorem growLong {a b c : ℕ} (h : Region a b (c-32)) (hc : 32 ≤ c) :
    Region a b c := by
  intro r u v hu hv hau hb
  have w := h (r+2) u v (by omega) (by omega) hau (by
    intro ht
    have := hb ht
    omega)
  rwa [show c-32+8*(2*(r+2)-u-v) = c+8*(2*r-u-v) by omega] at w

theorem growC {a b c : ℕ} (h : Region a b (c-16)) (hb : 20 ≤ b) (hc : 16 ≤ c) :
    Region a b c := by
  intro r u v hu hv hau _
  have w := h (r+1) u v (by omega) (by omega) hau (by omega)
  rwa [show c-16+8*(2*(r+1)-u-v) = c+8*(2*r-u-v) by omega] at w

theorem growBC {a b c : ℕ} (h : Region a (b-8) (c-8)) (hb : 28 ≤ b) (hc : 8 ≤ c) :
    Region a b c := by
  intro r u v hu hv hau _
  have w := h (r+1) u (v+1) (by omega) (by omega) hau (by omega)
  rwa [show b-8+8*(v+1) = b+8*v by omega,
       show c-8+8*(2*(r+1)-u-(v+1)) = c+8*(2*r-u-v) by omega] at w

theorem growAB {a b c : ℕ} (h : Region (a-8) (b-8) c) (ha : 28 ≤ a) (hb : 28 ≤ b) :
    Region a b c := by
  intro r u v hu hv _ _
  have w := h (r+1) (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
  rwa [show a-8+8*(u+1) = a+8*u by omega,
       show b-8+8*(v+1) = b+8*v by omega,
       show 2*(r+1)-(u+1)-(v+1) = 2*r-u-v by omega] at w

/-- Section 6, including order preservation at the thresholds. -/
theorem region_induction (seeds : ∀ a b c, Base a b c → Region a b c)
    (n a b c : ℕ) (eq : a+b+c = n) (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : 101 ≤ n) : Region a b c := by
  induction n using Nat.strongRecOn generalizing a b c with
  | ind n ih =>
    by_cases small : b < 20
    · by_cases bot : n ≤ 132
      · exact seeds a b c ⟨ha,hab,hbc,by omega,.inr ⟨small,by omega⟩⟩
      apply growLong _ (by omega)
      exact ih (n-32) (by omega) a b (c-32) (by omega) ha hab (by omega) (by omega)
    by_cases bot : n ≤ 116
    · exact seeds a b c ⟨ha,hab,hbc,by omega,.inl (by omega)⟩
    by_cases big : b+16 ≤ c
    · apply growC _ (by omega) (by omega)
      exact ih (n-16) (by omega) a b (c-16) (by omega) ha hab (by omega) (by omega)
    by_cases med : a+8 ≤ b ∧ 28 ≤ b
    · apply growBC _ (by omega) (by omega)
      exact ih (n-16) (by omega) a (b-8) (c-8) (by omega) ha (by omega) (by omega) (by omega)
    apply growAB _ (by omega) (by omega)
    exact ih (n-16) (by omega) (a-8) (b-8) c (by omega) (by omega) (by omega) (by omega) (by omega)

theorem reduce_classification (small : InRange 0 100)
    (excluded : ¬ OP 3 3 5) (seeds : ∀ a b c, Base a b c → Region a b c) :
    Classification := by
  intro a b c ha hab hbc
  constructor
  · rintro h ⟨rfl,rfl,rfl⟩
    exact excluded h
  intro ne
  by_cases hn : a+b+c ≤ 100
  · exact small _ (Nat.zero_le _) hn a b c ha hab hbc rfl ne
  have h := region_induction seeds _ a b c rfl ha hab hbc (by omega)
  simpa using h 0 0 0 (by decide) (by decide) (by omega) (by omega)

end Ober
