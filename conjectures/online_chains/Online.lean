import conjectures.online_chains.OnlineOrder

/-! From the local game to on-line algorithms for posets. -/

namespace OnlineChains
namespace Online
open Finset
open scoped Classical

/-- `β` with `i` incomparable points below everything and `i` incomparable points above. -/
inductive Ext (i : ℕ) (β : Type*)
  | bot (a : Fin i)
  | pt (b : β)
  | top (a : Fin i)

section ext
variable {i : ℕ} {α β : Type*} [PartialOrder α] [PartialOrder β]

def Ext.le : Ext i β → Ext i β → Prop
  | .bot a, .bot b => a = b
  | .bot _, .pt _ => True
  | .bot _, .top _ => True
  | .pt _, .bot _ => False
  | .pt a, .pt b => a ≤ b
  | .pt _, .top _ => True
  | .top _, .bot _ => False
  | .top _, .pt _ => False
  | .top a, .top b => a = b

instance : PartialOrder (Ext i β) where
  le := Ext.le
  le_refl a := by cases a <;> simp [Ext.le]
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all [Ext.le]
    exact h1.trans h2
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [Ext.le]
    exact le_antisymm h1 h2

theorem bot_le_bot {a b : Fin i} : (Ext.bot a : Ext i β) ≤ .bot b ↔ a = b := Iff.rfl
theorem top_le_top {a b : Fin i} : (Ext.top a : Ext i β) ≤ .top b ↔ a = b := Iff.rfl
theorem pt_le_pt {a b : β} : (Ext.pt a : Ext i β) ≤ .pt b ↔ a ≤ b := Iff.rfl
theorem bot_le_pt {a : Fin i} {b : β} : (Ext.bot a : Ext i β) ≤ .pt b := trivial
theorem bot_le_top {a b : Fin i} : (Ext.bot a : Ext i β) ≤ .top b := trivial
theorem pt_le_top {a : β} {b : Fin i} : (Ext.pt a : Ext i β) ≤ .top b := trivial
theorem not_pt_le_bot {a : β} {b : Fin i} : ¬ (Ext.pt a : Ext i β) ≤ .bot b := id

def Ext.map (e : α → β) : Ext i α → Ext i β
  | .bot a => .bot a
  | .pt a => .pt (e a)
  | .top a => .top a

theorem Ext.map_le {e : α → β} (he : ∀ a b, e a ≤ e b ↔ a ≤ b) (a b : Ext i α) :
    a.map e ≤ b.map e ↔ a ≤ b := by
  cases a <;> cases b <;> first | exact Iff.rfl | exact he _ _

/-- The new points and the points of `T`. -/
def used (T : Set β) : Set (Ext i β) := {e | ∀ y, e = .pt y → y ∈ T}

omit [PartialOrder β] in
theorem used_mono {T T' : Set β} (h : T ⊆ T') : (used T : Set (Ext i β)) ⊆ used T' :=
  fun _ he y hy => h (he y hy)

theorem width_used {T : Set β} (hT : Width T i) : Width (used T : Set (Ext i β)) i := by
  intro s hs as
  by_cases h1 : ∃ a, Ext.bot a ∈ s
  · obtain ⟨a, ha⟩ := h1
    have : s ⊆ univ.image Ext.bot := by
      intro e he
      cases e with
      | bot b => exact mem_image_of_mem _ (mem_univ b)
      | pt b => cases as _ ha _ he bot_le_pt
      | top b => cases as _ ha _ he bot_le_top
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  by_cases h2 : ∃ a, Ext.top a ∈ s
  · obtain ⟨a, ha⟩ := h2
    have : s ⊆ univ.image Ext.top := by
      intro e he
      cases e with
      | top b => exact mem_image_of_mem _ (mem_univ b)
      | pt b => cases as _ he _ ha pt_le_top
      | bot b => cases as _ he _ ha bot_le_top
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  have h3 : (s : Set (Ext i β)) ⊆ Ext.pt '' T := by
    intro e he
    cases e with
    | bot b => exact absurd ⟨b, he⟩ h1
    | top b => exact absurd ⟨b, he⟩ h2
    | pt b => exact ⟨b, hs _ he b rfl, rfl⟩
  obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 h3
  refine card_image_le.trans (hT s' (fun a ha => hs' ha) fun a ha b hb hab => ?_)
  have := as _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) (pt_le_pt.2 hab)
  simpa using this

theorem width_image {T : Set α} {e : α → β} (he : ∀ a b, e a ≤ e b ↔ a ≤ b) {j : ℕ}
    (hT : Width T j) : Width (e '' T) j := by
  intro s hs as
  obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 (show (s : Set β) ⊆ e '' T from hs)
  refine card_image_le.trans (hT s' (fun a ha => hs' ha) fun a ha b hb hab => ?_)
  have := as _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) ((he _ _).2 hab)
  exact le_antisymm hab ((he _ _).1 this.ge)

end ext

section chainmap
variable {n k : ℕ} {C E E' : Type*} [Fintype C] [PartialOrder E] [PartialOrder E']

def Node.map (φ : E → E') (u : Node n C E) : Node n C E' := ⟨φ ∘ u.A, u.pos⟩

theorem Chain.map {S : Strategy n k} {T : Set E} {T' : Set E'} {b t : Fin n → E}
    {L : List (Node n C E)} (h : Chain S T b t L) {φ : E → E'} (hφ : ∀ a b, φ a ≤ φ b ↔ a ≤ b)
    (hT : ∀ e ∈ T, φ e ∈ T') : Chain S T' (φ ∘ b) (φ ∘ t) (L.map (Node.map φ)) where
  ends := by
    obtain ⟨u₀, L', rfl, rfl, v, hv, rfl⟩ := h.ends
    exact ⟨u₀.map φ, L'.map (Node.map φ), rfl, rfl, v.map φ, List.mem_map_of_mem hv, rfl⟩
  good u hu := by
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
    exact ⟨fun a => hT _ ((h.good u hu').mem a),
      fun a b hab => (h.good u hu').anti a b ((hφ _ _).1 hab)⟩
  nbr := by
    refine (List.isChain_map _).2 (h.nbr.imp fun u v huv => ⟨?_, ?_⟩)
    · obtain ⟨σ, hσ⟩ := huv.pm
      exact ⟨σ, fun a => (hφ _ _).2 (hσ a)⟩
    · have e : (fun a b => (u.map φ).A a ≤ (v.map φ).A b) = fun a b => u.A a ≤ v.A b := by
        funext a b
        exact propext (hφ _ _)
      rw [e]
      exact huv.inv
  before := by
    refine List.pairwise_map.2 (h.before.imp fun {u v} huv g a b ha hb => ?_)
    exact (hφ _ _).2 (huv g a b ha hb)

theorem Chain.mono {S : Strategy n k} {T T' : Set E} {b t : Fin n → E}
    {L : List (Node n C E)} (h : Chain S T b t L) (hT : T ⊆ T') : Chain S T' b t L :=
  ⟨h.ends, fun u hu => ⟨fun a => hT ((h.good u hu).mem a), (h.good u hu).anti⟩, h.nbr, h.before⟩

end chainmap

section level
variable {i m : ℕ} {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- The colours of one level. -/
abbrev LCol (i m : ℕ) : Type := Fin i × Fin i × Fin m

/-- Level `i` is in order: `T` are the points of level at most `i`, and `Q y g` says that `y` is a
point of level `i` with colour `g`. -/
def LevelOK (S : Strategy i m) (T : Set β) (Q : β → LCol i m → Prop) : Prop :=
  ∃ L : List (Node i (LCol i m) (Ext i β)), Chain S (used T) Ext.bot Ext.top L ∧
    ∀ y g, Q y g → ∃ u ∈ L, ∃ a, u.A a = .pt y ∧ u.pos g = some a

theorem LevelOK.mono {S : Strategy i m} {T T' : Set β} {Q Q' : β → LCol i m → Prop}
    (h : LevelOK S T Q) (hT : T ⊆ T') (hQ : ∀ y g, Q' y g → Q y g) : LevelOK S T' Q' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1.mono (used_mono hT), fun y g hy => h2 y g (hQ y g hy)⟩

theorem LevelOK.start (S : Strategy i m) : LevelOK S (∅ : Set β) fun _ _ => False := by
  refine ⟨[⟨Ext.bot, fun g => some g.1⟩, ⟨Ext.top, fun g => some g.2.1⟩], ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨_, _, rfl, rfl, _, List.mem_singleton_self _, rfl⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨fun a y h => (by cases h), fun a b h => bot_le_bot.1 h⟩
    · exact ⟨fun a y h => (by cases h), fun a b h => top_le_top.1 h⟩
  · refine List.isChain_pair.2 ⟨⟨1, fun a => bot_le_top⟩, ?_⟩
    have h1 : (fun a b : Fin i => (Ext.bot a : Ext i β) ≤ .top b) = fun _ _ => True := by
      funext a b
      exact propext ⟨fun _ => trivial, fun _ => bot_le_top⟩
    have h2 : (fun a b : Fin i => ({g : LCol i m | some g.1 = some a ∧ some g.2.1 = some b} :
        Finset (LCol i m)).card) = fun _ _ => m := by
      funext a b
      have : ({g : LCol i m | some g.1 = some a ∧ some g.2.1 = some b} : Finset (LCol i m))
          = {a} ×ˢ ({b} ×ˢ univ) := by
        ext ⟨p, q, r⟩
        simp only [mem_filter, mem_univ, true_and, Option.some.injEq, mem_product, mem_singleton,
          and_true]
      rw [this]
      simp
    have := S.start
    rw [← core_true, ← h1, ← h2] at this
    exact this
  · refine List.pairwise_pair.2 fun g a b _ _ => bot_le_top
  · intro _ _ h
    exact h.elim

theorem LevelOK.step {S : Strategy i m} {T : Set β} {Q : β → LCol i m → Prop}
    (h : LevelOK S T Q) {x : β} (hT : Width (insert x T) i) {A₀ : Finset β}
    (hA : ∀ a ∈ A₀, a ∈ insert x T) (aA : AC A₀) (cA : A₀.card = i) (hx : x ∈ A₀) :
    ∃ g, LevelOK S (insert x T) fun y g' => Q y g' ∨ (y = x ∧ g' = g) := by
  obtain ⟨L, h1, h2⟩ := h
  have hinj : Function.Injective (Ext.pt : β → Ext i β) := fun a b h => by simpa using h
  obtain ⟨L', g, h3, h4, u, hu, a, e1, e2⟩ := (h1.mono (used_mono (Set.subset_insert x T))).step
    (width_used hT) (x := .pt x) (A₀ := A₀.image .pt)
    (by
      intro e he
      obtain ⟨b, hb, rfl⟩ := mem_image.1 he
      intro y hy
      rw [← hinj hy]
      exact hA b hb)
    (by
      intro e he e' he' hle
      obtain ⟨b, hb, rfl⟩ := mem_image.1 he
      obtain ⟨b', hb', rfl⟩ := mem_image.1 he'
      rw [aA b hb b' hb' hle])
    (by rw [card_image_of_injective _ hinj, cA]) (mem_image_of_mem _ hx)
    (fun _ => not_pt_le_bot) (fun _ => pt_le_top)
  refine ⟨g, L', h3, ?_⟩
  rintro y g' (hy | ⟨rfl, rfl⟩)
  · obtain ⟨v, hv, h⟩ := h2 y g' hy
    exact ⟨v, h4 v hv, h⟩
  · exact ⟨u, hu, a, e1, e2⟩

theorem LevelOK.map {S : Strategy i m} {T : Set α} {Q : α → LCol i m → Prop}
    (h : LevelOK S T Q) {e : α → β} (he : ∀ a b, e a ≤ e b ↔ a ≤ b) :
    LevelOK S (e '' T) fun y g => ∃ a, e a = y ∧ Q a g := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨_, h1.map (Ext.map_le he) (T' := used (e '' T)) ?_, ?_⟩
  · intro z hz y hy
    cases z with
    | bot a => cases hy
    | top a => cases hy
    | pt a =>
      cases hy
      exact ⟨a, hz a rfl, rfl⟩
  · rintro y g ⟨a, rfl, ha⟩
    obtain ⟨u, hu, b, e1, e2⟩ := h2 a g ha
    refine ⟨u.map _, List.mem_map_of_mem hu, b, ?_, e2⟩
    simp only [Node.map, Function.comp, e1]
    rfl

theorem LevelOK.comparable {S : Strategy i m} {T : Set β} {Q : β → LCol i m → Prop}
    (h : LevelOK S T Q) {y z : β} {g : LCol i m} (hy : Q y g) (hz : Q z g) : y ≤ z ∨ z ≤ y := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨u, hu, a, e1, e2⟩ := h2 y g hy
  obtain ⟨v, hv, b, e3, e4⟩ := h2 z g hz
  rw [← pt_le_pt (i := i) (a := y) (b := z), ← pt_le_pt (i := i) (a := z) (b := y), ← e1, ← e3]
  by_cases huv : u = v
  · subst huv
    rw [e2, Option.some.injEq] at e4
    subst e4
    exact Or.inl le_rfl
  · have h3 : L.Pairwise fun u v => ∀ a b, u.pos g = some a → v.pos g = some b →
        (u.A a ≤ v.A b ∨ v.A b ≤ u.A a) := h1.before.imp fun h a b ha hb => Or.inl (h g a b ha hb)
    have : Std.Symm fun u v : Node i (LCol i m) (Ext i β) => ∀ a b, u.pos g = some a →
        v.pos g = some b → (u.A a ≤ v.A b ∨ v.A b ≤ u.A a) :=
      ⟨fun u v h a b ha hb => (h b a hb ha).symm⟩
    exact h3.forall hu hv huv a b e2 e4

end level

section state
variable {k : ℕ → ℕ} {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- All colours: a level and a colour of that level. -/
abbrev Col (k : ℕ → ℕ) : Type := Σ i : ℕ, LCol i (k i)

/-- The state of the algorithm after the points of `s` were shown and coloured by `f`. -/
structure StateOn (S : ∀ n, 1 ≤ n → Strategy n (k n)) (w : ℕ) (s : Set β) (f : β → Col k) :
    Prop where
  lev : ∀ y ∈ s, (f y).1 ≤ w
  wid : ∀ i, 1 ≤ i → Width {y | y ∈ s ∧ (f y).1 ≤ i} i
  ok : ∀ i (hi : 1 ≤ i), LevelOK (S i hi) {y | y ∈ s ∧ (f y).1 ≤ i} fun y g => y ∈ s ∧ f y = ⟨i, g⟩

variable {S : ∀ n, 1 ≤ n → Strategy n (k n)} {w : ℕ}

theorem StateOn.empty (f : β → Col k) : StateOn S w (∅ : Set β) f where
  lev := by simp
  wid i _ s hs _ := by
    have : s = ∅ := eq_empty_of_forall_notMem fun a ha => (hs a ha).1
    simp [this]
  ok i hi := (LevelOK.start (S i hi)).mono (Set.empty_subset _) fun y g h => h.1

theorem StateOn.map {f : α → Col k} (h : StateOn S w Set.univ f) {e : α → β}
    (he : ∀ a b, e a ≤ e b ↔ a ≤ b) {g : β → Col k} (hg : ∀ a, g (e a) = f a) :
    StateOn S w (Set.range e) g := by
  have h1 : ∀ i, {y | y ∈ Set.range e ∧ (g y).1 ≤ i} = e '' {y | y ∈ Set.univ ∧ (f y).1 ≤ i} := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ⟨trivial, by rwa [hg] at ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨⟨a, rfl⟩, by rwa [hg]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [hg]
    exact h.lev a trivial
  · intro i hi
    rw [h1]
    exact width_image he (h.wid i hi)
  · intro i hi
    rw [h1]
    refine ((h.ok i hi).map he).mono subset_rfl ?_
    rintro _ c ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, rfl, trivial, by rwa [hg] at ha⟩

theorem StateOn.comparable {s : Set β} {f : β → Col k} (h : StateOn S w s f) {y z : β}
    (hy : y ∈ s) (hz : z ∈ s) (e : f y = f z) : y ≤ z ∨ z ≤ y := by
  rcases hc : f z with ⟨i, g⟩
  have hi : 1 ≤ i := by have := g.1.2; omega
  exact (h.ok i hi).comparable (g := g) ⟨hy, e.trans hc⟩ ⟨hz, hc⟩

/-- The level of a new point. -/
theorem pick_level {s : Set β} {lev : β → ℕ} {x : β} (hw : Width (insert x s) w)
    (hl : ∀ j, 1 ≤ j → Width {y | y ∈ s ∧ lev y ≤ j} j) :
    ∃ i, 1 ≤ i ∧ i ≤ w ∧ (∀ j, i ≤ j → Width (insert x {y | y ∈ s ∧ lev y ≤ j}) j) ∧
      ∃ A₀ : Finset β, (∀ a ∈ A₀, a ∈ insert x {y | y ∈ s ∧ lev y ≤ i}) ∧ AC A₀ ∧
        A₀.card = i ∧ x ∈ A₀ := by
  have ax : AC ({x} : Finset β) := by
    intro a ha b hb _
    rw [mem_singleton.1 ha, mem_singleton.1 hb]
  have w1 : 1 ≤ w := by
    have := hw {x} (by simp) ax
    simpa using this
  have hex : ∃ i, 1 ≤ i ∧ ∀ j, i ≤ j → Width (insert x {y | y ∈ s ∧ lev y ≤ j}) j :=
    ⟨w, w1, fun j hj => hw.mono (Set.insert_subset_insert fun y hy => hy.1) hj⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : ∀ i', i' < Nat.find hex → _ := fun i' => Nat.find_min hex
  have h4 : Nat.find hex ≤ w := Nat.find_min' hex
    ⟨w1, fun j hj => hw.mono (Set.insert_subset_insert fun y hy => hy.1) hj⟩
  generalize Nat.find hex = i at h1 h2 h3 h4
  refine ⟨i, h1, h4, h2, ?_⟩
  rcases h1.eq_or_lt with rfl | hi
  · exact ⟨{x}, by simp, ax, by simp, by simp⟩
  have h5 := h3 (i - 1) (by omega)
  have h6 : ¬ Width (insert x {y | y ∈ s ∧ lev y ≤ i - 1}) (i - 1) := by
    intro h
    refine h5 ⟨by omega, fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | hj
    · exact h
    · exact h2 j (by omega)
  unfold Width at h6
  push Not at h6
  obtain ⟨A, hA, aA, cA⟩ := h6
  have xA : x ∈ A := by
    by_contra hx
    have := hl (i - 1) (by omega) A (fun a ha => (hA a ha).resolve_left fun e => hx (e ▸ ha)) aA
    omega
  obtain ⟨A₀, h7, h8, h9⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 xA)
    (n := i) (by simpa using h1) (by omega)
  refine ⟨A₀, fun a ha => ?_, fun a ha b hb => aA a (h8 ha) b (h8 hb), h9,
    singleton_subset_iff.1 h7⟩
  have h10 : {y | y ∈ s ∧ lev y ≤ i - 1} ⊆ {y | y ∈ s ∧ lev y ≤ i} :=
    fun y hy => ⟨hy.1, hy.2.trans (Nat.sub_le _ _)⟩
  exact Set.insert_subset_insert h10 (hA a (h8 ha))

theorem StateOn.extend {s : Set β} {f : β → Col k} (h : StateOn S w s f) {x : β} (hx : x ∉ s)
    (hw : Width (insert x s) w) : ∃ c, StateOn S w (insert x s) (Function.update f x c) := by
  obtain ⟨i, h1, h2, h3, A₀, h4, h5, h6, h7⟩ := pick_level hw h.wid
  obtain ⟨g, hg⟩ := (h.ok i h1).step (h3 i le_rfl) h4 h5 h6 h7
  have ne : ∀ y ∈ s, y ≠ x := fun y hy e => hx (e ▸ hy)
  have e1 : ∀ j, i ≤ j → {y | y ∈ insert x s ∧ (Function.update f x ⟨i, g⟩ y).1 ≤ j} =
      insert x {y | y ∈ s ∧ (f y).1 ≤ j} := by
    intro j hj
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hj]
    · simp [hy]
  have e2 : ∀ j, j < i → {y | y ∈ insert x s ∧ (Function.update f x ⟨i, g⟩ y).1 ≤ j} =
      {y | y ∈ s ∧ (f y).1 ≤ j} := by
    intro j hj
    ext y
    by_cases hy : y = x
    · subst hy
      simp [hj, hx]
    · simp [hy]
  refine ⟨⟨i, g⟩, ?_, ?_, ?_⟩
  · rintro y (rfl | hy)
    · simpa using h2
    · rw [Function.update_of_ne (ne y hy)]
      exact h.lev y hy
  · intro j hj
    rcases lt_or_ge j i with hji | hji
    · rw [e2 j hji]
      exact h.wid j hj
    · rw [e1 j hji]
      exact h3 j hji
  · intro j hj
    have old : j ≠ i → ∀ y c, (y ∈ insert x s ∧ Function.update f x ⟨i, g⟩ y = ⟨j, c⟩) →
        y ∈ s ∧ f y = ⟨j, c⟩ := by
      rintro hji y c ⟨rfl | hy, e⟩
      · rw [Function.update_self] at e
        exact absurd (congrArg Sigma.fst e).symm hji
      · rw [Function.update_of_ne (ne y hy)] at e
        exact ⟨hy, e⟩
    rcases lt_trichotomy j i with hji | rfl | hji
    · rw [e2 j hji]
      exact (h.ok j hj).mono subset_rfl (old hji.ne)
    · rw [e1 j le_rfl]
      refine hg.mono subset_rfl ?_
      rintro y c ⟨rfl | hy, e⟩
      · rw [Function.update_self] at e
        exact Or.inr ⟨rfl, by simpa using e.symm⟩
      · rw [Function.update_of_ne (ne y hy)] at e
        exact Or.inl ⟨hy, e⟩
    · rw [e1 j hji.le]
      exact (h.ok j hj).mono (Set.subset_insert _ _) (old hji.ne')

/-- One more point, seen from the order on the points before it. -/
theorem StateOn.next {f : α → Col k} (h : StateOn S w Set.univ f) {e : α → β}
    (he : ∀ a b, e a ≤ e b ↔ a ≤ b) {g : β → Col k} (hg : ∀ a, g (e a) = f a) {x : β}
    (hx : x ∉ Set.range e) (hx' : insert x (Set.range e) = Set.univ)
    (hw : Width (Set.univ : Set β) w) : ∃ c, StateOn S w Set.univ (Function.update g x c) := by
  have := (h.map he hg).extend hx (by rwa [hx'])
  rwa [hx'] at this

end state

section algorithm
variable {k : ℕ → ℕ} (S : ∀ n, 1 ≤ n → Strategy n (k n)) (w : ℕ)

/-- The state is good for the order with the relation `R`. -/
def OKcol {n : ℕ} (R : Fin n → Fin n → Prop) (f : Fin n → Col k) : Prop :=
  ∃ P : PartialOrder (Fin n), P.le = R ∧ @StateOn k (Fin n) P S w Set.univ f

/-- The colours of all points, chosen one after the other. -/
noncomputable def col [Nonempty (Col k)] : (n : ℕ) → (Fin n → Fin n → Prop) → Fin n → Col k
  | 0, _ => fun i => i.elim0
  | n + 1, R =>
    Fin.snoc (α := fun _ => Col k) (col n fun a b => R a.castSucc b.castSucc)
      (Classical.epsilon fun c => OKcol S w R
        (Fin.snoc (α := fun _ => Col k) (col n fun a b => R a.castSucc b.castSucc) c))

theorem col_ok [Nonempty (Col k)] : ∀ (n : ℕ) (P : PartialOrder (Fin n)),
    @Width (Fin n) P Set.univ w → @StateOn k (Fin n) P S w Set.univ (col S w n P.le)
  | 0, P, _ => by
    have : (Set.univ : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
    rw [this]
    exact @StateOn.empty k (Fin 0) P S w _
  | n + 1, P, hw => by
    let P' : PartialOrder (Fin n) := @PartialOrder.lift _ _ P Fin.castSucc
      (Fin.castSucc_injective n)
    have hw' : @Width (Fin n) P' Set.univ w := by
      intro s _ as
      rw [← card_image_of_injective s (Fin.castSucc_injective n)]
      refine hw _ (fun _ _ => trivial) ?_
      intro a ha b hb hab
      obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      rw [as a ha' b hb' hab]
    have ih := col_ok n P' hw'
    have hr : insert (Fin.last n) (Set.range (Fin.castSucc : Fin n → Fin (n + 1))) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      induction y using Fin.lastCases with
      | last => exact Set.mem_insert _ _
      | cast j => exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    have hl : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
      rintro ⟨j, hj⟩
      exact Fin.castSucc_ne_last j hj
    obtain ⟨c, hc⟩ := @StateOn.next k (Fin n) (Fin (n + 1)) P' P S w _ ih Fin.castSucc
      (fun a b => Iff.rfl)
      (Fin.snoc (α := fun _ => Col k) (col S w n P'.le) (Classical.arbitrary _))
      (fun a => Fin.snoc_castSucc (α := fun _ => Col k) _ _ _) _ hl hr hw
    have hu : ∀ d : DecidableEq (Fin (n + 1)), @Function.update _ _ d
        (Fin.snoc (α := fun _ => Col k) (col S w n P'.le) (Classical.arbitrary _)) (Fin.last n) c
        = Fin.snoc (α := fun _ => Col k) (col S w n P'.le) c := by
      intro d
      rw [Subsingleton.elim d (instDecidableEqFin _)]
      exact Fin.update_snoc_last (α := fun _ => Col k) _ _ _
    rw [hu] at hc
    obtain ⟨Q, hQ, h⟩ := Classical.epsilon_spec (p := fun c => OKcol S w P.le
      (Fin.snoc (α := fun _ => Col k) (col S w n P'.le) c)) ⟨c, P, rfl, hc⟩
    have : Q = P := PartialOrder.ext fun a b => by
      rw [hQ]
    subst this
    exact h

/-- The colour of a point depends only on the points up to it. -/
theorem col_prefix [Nonempty (Col k)] : ∀ (n : ℕ) (R : Fin n → Fin n → Prop) (i : Fin n),
    col S w n R i = col S w (i + 1) (fun a b => R (Fin.castLE i.isLt a) (Fin.castLE i.isLt b))
      (Fin.last i)
  | 0, _, i => i.elim0
  | n + 1, R, i => by
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have h1 : col S w (n + 1) R j.castSucc = col S w n (fun a b => R a.castSucc b.castSucc) j :=
        Fin.snoc_castSucc (α := fun _ => Col k) _ _ _
      rw [h1, col_prefix n _ j]
      rfl

end algorithm

end Online

open Online Finset in
/-- If the local game of size `n` can be won for ever with `k n` colours on each pair, then there
is an on-line algorithm for the orders of width at most `w` with `∑ i * i * k i` colours. -/
theorem online_of_local (k : ℕ → ℕ) (S : ∀ n, 1 ≤ n → Nonempty (Strategy n (k n))) (w : ℕ) :
    ∃ A : Algorithm, ∀ (n : ℕ) (P : PartialOrder (Fin n)),
      (∀ s : Finset (Fin n), IsAntichain P.le (s : Set (Fin n)) → s.card ≤ w) →
        (∀ i, colour A P i < ∑ i ∈ Finset.Icc 1 w, i * i * k i) ∧
          ∀ i j, colour A P i = colour A P j → P.le i j ∨ P.le j i := by
  classical
  let S' : ∀ n, 1 ≤ n → Strategy n (k n) := fun n hn => (S n hn).some
  have : Nonempty (Col k) := by
    have h := (S' 1 le_rfl).pos (fun _ _ => True) (fun _ _ => k 1)
      ⟨⟨1, fun _ => trivial⟩, fun a b _ => ⟨1, fun _ => trivial, Subsingleton.elim _ _⟩⟩
      (S' 1 le_rfl).start 0 0 trivial
    exact ⟨⟨1, 0, 0, ⟨0, h⟩⟩⟩
  let F : Finset (Col k) := (Finset.Icc 1 w).sigma fun _ => univ
  have hF : F.card = ∑ i ∈ Finset.Icc 1 w, i * i * k i := by
    simp [F, Finset.card_sigma, mul_assoc]
  have memF : ∀ c : Col k, c.1 ≤ w → c ∈ F := by
    rintro ⟨i, g⟩ h
    have h1 : 1 ≤ i := Nat.zero_lt_of_lt g.1.2
    exact Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨h1, h⟩, Finset.mem_univ _⟩
  let enc : Col k → ℕ := fun c => if h : c ∈ F then F.equivFin ⟨c, h⟩ else 0
  refine ⟨fun n R => enc (col S' w (n + 1) R (Fin.last n)), fun n P hP => ?_⟩
  have h1 := col_ok S' w n P (fun s _ as => hP s fun a ha b hb hab h => hab (as a ha b hb h))
  have h2 : ∀ i, colour (fun n R => enc (col S' w (n + 1) R (Fin.last n))) P i
      = enc (col S' w n P.le i) := by
    intro i
    rw [col_prefix]
    rfl
  have h3 : ∀ i, col S' w n P.le i ∈ F := fun i =>
    memF _ (@StateOn.lev k (Fin n) P S' w _ _ h1 i trivial)
  refine ⟨fun i => ?_, fun i j e => ?_⟩
  · rw [h2, ← hF]
    simp only [enc, h3, dite_true]
    exact Fin.isLt _
  · rw [h2, h2] at e
    simp only [enc, h3, dite_true] at e
    have e' := congrArg Subtype.val (F.equivFin.injective (Fin.ext e))
    exact @StateOn.comparable k (Fin n) P S' w _ _ h1 i j trivial trivial e'

end OnlineChains
