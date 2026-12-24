import conjectures.oberwolfach_3_4.Transport

/-! Kirkman frames: rows of triples that miss one group each. A point is a
pair (group, place). -/

namespace Ober

abbrev Point := ℕ × ℕ

def people (g : ℕ → ℕ) (i : ℕ) : List Point := (List.range (g i)).map (Prod.mk i)

/-- Group `i` has `g i / 2` rows, each of which cuts the other groups into
triples. Any two points of different groups share a triple. -/
def Frame (I : List ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ R : ℕ → ℕ → List (List Point),
    (∀ i ∈ I, ∀ k < g i / 2, (∀ T ∈ R i k, T.length = 3) ∧
      (R i k).flatten.Perm ((I.erase i).flatMap (people g))) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x < g i, ∀ y < g j,
      ∃ l ∈ I, ∃ k < g l / 2, ∃ T ∈ R l k, (i,x) ∈ T ∧ (j,y) ∈ T

theorem Frame.perm {I J : List ℕ} {g : ℕ → ℕ} (h : Frame I g) (p : I.Perm J) : Frame J g := by
  obtain ⟨R,h₁,h₂⟩ := h
  refine ⟨R,?_,?_⟩
  · intro i hi k hk
    obtain ⟨a,b⟩ := h₁ i (p.mem_iff.mpr hi) k hk
    exact ⟨a,b.trans ((p.erase i).flatMap_right _)⟩
  · intro i hi j hj ne x hx y hy
    obtain ⟨l,hl,r⟩ := h₂ i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj) ne x hx y hy
    exact ⟨l,p.mem_iff.mp hl,r⟩

theorem erase_map {f : ℕ → ℕ} (hf : f.Injective) (I : List ℕ) (i : ℕ) :
    (I.map f).erase (f i) = (I.erase i).map f := by
  induction I with
  | nil => rfl
  | cons x I ih =>
    simp only [List.map_cons, List.erase_cons, beq_iff_eq, hf.eq_iff]
    split
    · rfl
    · rw [ih, List.map_cons]

theorem Frame.rename {I : List ℕ} {g g' : ℕ → ℕ} (h : Frame I g) (f : ℕ → ℕ)
    (hf : f.Injective) (e : ∀ i ∈ I, g' (f i) = g i) : Frame (I.map f) g' := by
  classical
  obtain ⟨R,h₁,h₂⟩ := h
  let u (p : Point) : Point := (f p.1,p.2)
  let R' (i k : ℕ) : List (List Point) := (R (Function.invFun f i) k).map (List.map u)
  have hR (i k) : R' (f i) k = (R i k).map (List.map u) := by
    simp only [R', Function.leftInverse_invFun hf i]
  refine ⟨R',?_,?_⟩
  · intro i hi k hk
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hi
    rw [e i mi] at hk
    obtain ⟨a,b⟩ := h₁ i mi k hk
    rw [hR]
    refine ⟨?_,?_⟩
    · intro T hT
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
      rw [List.length_map]; exact a U hU
    · rw [← List.map_flatten, erase_map hf, List.flatMap_map]
      apply (b.map u).trans
      rw [List.map_flatMap]
      apply List.Perm.of_eq
      apply List.flatMap_congr
      intro j hj
      simp only [people, List.map_map, e j (List.mem_of_mem_erase hj)]
      rfl
  · intro i hi j hj ne x hx y hy
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp hj
    rw [e i mi] at hx
    rw [e j mj] at hy
    obtain ⟨l,hl,k,hk,T,hT,a,b⟩ := h₂ i mi j mj (by rintro rfl; exact ne rfl) x hx y hy
    refine ⟨f l,List.mem_map_of_mem hl,k,by rw [e l hl]; exact hk,T.map u,?_,?_,?_⟩
    · rw [hR]; exact List.mem_map_of_mem hT
    · exact List.mem_map.mpr ⟨_,a,rfl⟩
    · exact List.mem_map.mpr ⟨_,b,rfl⟩

theorem flatten_bind {α β : Type} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap fun a => (f a).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.flatten_append, ih]

/-- Every two indices lie in exactly one block: from each index the blocks
through it cut the other indices into parts. -/
def Blocks (I : List ℕ) (B : List (List ℕ)) : Prop :=
  ∀ i ∈ I, ((B.filter (i ∈ ·)).flatMap (·.erase i)).Perm (I.erase i)

theorem Frame.join {I : List ℕ} {B : List (List ℕ)} {g : ℕ → ℕ} (hB : Blocks I B)
    (h : ∀ b ∈ B, Frame b g) : Frame I g := by
  classical
  choose! R h₁ h₂ using h
  refine ⟨fun i k => (B.filter (i ∈ ·)).flatMap fun b => R b i k,?_,?_⟩
  · intro i hi k hk
    refine ⟨?_,?_⟩
    · intro T hT
      obtain ⟨b,hb,hT⟩ := List.mem_flatMap.mp hT
      obtain ⟨hb,m⟩ := List.mem_filter.mp hb
      exact (h₁ b hb i (by simpa using m) k hk).1 T hT
    · refine List.Perm.trans ?_ ((hB i hi).flatMap_right _)
      rw [flatten_bind, List.flatMap_assoc]
      apply List.Perm.flatMap_left
      intro b hb
      obtain ⟨hb,m⟩ := List.mem_filter.mp hb
      exact (h₁ b hb i (by simpa using m) k hk).2
  · intro i hi j hj ne x hx y hy
    have mj : j ∈ I.erase i := (List.mem_erase_of_ne (Ne.symm ne)).mpr hj
    obtain ⟨b,hb,mj⟩ := List.mem_flatMap.mp ((hB i hi).mem_iff.mpr mj)
    obtain ⟨hb,mi⟩ := List.mem_filter.mp hb
    obtain ⟨l,hl,k,hk,T,hT,r⟩ := h₂ b hb i (by simpa using mi) j (List.mem_of_mem_erase mj)
      ne x hx y hy
    have sub : l ∈ I := by
      by_cases e : l = i
      · exact e ▸ hi
      · exact List.mem_of_mem_erase ((hB i hi).mem_iff.mp (List.mem_flatMap.mpr
          ⟨b,List.mem_filter.mpr ⟨hb,mi⟩,(List.mem_erase_of_ne e).mpr hl⟩))
    exact ⟨l,sub,k,hk,T,List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,by simpa using hl⟩,hT⟩,r⟩

/-- Twelve places in every group, except six in group `z`. -/
def twelve (z i : ℕ) : ℕ := if i = z then 6 else 12

/-- The two families: `u` groups of 12, without or with one group of 6. -/
def Plain (u : ℕ) : Prop := Frame (List.range u) fun _ => 12
def Mixed (u : ℕ) : Prop := Frame (List.range (u+1)) (twelve u)

theorem exists_rename (b : List ℕ) (nd : b.Nodup) :
    ∃ f : ℕ → ℕ, f.Injective ∧ (List.range b.length).map f = b := by
  let M := b.sum + 1
  have big {x : ℕ} (h : x ∈ b) : x < M := Nat.lt_succ_of_le (List.le_sum_of_mem h)
  refine ⟨fun i => if h : i < b.length then b[i] else M + i,?_,?_⟩
  · intro i j e
    simp only at e
    split at e <;> split at e
    · exact (List.Nodup.getElem_inj_iff nd).mp e
    · have := big (List.getElem_mem (l:=b) (by assumption : i < b.length)); omega
    · have := big (List.getElem_mem (l:=b) (by assumption : j < b.length)); omega
    · omega
  · apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [h₂]

theorem frame_plain {b : List ℕ} {z : ℕ} (nd : b.Nodup) (hz : z ∉ b)
    (h : Plain b.length) : Frame b (twelve z) := by
  obtain ⟨f,hf,e⟩ := exists_rename b nd
  have := h.rename (g':=twelve z) f hf (by
    intro i hi
    have m : f i ∈ b := by rw [← e]; exact List.mem_map_of_mem hi
    have : f i ≠ z := by rintro rfl; exact hz m
    simp [twelve, this])
  rwa [e] at this

theorem frame_all {b : List ℕ} (nd : b.Nodup) (h : Plain b.length) :
    Frame b fun _ => 12 := by
  obtain ⟨f,hf,e⟩ := exists_rename b nd
  have := h.rename (g':=fun _ => 12) f hf (by intros; rfl)
  rwa [e] at this

theorem frame_mixed {b : List ℕ} {z : ℕ} (nd : b.Nodup) (hz : z ∈ b)
    (h : Mixed (b.length-1)) : Frame b (twelve z) := by
  have p : (b.erase z ++ [z]).Perm b :=
    List.perm_append_comm.trans (List.perm_cons_erase hz).symm
  have len : (b.erase z ++ [z]).length = b.length := p.length_eq
  have pos : 0 < b.length := List.length_pos_of_mem hz
  obtain ⟨f,hf,e⟩ := exists_rename _ (p.symm.nodup nd)
  rw [len] at e
  have last : f (b.length-1) = z := by
    have : ((List.range b.length).map f)[b.length-1]? = (b.erase z ++ [z])[b.length-1]? := by rw [e]
    rw [List.getElem?_append_right (by rw [List.length_erase_of_mem hz])] at this
    simpa [List.length_erase_of_mem hz, pos] using this
  have := h.rename (g':=twelve z) f hf (by
    intro i _
    simp only [twelve, ← last, hf.eq_iff])
  rw [Nat.sub_add_cancel pos, e] at this
  exact this.perm p

end Ober
