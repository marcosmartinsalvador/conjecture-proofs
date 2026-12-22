import conjectures.oberwolfach_full.Coordinates

namespace Ober

structure Ledger where
  n : ℕ
  moving : List Key
  fixed : List Key

namespace Ledger

def m (g : Ledger) := (g.n-1)/2
def N (g : Ledger) (k : ℕ) := g.n+16*k
def M (g : Ledger) (k : ℕ) := modulus g.m k
def all (g : Ledger) := g.moving ++ g.fixed

def pad (g : Ledger) (r s : ℕ) : List Form :=
  if s=4 then []
  else if r=s then
    if g.n%2=0 ∧ g.m%2=0 then [Form.const 0,⟨4,0,g.m/2⟩] else [Form.const 0]
  else if g.n%2=0 ∧ g.m%2=1 then [Form.const 0] else []

def stock (g : Ledger) (r s : ℕ) :=
  g.pad r s ++ (g.all.filter (fun a => a.r==r && a.s==s)).map Key.f

def hasFixed (g : Ledger) (s : ℕ) :=
  g.fixed.contains ⟨s,4,Form.const 0⟩ &&
  g.fixed.contains ⟨0,s,Form.const 0⟩ &&
  g.fixed.contains ⟨1,s,Form.const 0⟩

def ok (g : Ledger) :=
  decide (3 ≤ g.n) &&
  g.moving.all (fun a => decide (a.f.v≠0)) &&
  g.fixed.all (fun a => decide (a.f.v=0)) &&
  g.hasFixed 2 && (decide (g.n%2=1) || g.hasFixed 3) &&
  Inventory.check g.m 2 (g.stock 0 4) &&
  Inventory.check g.m 1 (g.stock 1 4) &&
  Inventory.check g.m 4 (g.stock 0 0) &&
  Inventory.check g.m 2 (g.stock 1 1) &&
  Inventory.check g.m 3 (g.stock 0 1)

def Supplied (g : Ledger) (k : ℕ) (S T : Night) :=
  (∀ a ∈ g.moving, ∀ i < k, a.given g.m k i S T) ∧
  (∀ a ∈ g.fixed, a.given g.m k 0 S T)

variable {g : Ledger} {k d x r s : ℕ} {S T : Night}

theorem size (h : 3≤g.n) (k : ℕ) :
    0 < g.M k ∧ (g.N k-1)/2 = g.M k ∧ (g.N k)%2=g.n%2 ∧ (g.M k)%2=g.m%2 := by
  unfold N M modulus m; omega

theorem ok_size (h : g.ok = true) : 3≤g.n := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1

theorem Supplied.from_stock (u : g.Supplied k S T) (h : g.ok = true)
    (test : Inventory.check g.m d (g.stock r s) = true) (hx : x < g.M k)
    (hn : ∀ a ∈ g.pad r s, ¬ a.val k 0 ≡ x [ZMOD g.M k]) :
    Goal (g.M k) S T r s x := by
  obtain ⟨a,ha,i,hi,t⟩ := Inventory.sound (k:=k) test hx
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hm⟩,hf⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := h
  rcases List.mem_append.mp ha with ha|ha
  · have hv : a.v=0 := by
      unfold pad at ha
      split_ifs at ha <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at ha <;>
        first | (subst a; rfl) | (rcases ha with rfl|rfl <;> rfl)
    rw [Form.count,ite_eq_left hv] at hi
    have := show i=0 by omega
    subst i
    exact False.elim (hn _ ha t)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp only [List.mem_filter,all,List.mem_append,Bool.and_eq_true,beq_iff_eq] at hb
  obtain ⟨hb,rfl,rfl⟩ := hb
  have H : b.given g.m k i S T := by
    rcases hb with hb|hb
    · rw [Form.count,ite_eq_right (hm _ hb)] at hi
      exact u.1 _ hb i hi
    rw [Form.count,ite_eq_left (hf _ hb)] at hi
    rw [show i=0 by omega]
    exact u.2 _ hb
  unfold Key.given at H
  rw [col_eq t,col_nat (show x<modulus g.m k from hx)] at H
  exact H

theorem Supplied.sound (u : g.Supplied k S T) (h : g.ok = true) :
    Hits (g.N k) (sides S) ∧ Hits (g.N k) (sides T) ∧
      Complete (g.N k) ((g.N k-1)/2) S T := by
  have hn := ok_size h
  obtain ⟨hm,eq,ep,em⟩ := size hn k
  have raw := h
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hf⟩,hg⟩,v₀⟩,v₁⟩,e₀⟩,e₁⟩,e₂⟩ := h
  have fix (s : ℕ) (l : 2≤s) (a : 2*g.M k+(s-2)<g.N k) :
      Goal (g.M k) S T s 4 0 ∧ Goal (g.M k) S T 0 s 0 ∧ Goal (g.M k) S T 1 s 0 := by
    have fh : g.hasFixed s = true := by
      rcases show s=2 ∨ (s=3 ∧ g.n%2=0) by omega with rfl|⟨rfl,h3⟩
      · exact hf
      exact hg.resolve_left (by omega)
    simp only [hasFixed,Bool.and_eq_true,List.contains_iff_mem] at fh
    have aux (r s : ℕ) (b : (⟨r,s,Form.const 0⟩ : Key) ∈ g.fixed) :
        Goal (g.M k) S T r s 0 := by
      have t := u.2 _ b
      simp only [Key.given,Form.val_const,col_nat (show 0<modulus g.m k from hm)] at t
      exact t
    exact ⟨aux _ _ fh.1.1,aux _ _ fh.1.2,aux _ _ fh.2⟩
  have row (x : ℕ) (hx : x<g.N k) :
      (∃ y, (x,y)∈sides S) ∧ (∃ y, (x,y)∈sides T) := by
    by_cases small : x<g.M k
    · simpa [Goal,diner,seat] using u.from_stock raw v₀ small (by simp [pad])
    by_cases mid : x<2*g.M k
    · have h := u.from_stock raw v₁ (x:=x-g.M k) (by omega) (by simp [pad])
      simpa [Goal,diner,seat,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using h
    have h := (fix (x-2*g.M k+2) (by omega) (by omega)).1
    rw [Goal,ite_eq_left rfl,diner,ite_eq_right (by omega),
      show 2*g.M k+(x-2*g.M k+2-2)=x by omega] at h
    exact h
  refine ⟨fun x hx => (row x hx).1,fun x hx => (row x hx).2,?_⟩
  rw [eq]
  intro r s d req
  unfold Required at req
  obtain ⟨hr,hrs,w⟩ := req
  split at w
  · rename_i hs
    have hd : d<g.M k := by split at w <;> omega
    have not0 : 0 ≡ (d:ℤ) [ZMOD g.M k] → d=0 := by
      intro hx
      have t := col_eq hx
      rw [col_nat hd] at t
      simpa [col] using t.symm
    have nh : ∀ a ∈ g.pad r s, ¬ a.val k 0 ≡ d [ZMOD g.M k] := by
      intro a ha he
      have zero (h : a = Form.const 0) : d=0 := by
        subst a
        exact not0 (by simpa using he)
      unfold pad at ha
      rw [ite_eq_right (by omega)] at ha
      split at ha
      · rename_i er
        rw [ite_eq_left er] at w
        split at ha
        · rename_i even
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with ha | rfl
          · have := zero ha; omega
          have ht : (⟨4,0,g.m/2⟩ : Form).val k 0 = ((g.M k/2 : ℕ):ℤ) := by
            simp only [Form.val,M,modulus]; omega
          rw [ht] at he
          have a := col_eq he
          rw [col_nat (show g.M k/2<g.M k by omega),col_nat hd] at a
          omega
        · have := zero (by simpa using ha); omega
      · rename_i ne
        rw [ite_eq_right ne] at w
        split at ha
        · have := zero (by simpa using ha); omega
        simp at ha
    have t : Goal (g.M k) S T r s d := by
      rcases show (r=0 ∧ s=0) ∨ (r=0 ∧ s=1) ∨ (r=1 ∧ s=1) by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact u.from_stock raw e₀ hd nh
      · exact u.from_stock raw e₂ hd nh
      · exact u.from_stock raw e₁ hd nh
    rwa [Goal,ite_eq_right (by omega)] at t
  · rename_i hs
    obtain ⟨b,rfl⟩ := w
    have t := fix s (by omega) b
    have es : s≠4 := by omega
    rcases show r=0 ∨ r=1 by omega with rfl|rfl
    · simpa only [Goal,ite_eq_right es] using t.2.1
    · simpa only [Goal,ite_eq_right es] using t.2.2

end Ledger
end Ober
