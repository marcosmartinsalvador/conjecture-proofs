import conjectures.oberwolfach_many.Cover

namespace Ober.Cone

/-- Each row specifies one target length, with its constant term last.
The grid partitions the inputs to those four affine functions. -/
def grid (k x : Form) : Cone :=
  ⟨⟨k.a,0,0,0,x.a⟩,⟨0,k.b,0,0,x.b⟩,⟨0,0,k.c,0,x.c⟩,⟨0,0,0,k.d,x.d⟩⟩

def volume (k : Form) := k.a*(k.b*(k.c*k.d))

def index (k x : Form) := x.a+k.a*(x.b+k.b*(x.c+k.c*x.d))

def coords (k : Form) (i : ℕ) : Form :=
  ⟨i%k.a,i/k.a%k.b,i/k.a/k.b%k.c,i/k.a/k.b/k.c,1⟩

def Run (q : Cone) (k : Form) (lo hi : ℕ) :=
  ∀ i, lo ≤ i → i < hi → Covered (q.compose (grid k (coords k i)))

def scan (q : Cone) (k : Form) (hi : ℕ) : ℕ → List Tree → Bool
  | i, [] => decide (hi ≤ i)
  | i, t::ts => check t (q.compose (grid k (coords k i))) && scan q k hi (i+1) ts

variable {q : Cone} {k x : Form} {lo mid hi : ℕ}

theorem certify_run (ts : List Tree) (h : scan q k hi lo ts = true) : Run q k lo hi := by
  intro i l u
  induction ts generalizing lo with
  | nil => simp [scan] at h; omega
  | cons t ts ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases b : i = lo
    · subst i; exact check_sound t h.1
    exact ih h.2 (by omega)

theorem Run.join (l : Run q k lo mid) (u : Run q k mid hi) : Run q k lo hi := by
  intro i hl hu
  by_cases b : i < mid
  · exact l i hl b
  exact u i (by omega) hu

theorem index_bound {a b i j : ℕ} (hi : i < a) (hj : j < b) : i+a*j < a*b := by
  have := Nat.mul_le_mul_left a hj
  rw [Nat.mul_succ] at this
  omega

theorem digit {a i : ℕ} (h : i < a) (j : ℕ) :
    (i+a*j)%a = i ∧ (i+a*j)/a = j := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem reduce (h : Run q k 0 (volume k))
    (ha : 0 < k.a) (hb : 0 < k.b) (hc : 0 < k.c) (hd : 0 < k.d) : Covered q := by
  intro v e
  let r : Form := ⟨v.a%k.a,v.b%k.b,v.c%k.c,v.d%k.d,1⟩
  let w : Form := ⟨v.a/k.a,v.b/k.b,v.c/k.c,v.d/k.d,1⟩
  have a : r.a < k.a := Nat.mod_lt _ ha
  have b : r.b < k.b := Nat.mod_lt _ hb
  have c : r.c < k.c := Nat.mod_lt _ hc
  have d : r.d < k.d := Nat.mod_lt _ hd
  have lt : index k r < volume k := index_bound a (index_bound b (index_bound c d))
  have inv : coords k (index k r) = r := by
    simp only [coords,index,(digit a _).1,(digit a _).2,(digit b _).1,(digit b _).2,
      (digit c _).1,(digit c _).2]
    rfl
  have step : (grid k r).point w = v := by
    simp only [point,grid,Form.dot,r,w,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_one,
      Nat.div_add_mod]
    rw [← e]
  have z := h _ (Nat.zero_le _) lt w rfl
  rwa [inv,point_compose (v:=w) rfl,step] at z

end Ober.Cone
