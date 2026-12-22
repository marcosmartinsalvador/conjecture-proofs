import conjectures.oberwolfach_many.Timing

namespace Ober

/-- A path starts with one mandatory link. It can be extended by
pairs of arms around a turn or by a straight tail. -/
inductive Cap
  | start (s : ℕ) (u w : Bool) (p : Link)
  | wrap (s : ℕ) (p : Shell) (core : Cap)
  | tail (s : ℕ) (p : Link) (core : Cap)

structure Info where
  src : Port
  dst : Port
  len : Form
  bits : ℕ
  ok : Bool

namespace Cap
open Clock

def beginAt (c : Clock) (s : ℕ) (u w : Bool) (p : Link) : Info :=
  ⟨(cut s u,p.src-Shell.off u),(cut s w,p.dst-Shell.off w),
    Form.const p.len, ticket s p,
    decide (tick c s = 4 ∧ Shell.off u ≤ p.src ∧ Shell.off w ≤ p.dst)⟩

def around (c : Clock) (s : ℕ) (p : Shell) (q : Info) : Info :=
  ⟨(cut s p.up,p.x),(cut s p.up,p.y),
    q.len.add ((Form.unit (tick c s)).mul p.len),
    q.bits ||| (ticket s p.a ||| ticket s p.b),
    q.ok && decide (p.legal ∧ (tick c s = 4 ∨ p.repeats) ∧
      q.src = (cut s (!p.up),p.u) ∧ q.dst = (cut s (!p.up),p.v))⟩

def extend (c : Clock) (s : ℕ) (p : Link) (q : Info) : Info :=
  ⟨q.src,(s+1,p.src),q.len.add ((Form.unit (tick c s)).mul p.len),
    q.bits ||| ticket s p, q.ok && decide (q.dst = (s,p.src) ∧ p.dst = p.src+16)⟩

def info (c : Clock) : Cap → Info
  | start s u w p => beginAt c s u w p
  | wrap s p a => around c s p (info c a)
  | tail s p a => extend c s p (info c a)

def Real (c : Clock) (v : Form) (q : Info) :=
  ∃ E, Span (addr c v q.src) (addr c v q.dst) (q.len.dot v) E ∧
    Reports c v q.bits E

variable {c : Clock} {s : ℕ} {u w : Bool} {v : Form} {q : Info}

theorem first {p : Link} (he : v.e = 1) (ok : (beginAt c s u w p).ok = true) :
    Real c v (beginAt c s u w p) := by
  simp only [beginAt,decide_eq_true_eq] at ok
  have hc := mandatory he ok.1
  have eq (z : ℕ) (b : Bool) (h : Shell.off b ≤ z) :
      addr c v (cut s b,z-Shell.off b) = z+16*time c v s := by
    rw [locate,hc]
    cases b <;> simp [Shell.off,Shell.base] at *; omega
  refine ⟨edges (time c v s) p,?_,?_⟩
  · simp only [beginAt,eq _ _ ok.2.1,eq _ _ ok.2.2,Form.dot_const he]
    exact single_span _ _
  intro j i hi b t l a
  obtain ⟨rfl,h⟩ := ticket_read (p:=p) hi b
  rw [hc] at a
  exact h _ |>.mono (by rw [show t = time c v j by omega]; exact fun _ e => e)

theorem around_sound {p : Shell} (he : v.e = 1)
    (ok : (around c s p q).ok = true) (ih : q.ok = true → Real c v q) :
    Real c v (around c s p q) := by
  simp only [around,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hq,hp,loop,a,b⟩ := ok
  obtain ⟨E,k,h⟩ := ih hq
  rw [a,b,locate,locate] at k
  have hh := Shell.grow hp (loop.imp_left (mandatory he)) k
  exact ⟨_,by simpa only [around,locate,Form.dot_add,Form.dot_mul,Form.dot_unit,count]
    using hh,h.union (Reports.shell c v s p)⟩

theorem straight {p : Link} {x k : ℕ} {E : Arc → Prop} (hp : p.dst = p.src+16)
    (h : Span x (p.src+16*s) k E) (n : ℕ) :
    Span x (p.src+16*(s+n)) (k+n*p.len)
      (fun a => E a ∨ ∃ t, s ≤ t ∧ t < s+n ∧ edges t p a) := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    apply h.mono
    rintro a (ha|⟨t,_,_,_⟩)
    · exact ha
    omega
  | succ n ih =>
    have add := single_span (s+n) p
    rw [hp,show p.src+16+16*(s+n) = p.src+16*(s+(n+1)) by omega] at add
    rw [Nat.succ_mul n p.len,← Nat.add_assoc k]
    apply (ih.append add).mono
    rintro a (ha|⟨t,l,r,e⟩)
    · exact .inl (.inl ha)
    by_cases b : t = s+n
    · exact .inr (b ▸ e)
    exact .inl (.inr ⟨t,l,by omega,e⟩)

theorem extend_sound {p : Link} (ok : (extend c s p q).ok = true)
    (ih : q.ok = true → Real c v q) : Real c v (extend c s p q) := by
  simp only [extend,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hq,b,hp⟩ := ok
  obtain ⟨E,k,h⟩ := ih hq
  rw [b] at k
  have hh := straight (s:=time c v s) hp k (count c v s)
  refine ⟨_,?_,h.union (B:=fun a => ∃ t, time c v s ≤ t ∧ t < time c v s + count c v s ∧
    edges t p a) ?_⟩
  · simpa only [extend,addr,next,Form.dot_add,Form.dot_mul,Form.dot_unit,count] using hh
  intro j i hi b t l r
  obtain ⟨rfl,g⟩ := ticket_read (p:=p) hi b
  exact (g t).mono (fun _ e => ⟨t,l,r,e⟩)

theorem sound (a : Cap) (he : v.e = 1) (ok : (info c a).ok = true) :
    Real c v (info c a) := by
  induction a with
  | start => exact first he ok
  | wrap _ _ _ ih => exact around_sound he ok ih
  | tail _ _ _ ih => exact extend_sound ok ih

end Cap
end Ober
