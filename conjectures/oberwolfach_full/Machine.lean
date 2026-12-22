import conjectures.oberwolfach_full.WindowEnd

namespace Ober.Window

structure Row where
  state : State
  codes : List ℕ

/-- Two bits choose a retained cut, then eight bits each for a turn and
a final exchange. The remaining bits name the next row, with zero used
when only large tables remain. -/
def dest (rows : List Row) (r : Row) (code : ℕ) :=
  (rows[code/262144-1]?).getD r

def step (M : List Kind) (B b : ℕ) (D : List ℕ) (rows : List Row)
    (r : Row) (v code : ℕ) :=
  let s := r.state
  let j := code/4%256
  let y := (Script.pick M j).y
  last s M v b D (code/1024%256) && advance s M v (code%4) j &&
    (if code/262144=0 then decide (32≤v ∧ y≤B)
     else let t := (dest rows r code).state
          decide (y=t.y) && keeps s v t)

def testRow (M : List Kind) (B b : ℕ) (D : List ℕ) (rows : List Row) (r : Row) :=
  let s := r.state
  (List.range (cutoff s B-s.lo)).all fun i =>
    step M B b D rows r (s.lo+i) (r.codes[i]?.getD 0)

def start (a lo : ℕ) : State := ⟨a,lo,[],some []⟩

def check (M : List Kind) (a b B lo : ℕ) (D : List ℕ) (U : List (List ℕ)) (rows : List Row) :=
  decide (⟨0,16,[]⟩ ∈ M ∧ B+b≤47) && Script.offers M B 32 [] U &&
    decide (rows.head?.map Row.state=some (start a lo)) &&
    rows.all (testRow M B b D rows)

variable {M : List Kind} {P D L K : List ℕ} {a b v j B u lo : ℕ}
    {s : State} {rows : List Row} {r : Row}

theorem dest_mem (hr : r ∈ rows) (code : ℕ) : dest rows r code ∈ rows := by
  unfold dest
  cases t : rows[code/262144-1]? with
  | none => exact hr
  | some _ => exact List.mem_of_getElem? t

theorem advance_step (unit : menu M 0 16 []) (h : r.state.valid (menu M) a P)
    (hr : r ∈ rows) (t : step M B b D rows r v j = true) :
    (32≤v ∧ ∃ y ≤ B, Play (menu M) a (v::P) y) ∨
    ∃ r' ∈ rows, r'.state.lo ≤ v ∧ r'.state.valid (menu M) a (v::P) := by
  simp only [step,Bool.and_eq_true] at t
  obtain ⟨⟨_,ad⟩,rest⟩ := t
  have p := advance_sound unit h ad
  split at rest
  · obtain ⟨hv,hy⟩ := of_decide_eq_true rest
    exact .inl ⟨hv,_,hy,p⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
    rw [rest.1] at p
    exact .inr ⟨_,dest_mem hr j,keeps_sound h rest.2 p⟩

theorem remaining (c : Certified (menu M) a b D)
    (eq : (a+b+D.sum)%16=L.sum%16) (p : Play (menu M) a P u)
    (perm : ((K++P)++D).Perm L) : (u+b)%16=K.sum%16 := by
  obtain ⟨w,e⟩ := p.balance c
  rw [← total perm,List.sum_append,List.sum_append] at eq
  omega

theorem walk (unit : menu M 0 16 []) (plain : CanTurn (menu M) B 32 [])
    (bound : B+b ≤ 47) (c : Certified (menu M) a b D)
    (tests : rows.all (testRow M B b D rows) = true)
    (ne : 2 ≤ L.length) (hn : 3 ≤ L.sum) (eq : (a+b+D.sum)%16=L.sum%16)
    (hr : r ∈ rows) (h : r.state.valid (menu M) a P) (nk : K ≠ [])
    (sorted : K.Pairwise (· ≤ ·)) (low : ∀ x ∈ K, r.state.lo ≤ x)
    (perm : ((K++P)++D).Perm L) : OP L := by
  induction K generalizing r P with
  | nil => contradiction
  | cons v K ih =>
    obtain ⟨lb,tk⟩ := List.pairwise_cons.mp sorted
    have e := remaining c eq h.1 perm
    by_cases large : cutoff r.state B ≤ v
    · have z := beyond unit plain c bound large lb e
      exact finish c hn ((z.pre h.1).place ((List.perm_append_comm.append_right _).trans perm))
    have test := List.all_eq_true.mp tests r hr
    have hv := low v (by simp)
    have t := List.all_eq_true.mp test (v-r.state.lo) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hv] at t
    by_cases stop : K=[]
    · subst K
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at e
      simp only [step,Bool.and_eq_true] at t
      exact last_sound unit c h ne hn e perm t.1.1
    have next : ((K++v::P)++D).Perm L := (List.perm_middle.append_right _).trans perm
    rcases advance_step unit h hr t with ⟨hv,y,hy,p⟩|⟨r',hr',le,h'⟩
    · have z := Close.large unit plain c bound hy stop
        (fun x hx => Nat.le_trans hv (lb x hx)) (remaining c eq p next)
      exact finish c hn ((z.pre p).place ((List.perm_append_comm.append_right _).trans next))
    exact ih hr' h' stop tk (fun x hx => Nat.le_trans le (lb x hx)) next

def Works (a b lo : ℕ) (D : List ℕ) :=
  ∀ L K : List ℕ, 2 ≤ L.length → 3 ≤ L.sum → (a+b+D.sum)%16=L.sum%16 →
    K ≠ [] → K.Pairwise (· ≤ ·) → (∀ x ∈ K, lo ≤ x) → (K++D).Perm L → OP L

theorem check_sound {U : List (List ℕ)} (c : Certified (menu M) a b D)
    (test : check M a b B lo D U rows = true) : Works a b lo D := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨unit,bound⟩,plain⟩,first⟩,tests⟩ := test
  intro L K ne hn eq nk sorted low perm
  cases rows with
  | nil => simp at first
  | cons r rs =>
    simp only [List.head?_cons,Option.map_some,Option.some.injEq] at first
    apply walk unit (Script.offers_sound unit plain) bound c tests ne hn eq
      (r:=r) (P:=[]) List.mem_cons_self _ nk sorted
    · rw [first]
      exact low
    · simpa only [List.append_nil] using perm
    · rw [first]
      exact ⟨.empty _,by simp [start],by simp [start]⟩

end Ober.Window
