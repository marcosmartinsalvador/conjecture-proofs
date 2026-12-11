import conjectures.tripartite_c5.SplitList
import conjectures.tripartite_c5.Data

/-!
The two explicit families of PROOF.md, section 3, and the finite list of small direct cases
of section 5.
-/

namespace TripartiteC5

/-! ### Family 1: `K_{m,3m,3m}` -/

/-- Colouring for family 1, as bit masks: `sig1 g h` is bit `h` of the mask of `g`. -/
def sig1 (g h : Grp) : Bool :=
  (([112, 0, 0, 0, 768, 1536, 1280, 0, 33, 65, 17, 0] : List ℕ).getD g.val 0).testBit h.val

def w1a : Word := ![0, 4, 8, 5, 10]
def w1b : Word := ![0, 5, 9, 6, 8]
def w1c : Word := ![0, 6, 10, 4, 9]

/-- Which groups are used by family 1. -/
def b1 : Grp → ℕ := ![1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0]

theorem valid1 : Valid sig1 w1a ∧ Valid sig1 w1b ∧ Valid sig1 w1c := by
  unfold Valid; decide +kernel

theorem cnt1 : ∀ g h : Grp, gpart g ≠ gpart h →
    cnt w1a g h + cnt w1b g h + cnt w1c g h = b1 g * b1 h := by
  decide +kernel

theorem family1 (m : ℕ) : HasC5Decomposition m (3 * m) (3 * m) := by
  refine splitting_list sig1 (fun g => m * b1 g) [(w1a, m * m), (w1b, m * m), (w1c, m * m)]
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact valid1.1
    · exact valid1.2.1
    · exact valid1.2.2
  · intro g h hgh
    have := cnt1 g h hgh
    simp only [count, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    calc m * m * cnt w1a g h + (m * m * cnt w1b g h + (m * m * cnt w1c g h + 0))
        = m * m * (cnt w1a g h + cnt w1b g h + cnt w1c g h) := by ring
      _ = m * b1 g * (m * b1 h) := by rw [this]; ring
  · simp [b1]
  · simp [b1]; ring
  · simp [b1]; ring

/-! ### Family 2: `K_{2m,2m,4m}` -/

def sig2 (g h : Grp) : Bool :=
  (([304, 2096, 0, 0, 1792, 3584, 0, 0, 34, 3, 3, 17] : List ℕ).getD g.val 0).testBit h.val

def w2a : Word := ![0, 4, 8, 5, 10]
def w2b : Word := ![1, 5, 11, 4, 10]
def w2c : Word := ![4, 9, 0, 8, 1]
def w2d : Word := ![5, 9, 1, 11, 0]

def b2 : Grp → ℕ := ![1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1]

theorem valid2 : Valid sig2 w2a ∧ Valid sig2 w2b ∧ Valid sig2 w2c ∧ Valid sig2 w2d := by
  unfold Valid; decide +kernel

theorem cnt2 : ∀ g h : Grp, gpart g ≠ gpart h →
    cnt w2a g h + cnt w2b g h + cnt w2c g h + cnt w2d g h = b2 g * b2 h := by
  decide +kernel

theorem family2 (m : ℕ) : HasC5Decomposition (2 * m) (2 * m) (4 * m) := by
  refine splitting_list sig2 (fun g => m * b2 g)
    [(w2a, m * m), (w2b, m * m), (w2c, m * m), (w2d, m * m)] ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact valid2.1
    · exact valid2.2.1
    · exact valid2.2.2.1
    · exact valid2.2.2.2
  · intro g h hgh
    have := cnt2 g h hgh
    simp only [count, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    calc m * m * cnt w2a g h + (m * m * cnt w2b g h + (m * m * cnt w2c g h
          + (m * m * cnt w2d g h + 0)))
        = m * m * (cnt w2a g h + cnt w2b g h + cnt w2c g h + cnt w2d g h) := by ring
      _ = m * b2 g * (m * b2 h) := by rw [this]; ring
  · simp [b2]; ring
  · simp [b2]; ring
  · simp [b2]; ring

/-! ### Small direct cases

Test (5) is evaluated by `cond5N` in natural-number arithmetic (fast in the kernel). The
values of `wR`, `vR`, `uR` depend only on the residues `(n + 1) % 4` of the three sizes and on
`i, j, k < 4`; they are read from the packed table `tabWVU` (ten bits per entry: `w`,
`v - 24`, `u - 96`), whose entries are checked against the definitions by `tabChk_true`. -/

/-- Packed table of `wR`, `vR`, `uR`: entry `(a, b, c)` holds 64 ten-bit values. -/
def tabWVU : List ℕ :=
  [2192020858240012005140836100263801356664751959400912288198215177874068342134196709931473300328970850484702392349747901459272697392541704592467532209600188899293107091645317942163042030304736621,
   0,
   3922330514422501802667680221188084463313747475266136700980595842820110486801056101957640848526524522209517815473926063136390910510567930428291457550516780538122115800350191614010858340061498358,
   0,
   0,
   0,
   0,
   0,
   1392608772932030559836816487577177318307201851884351466929230561418620611148783682002493620978730664463291413983337367135330406824661868626201591678500748928375688387387670896745758644073327550,
   0,
   2518569906569674578689382696712920581866157192967235674921218426029680165693511250437473954972332232555714817202761398806929751110143899299498581228907019333968941407681320252285465463239630775,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   2283450240686768281470459298258601327805799604800843288813828513357212986911869816120261348381714718168782856795386448233697572646475292526984714169792545126476071625877278254586932147048153600,
   0,
   3443136646460058037527917376874829236312179325545980277090183416509285993015211234039393806949817935342626981501218885356834867691697813355937783136745824052841643375594590955072012241048998400,
   0,
   0,
   0,
   0,
   0,
   1160661049170779853109693283513076856001649331118431580099493442765087029173528323482912967095958989690386801365571297469048073501093694714197638280381165997195175954454482777417027688226624000,
   0,
   4206630511994816699535732278696466041528165177731838350595507304984039939878429446765462260365924869940953088663925452195522311912587028292101599952714768073959148848461727161327392361204564400,
   3642455571905764353204258881302233952901819866327372616949627664282961944712951090718929950473926311128406557779181984062486021415629341940534040186685123643136658380579082439517184141754523575,
   0,
   270916055235624502764495438015702808957917339545145120900536672518583787036916083229591959796064377795440029860862220919456606012976931988831237186618295292938588717001904826297737131999292350,
   0,
   0,
   0,
   0,
   0,
   2800637796726093972729346899595452109914879295704439391755244314041250616864635135698069116520255737647050583872929987670063867317672298669508268674476857194903350770489217214189434623254023158,
   0,
   1068135192903924003491972180334618439152999936280444206504271744949457416091846955803095418419885073491508966768051489402677791860234236388912194085339981726891950158033089689523949567249069421,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   3442040172638141276581110876953117186747843844747748294902862895067599896836698290684132183477686718411973154900744044711344330843346263567340140247433160071522538597453012444434490462071718400,
   0,
   1740443336845038980057230201826500444843066741931477147621132239557799542853341441438254029611663695859014191680355605133271250043746766164072550151971818030068619901218420624789984187937065350,
   0,
   0,
   0,
   0,
   0,
   2521898487809703257387273533135064494662532512465169267937868158593861539710278242228635975388287066887048954796978658579073442641609930209953285192669851934049289425404306566248978295651059766,
   0,
   142715640042809443363234534946743763326931236795906140352389924494314711568271031560338006721000371857196202273243303775704852547922046839400885516035896983807292571812418722536602676075729700]

/-- The packed entry for residues `a, b, c` and `i, j, k`. -/
def wvu (a b c i j k : ℕ) : ℕ :=
  (tabWVU.getD (a + 4 * b + 16 * c) 0 >>> (10 * (i + 4 * j + 16 * k))) % 1024

/-- The entry agrees with the definitions. -/
def tabOK (a b c i j k : ℕ) : Bool :=
  decide (wR ![(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1] i j k = ((wvu a b c i j k % 8 : ℕ) : ℤ)) &&
  decide (vR ![(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1] i j k =
    ((24 + wvu a b c i j k / 8 % 8 : ℕ) : ℤ)) &&
  decide (uR ![(a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1] i j k = ((96 + wvu a b c i j k / 64 : ℕ) : ℤ))

/-- All entries of the table, checked against the definitions. -/
def tabChk : Bool :=
  (List.range 4096).all fun n =>
    !(n % 4 % 2 == n / 4 % 4 % 2 && n / 4 % 4 % 2 == n / 16 % 4 % 2) ||
      tabOK (n % 4) (n / 4 % 4) (n / 16 % 4) (n / 64 % 4) (n / 256 % 4) (n / 1024)

theorem tabChk_true : tabChk = true := by decide +kernel

theorem tabOK_all {a b c i j k : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hi : i < 4)
    (hj : j < 4) (hk : k < 4) (h1 : a % 2 = b % 2) (h2 : b % 2 = c % 2) :
    tabOK a b c i j k = true := by
  have := tabChk_true
  unfold tabChk at this
  rw [List.all_eq_true] at this
  have hn := this (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k)
    (List.mem_range.2 (by omega))
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ : (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) % 4 = a ∧
      (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) / 4 % 4 = b ∧
      (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) / 16 % 4 = c ∧
      (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) / 64 % 4 = i ∧
      (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) / 256 % 4 = j ∧
      (a + 4 * b + 16 * c + 64 * i + 256 * j + 1024 * k) / 1024 = k := by
    clear h1 h2 hn this; omega
  rw [e1, e2, e3, e4, e5, e6] at hn
  simpa [h1, h2] using hn

/-- Test (5) in natural numbers; `cond5_of_cond5N` shows it implies `Cond5`. -/
def cond5N (r s t : ℕ) : Bool :=
  let P := wvu ((r + 1) % 4) ((s + 1) % 4) ((t + 1) % 4) (iN r) (jN r s) (kN s t)
  let z := (4 * r * s - t * (r + s)) / 10
  let y := z + r * (t - s) / 2
  let x := z + s * (t - r) / 2
  let Y := 24 + P / 8 % 8 + 32 * lN s t
  let X := 96 + P / 64 + 96 * mN r + 64 * nN r s + 32 * lN s t
  Nat.ble Y y && Nat.ble (P % 8) z && Nat.ble ((z - P % 8) / 8) ((y - Y) / 8 + 3) &&
    Nat.ble X x && Nat.ble ((y - Y) / 8 + 18) (2 * ((x - X) / 8))

theorem cond5_of_cond5N {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (hp1 : r % 2 = s % 2)
    (hp2 : s % 2 = t % 2) (hz : t * (r + s) ≤ 4 * r * s) (h : cond5N r s t = true) :
    Cond5 r s t := by
  have ht := tabOK_all (a := (r + 1) % 4) (b := (s + 1) % 4) (c := (t + 1) % 4)
    (i := iN r) (j := jN r s) (k := kN s t) (by omega) (by omega) (by omega)
    (by unfold iN; omega) (by unfold jN; omega) (by unfold kN; omega) (by omega) (by omega)
  unfold tabOK at ht
  rw [Bool.and_eq_true, Bool.and_eq_true] at ht
  have hw := of_decide_eq_true ht.1.1
  have hv := of_decide_eq_true ht.1.2
  have hu := of_decide_eq_true ht.2
  have hA : (4 : ℤ) * r * s - t * (r + s) = ((4 * r * s - t * (r + s) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hz]; ring
  have hB : (r : ℤ) * ((t : ℤ) - s) = ((r * (t - s) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hst]
  have hC : (s : ℤ) * ((t : ℤ) - r) = ((s * (t - r) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_trans hrs hst)]
  have he : eT r s t = ![(((r + 1) % 4 : ℕ) : ℤ) - 1, (((s + 1) % 4 : ℕ) : ℤ) - 1,
      (((t + 1) % 4 : ℕ) : ℤ) - 1] := rfl
  unfold Cond5 XZ YZ ZZ xZ yZ zZ
  rw [he, hw, hv, hu, hA, hB, hC]
  simp only [cond5N, Bool.and_eq_true, Nat.ble_eq] at h
  generalize 4 * r * s - t * (r + s) = A at h ⊢
  generalize r * (t - s) = B at h ⊢
  generalize s * (t - r) = C at h ⊢
  generalize wvu ((r + 1) % 4) ((s + 1) % 4) ((t + 1) % 4) (iN r) (jN r s) (kN s t) = P at h ⊢
  omega

/-- The scan of row `r`: every admissible `(r, s, t)` with `s < 3r`, other than `(r, r, 2r)`,
passes test (5) or has a direct table. Here `s = r + 2a` and `t = s + 2b`. -/
def rowB (hd : ℕ → ℕ → ℕ → Bool) (r : ℕ) : Bool :=
  (List.range r).all fun a =>
    (List.range ((4 * r * (r + 2 * a) / (r + (r + 2 * a)) - (r + 2 * a)) / 2 + 1)).all fun b =>
      !((r * (r + 2 * a) + r * (r + 2 * a + 2 * b) + (r + 2 * a) * (r + 2 * a + 2 * b)) % 5
          == 0) ||
        (a == 0 && 2 * b == r) || cond5N r (r + 2 * a) (r + 2 * a + 2 * b) ||
        hd r (r + 2 * a) (r + 2 * a + 2 * b)

theorem small_direct_of (hd : ℕ → ℕ → ℕ → Bool) (hscan : ∀ r, r < 100 → rowB hd r = true)
    {r s t : ℕ} (hr0 : 0 < r) (hr : r < 100) (hrs : r ≤ s) (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h5 : 5 ∣ r * s + r * t + s * t)
    (hz : t * (r + s) ≤ 4 * r * s) (h3 : s ≠ 3 * r) (h2 : ¬(r = s ∧ t = 2 * r))
    (hc : ¬Cond5 r s t) : hd r s t = true := by
  have hs3 : s < 3 * r := by
    have h1 : s * (r + s) ≤ t * (r + s) := Nat.mul_le_mul_right _ hst
    have : s ≤ 3 * r := by nlinarith
    omega
  have hrow := hscan r hr
  unfold rowB at hrow
  rw [List.all_eq_true] at hrow
  have ha := hrow ((s - r) / 2) (List.mem_range.2 (by omega))
  beta_reduce at ha
  have hsr : r + 2 * ((s - r) / 2) = s := by omega
  rw [hsr, List.all_eq_true] at ha
  have hM : t ≤ 4 * r * s / (r + s) := (Nat.le_div_iff_mul_le (by omega)).2 hz
  have hb := ha ((t - s) / 2) (List.mem_range.2 (by omega))
  beta_reduce at hb
  have hts : s + 2 * ((t - s) / 2) = t := by omega
  rw [hts] at hb
  have h5' : (r * s + r * t + s * t) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  simp only [h5', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · simp at hb
  · omega
  · exact absurd (cond5_of_cond5N hrs hst hp1 hp2 hz hb) hc
  · exact hb

theorem scan_of_blocks (hd : ℕ → ℕ → ℕ → Bool)
    (h0 : (List.range' 0 40).all (rowB hd) = true) (h1 : (List.range' 40 20).all (rowB hd) = true)
    (h2 : (List.range' 60 15).all (rowB hd) = true) (h3 : (List.range' 75 13).all (rowB hd) = true)
    (h4 : (List.range' 88 12).all (rowB hd) = true) : ∀ r, r < 100 → rowB hd r = true := by
  intro r hr
  rw [List.all_eq_true] at h0 h1 h2 h3 h4
  by_cases c0 : r < 40
  · exact h0 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c1 : r < 60
  · exact h1 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c2 : r < 75
  · exact h2 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c3 : r < 88
  · exact h3 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact h4 r (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- The scan of the rows `r < 100`. This is the only fact that depends on the data. -/
theorem small_scan : ∀ r, r < 100 → rowB hasD r = true :=
  scan_of_blocks hasD (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem small_direct {r s t : ℕ} (hr0 : 0 < r) (hr : r < 100) (hrs : r ≤ s) (hst : s ≤ t)
    (hp1 : r % 2 = s % 2) (hp2 : s % 2 = t % 2) (h5 : 5 ∣ r * s + r * t + s * t)
    (hz : t * (r + s) ≤ 4 * r * s) (h3 : s ≠ 3 * r) (h2 : ¬(r = s ∧ t = 2 * r))
    (hc : ¬Cond5 r s t) : hasD r s t = true :=
  small_direct_of hasD small_scan hr0 hr hrs hst hp1 hp2 h5 hz h3 h2 hc

end TripartiteC5
