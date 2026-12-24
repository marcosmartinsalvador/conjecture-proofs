import Mathlib.Tactic

/-!
The checker for the case lists: the functions. They are run by Lean's kernel, so everything is a small definition with bare recursors on whole numbers;
values are passed on as terms that have not been computed yet, because the kernel remembers the value of a term.

A *type* is one number with six fields of 10 bits, one for each colour: bit `e` of the field `c` says that the colour `c` is on the end `e`; bit 9 is always set.
The colours come in the pairs 0,1 | 2,3 | 4,5. The table lists good types; a type is good if it extends to the patch (`exs`), or if for all possible
pairings of the ends some switch gives a type that is earlier in the table up to a permutation of the colours and a symmetry of the patch (`run`).
-/

namespace BFS

noncomputable section

/-- `f n`, with `n` computed first -/
def fr {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n
/-- `if b then x else y` -/
def br (b x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b
/-- `b && x` -/
def an (b x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false x b

/-- A table: blocks of 128 words of 60 bits; the block `h` is found by the binary digits of `h`, lowest first. -/
inductive Tr | lf (n : Nat) | nd (l r : Tr)
def Tr.get (t : Tr) : Nat → Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun n _ => n)
    (fun _ _ fl fr i => Bool.rec (motive := fun _ => Nat) (fl (Nat.div i 2)) (fr (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 1)) t
def tab (t : Tr) (j : Nat) : Nat := fr (Nat.div j 128) fun h => Nat.mod (Nat.shiftRight (t.get h) (Nat.mul 60 (Nat.mod j 128))) 0x1000000000000000

/-- What the checker needs to know about a patch: the table, the symmetries, the number of bits for a symmetry, the places of the switches, and
the list of the sets of edges that meet every vertex of the patch once. -/
structure Prm where
  t : Tr
  am : Nat → Nat → Nat
  wa : Nat
  dm : Nat
  pm : Nat
  tw : Nat

/-- bit 9 of each field -/
def mk6 : Nat := 0x802008020080200

/-- The 720 permutations; four bits for each colour `c`: its new place, plus 5, minus `c`. -/
def pws : Nat := 0x2468a11468a03368a21368a13268a22268a02558a11558a04358a31358a14258a32258a03548a21548a04448a31448a24248a33248a13538a22538a14438a32438a24338a33338a02477a11477a03377a21377a13277a22277a02657a11657a05357a41357a15257a42257a03647a21647a05447a41447a25247a43247a13637a22637a15437a42437a25337a43337a02576a11576a04376a31376a14276a32276a02666a11666a05366a41366a15266a42266a04646a31646a05546a41546a35246a44246a14636a32636a15536a42536a35336a44336a03575a21575a04475a31475a24275a33275a03665a21665a05465a41465a25265a43265a04655a31655a05555a41555a35255a44255a24635a33635a25535a43535a35435a44435a13574a22574a14474a32474a24374a33374a13664a22664a15464a42464a25364a43364a14654a32654a15554a42554a35354a44354a24644a33644a25544a43544a35444a44444a024699114699033699213699132699222699025599115599043599313599142599322599035499215499044499314499242499332499135399225399144399324399243399333399024879114879033879213879132879222879027579117579063579513579162579522579037479217479064479514479262479532479137379227379164379524379263379533379025869115869043869313869142869322869027669117669063669513669162669522669047469317469065469515469362469542469147369327369165369525369363369543369035859215859044859314859242859332859037659217659064659514659262659532659047559317559065559515559362559542559247359337359265359535359364359544359135849225849144849324849243849333849137649227649164649524649263649533649147549327549165549525549363549543549247449337449265449535449364449544449024798114798033798213798132798222798026598116598053598413598152598422598036498216498054498414498252498432498136398226398154398424398253398433398024888114888033888213888132888222888027588117588063588513588162588522588037488217488064488514488262488532488137388227388164388524388263388533388026868116868053868413868152868422868027768117768063768513768162768522768057468417468066468516468462468552468157368427368166368526368463368553368036858216858054858414858252858432858037758217758064758514758262758532758057558417558066558516558462558552558257358437358266358536358464358554358136848226848154848424848253848433848137748227748164748524748263748533748157548427548166548526548463548553548257448437448266448536448464448554448025797115797043797313797142797322797026697116697053697413697152697422697046497316497055497415497352497442497146397326397155397425397353397443397025887115887043887313887142887322887027687117687063687513687162687522687047487317487065487515487362487542487147387327387165387525387363387543387026877116877053877413877152877422877027777117777063777513777162777522777057477417477066477516477462477552477157377427377166377526377463377553377046857316857055857415857352857442857047757317757065757515757362757542757057657417657066657516657462657552657357357447357366357546357465357555357146847326847155847425847353847443847147747327747165747525747363747543747157647427647166647526647463647553647357447447447366447546447465447555447035796215796044796314796242796332796036696216696054696414696252696432696046596316596055596415596352596442596246396336396255396435396354396444396035886215886044886314886242886332886037686217686064686514686262686532686047586317586065586515586362586542586247386337386265386535386364386544386036876216876054876414876252876432876037776217776064776514776262776532776057576417576066576516576462576552576257376437376266376536376464376554376046866316866055866415866352866442866047766317766065766515766362766542766057666417666066666516666462666552666357366447366366366546366465366555366246846336846255846435846354846444846247746337746265746535746364746544746257646437646266646536646464646554646357546447546366546546546465546555546135795225795144795324795243795333795136695226695154695424695253695433695146595326595155595425595353595443595246495336495255495435495354495444495135885225885144885324885243885333885137685227685164685524685263685533685147585327585165585525585363585543585247485337485265485535485364485544485136875226875154875424875253875433875137775227775164775524775263775533775157575427575166575526575463575553575257475437475266475536475464475554475146865326865155865425865353865443865147765327765165765525765363765543765157665427665166665526665463665553665357465447465366465546465465465555465246855336855255855435855354855444855247755337755265755535755364755544755257655437655266655536655464655554655357555447555366555546555465555555555
def pw (k : Nat) : Nat := Nat.mod (Nat.shiftRight pws (Nat.mul 24 k)) 0x1000000
def sh (c k : Nat) : Nat := Nat.mul 10 (Nat.mod (Nat.shiftRight (pw k) (Nat.mul 4 c)) 16)
/-- The fields of `x` in a new order, 50 bits further up. -/
def perm (x k : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff) (sh 0 k)) (Nat.lor (Nat.shiftLeft (Nat.land x 0xffc00) (sh 1 k))
    (Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff00000) (sh 2 k)) (Nat.lor (Nat.shiftLeft (Nat.land x 0xffc0000000) (sh 3 k))
      (Nat.lor (Nat.shiftLeft (Nat.land x 0x3ff0000000000) (sh 4 k)) (Nat.shiftLeft (Nat.land x 0xffc000000000000) (sh 5 k))))))

/-- `x` is a type in the table before the place `B`. The record `r`: 18 bits for the place, 10 for the permutation, then the symmetry. -/
def hit (C : Prm) (B x r : Nat) : Bool :=
  an (Nat.ble (Nat.succ (Nat.mod r 0x40000)) B)
    (fr (Nat.mod (Nat.shiftRight r 18) 1024) fun k =>
      Nat.beq (perm (C.am (Nat.mod (Nat.shiftRight r 28) (Nat.pow 2 C.wa)) x) k) (Nat.shiftLeft (tab C.t (Nat.mod r 0x40000)) 50))

/-- `x` after the switch `m` -/
def sw (x m : Nat) : Nat := Nat.xor (Nat.xor x m) (Nat.shiftLeft m 10)

/-- The sum (without carries) of some of the masks -/
def sel (K : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun m _ ih r => Nat.xor (Nat.mul m (Nat.mod r 2)) (ih (Nat.div r 2))) K

/-- the lowest bit removed, and the lowest bit -/
def cl (C : Nat) : Nat := Nat.land C (Nat.sub C 1)
def lo (C : Nat) : Nat := Nat.xor C (cl C)

/-- All partners in `Q` of the end `b`. -/
def kids (T : Nat → Nat → List Nat → (Nat → Bool) → Bool) (b D : Nat) (K : List Nat) (n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false)
    (fun _ ih Q s c => br (Nat.beq Q 0) (c s) (T (Nat.xor D (lo Q)) s (List.cons (Nat.xor b (lo Q)) K) fun s' => ih (cl Q) s' c)) n

/-- Read a tree from the tape `s`: a leaf (1, then `ws` bits that choose known pairs, then a record of `w` bits), or a question "which end is the partner of `p`?"
(0, then 6 bits for `p`, then the trees for all possible answers). `D`: the ends whose partner is not known yet, `K`: the known pairs. -/
def tree (lf : Nat → Nat → Bool) (w ws : Nat) (n : Nat) : Nat → Nat → List Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → (Nat → Bool) → Bool) (fun _ _ _ _ => false)
    (fun _ ih D s K c => br (Nat.beq (Nat.mod s 2) 1)
      (an (lf (sel K (Nat.mod (Nat.div s 2) (Nat.pow 2 ws))) (Nat.shiftRight s (Nat.succ ws))) (c (Nat.shiftRight s (Nat.add (Nat.succ ws) w))))
      (fr (Nat.mod (Nat.div s 2) 64) fun p =>
        an (Nat.beq (Nat.land D (Nat.shiftLeft 1 p)) (Nat.shiftLeft 1 p))
          (kids ih (Nat.shiftLeft 1 p) (Nat.xor D (Nat.shiftLeft 1 p)) K 11
            (Nat.land (Nat.xor D (Nat.shiftLeft 1 p)) (Nat.shiftLeft 0x3ff (Nat.mul 20 (Nat.div p 20)))) (Nat.shiftRight s 7) c))) n

/-- The type at the place `i`; its tree uses only places before `B`. -/
def ty (C : Prm) (B ws i s : Nat) (c : Nat → Bool) : Bool :=
  fr (tab C.t i) fun x => an (Nat.beq (Nat.land x mk6) mk6)
    (tree (fun m r => hit C B (sw x m) r) (Nat.add 28 C.wa) ws 12 (Nat.land (Nat.xor x (Nat.shiftRight x 10)) C.dm) s List.nil c)

/-- `n` types, from the place `i` -/
def tys (C : Prm) (B ws n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ s c => c s) (fun _ ih i s c => ty C B ws i s fun s' => ih (Nat.succ i) s' c) n

/-- Blocks of types from the place `i` to the place `hi`. A block: 5 bits for the number of types, 3 for `ws`, then the trees. -/
def run (C : Prm) (hi : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.beq i hi)
    (fun s _ ih i => tys C i (Nat.mod (Nat.div s 32) 8) (Nat.mod s 32) i (Nat.shiftRight s 8) fun _ => fr (Nat.add i (Nat.mod s 32)) ih) l

/-! ### Types that extend to the patch -/

/-- An entry of the list of sets of edges: bits 0 to 8 for the ends, bit 9 set, then three bits for each inner edge. -/
def pmw (C : Prm) (j : Nat) : Nat := Nat.mod (Nat.shiftRight C.pm (Nat.mul 60 j)) 0x1000000000000000
def pmc (C : Prm) (j : Nat) : Nat := Nat.mod (pmw C j) 0x400
def pmx (C : Prm) (j : Nat) : Nat := Nat.shiftRight (pmw C j) 10
/-- `x` is made of the ends of the six sets whose numbers are on the tape, and these use every inner edge twice. -/
def exw (C : Prm) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool) (fun x _ a _ => an (Nat.beq x 0) (Nat.beq a C.tw))
    (fun _ ih x s a _ => fr (Nat.mod s 256) fun j => an (Nat.beq (Nat.mod x 0x400) (pmc C j)) (ih (Nat.div x 0x400) (Nat.div s 256) (Nat.add a (pmx C j)) 0)) n
def exs (C : Prm) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih i s => fr (tab C.t i) fun x => an (Nat.beq (Nat.land x mk6) mk6) (an (exw C 6 x (Nat.mod s 0x1000000000000) 0 0) (ih (Nat.succ i) (Nat.shiftRight s 48)))) n
/-- Blocks of 16 types that extend to the patch, from the place `i` to the place `hi` -/
def exr (C : Prm) (hi : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun i => Nat.ble hi i) (fun s _ ih i => an (exs C 16 i s) (fr (Nat.add i 16) ih)) l

/-! ### The labellings of the patch without the deleted edges

The 15 pairs of colours have numbers 0, ..., 14 for 01, 02, 03, 04, 05, 12, ..., 45. -/

/-- The pair `q` as a number: bit `10 c` is set if the colour `c` is in it. -/
def sprs : Nat := 0x4010000000000004000040000000000010040000000004000000100000000010000100000000000040100000004000000000400000010000000400000000040000400000000000100400004000000000001000010000000001000000040000001000000000100001000000000000401
def spr (q : Nat) : Nat := Nat.mod (Nat.shiftRight sprs (Nat.mul 60 q)) 0x1000000000000000
/-- For each pair the six ways to split the other four colours. -/
def spls : Nat := 0x916255261900a17355371a00b18455481b00c27366372c00d28466482d00e38477483e01c2a3993a2c11d2b4994b2d11e3b4aa4b3e12e3d4cc4d3e25c6a7997a6c55d6b8998b6d55e7b8aa8b7e56e7d8cc8d7e69eadbccbdae9
def spl (a j : Nat) : Nat := Nat.shiftRight spls (Nat.mul 8 (Nat.add (Nat.mul 6 a) j))
def sb (a j : Nat) : Nat := Nat.mod (spl a j) 16
def sc (a j : Nat) : Nat := Nat.mod (Nat.shiftRight (spl a j) 4) 16
/-- For two disjoint pairs the third one, 15 if they are not disjoint. -/
def thds : Nat := 0xfffff0ff12ff569ffff0ff1f3f5f7afff0ff1ff45ff8bff0ffff23ff67fcf0ffff2f4f6f8fd0fffff34ff78ffeff1f23fffff9acff1f2f4ffff9fbdf1ff34fffffabfef234fffffffcdeffff5f67f9acffffff5f6f89fbdfffff5ff78fabfefffff678fffcdeffffff9abcdefffffffff
def thd (a b : Nat) : Nat := Nat.mod (Nat.shiftRight thds (Nat.mul 4 (Nat.add (Nat.mul 15 a) b))) 16

/-- The type with the pairs `l` on the ends -/
def hor (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun q _ ih => Nat.lor (spr q) (Nat.shiftLeft ih 1)) l

abbrev St := List Nat → (List Nat → Bool) → Bool
/-- the next number of the tape -/
def nx (f : St) : St := fun s c => List.rec (motive := fun _ => Bool) false (fun _ s' _ => f s' c) s
/-- A vertex with the pair `a` on one edge: all pairs on the two others -/
def sp (a : Nat) (f : Nat → Nat → St) : St := fun s c => fr a fun a =>
  f (sb a 0) (sc a 0) s fun s => f (sb a 1) (sc a 1) s fun s => f (sb a 2) (sc a 2) s fun s =>
  f (sb a 3) (sc a 3) s fun s => f (sb a 4) (sc a 4) s fun s => f (sb a 5) (sc a 5) s c
/-- A vertex with the pairs `a`, `b` on two edges -/
def la (a b : Nat) (f : Nat → St) : St := fun s c => fr a fun a => fr b fun b => fr (thd a b) fun d => br (Nat.beq d 15) (c s) (f d s c)
/-- All 15 pairs -/
def al (f : Nat → St) : St := fun s c =>
  Nat.rec (motive := fun _ => Nat → List Nat → Bool) (fun _ s => c s) (fun _ ih q s => f q s (ih (Nat.succ q))) 15 0 s
/-- The ends have the pairs `l`: the type is in the table. -/
def lf (C : Prm) (N : Nat) (l : List Nat) : St := fun s c =>
  List.rec (motive := fun _ => Bool) false (fun r s' _ => an (hit C N (Nat.lor mk6 (hor l)) r) (c (List.cons (Nat.shiftRight r (Nat.add 28 C.wa)) s'))) s

end

end BFS
