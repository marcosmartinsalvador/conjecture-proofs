import conjectures.oberwolfach_three.Strip

namespace Ober

def present (p : Duo) (z : ℕ) := p.arcs.any (fun e => e.1 == z)

def record (p : Duo) (i r s d : ℕ) :=
  (List.range (2*i+4)).any fun u =>
    let v := 4*i+d-u
    decide (v < 2*i+4) && (u+v == 4*i+d) && p.arcs.contains (4*u+r,4*v+2+s)

theorem present_iff (p : Duo) (z : ℕ) : present p z = true ↔ Incident p z := by
  simp only [present,List.any_eq_true,beq_iff_eq,Incident]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨y,h⟩
  · rintro ⟨y,h⟩; exact ⟨(z,y),h,rfl⟩

theorem record_iff (p : Duo) (i r s d : ℕ) :
    record p i r s d = true ↔ Stamp p i r s d := by
  simp only [record,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨u,hu,⟨hv,he⟩,h⟩
    exact ⟨u,_,hu,hv,he,h⟩
  · rintro ⟨u,v,hu,hv,he,h⟩
    exact ⟨u,hu,by rw [show 4*i+d-u = v by omega]; tauto⟩

def every (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range 2).all fun r => (List.range 2).all fun s => (List.range 4).all fun d => f r s d

theorem every_spec {f : ℕ → ℕ → ℕ → Bool} (h : every f = true)
    (r s d : ℕ) (hr : r < 2) (hs : s < 2) (hd : d < 4) : f r s d = true := by
  simp only [every,List.all_eq_true,List.mem_range] at h
  exact h r hr s hs d hd

def checkTile (t : Tile) :=
  decide (t.x < 4 ∧ 4 ≤ t.y ∧ t.y < 8) &&
  (t.run.a.src == t.x && t.run.a.dst == t.y+8 &&
   t.run.b.src == t.y && t.run.b.dst == t.x+8) &&
  (t.bend.a.src == t.x && t.bend.a.dst == t.y &&
   t.bend.b.src == t.x+16 && t.bend.b.dst == t.y+16) &&
  (t.run.a.len + t.run.b.len == 8) && (t.bend.a.len + t.bend.b.len == 16) &&
  ((List.range 8).all fun z => present t.run z &&
    present t.bend z && present t.bend (z+8)) &&
  every fun r s d => !record t.run 0 r s d ||
    (record t.bend 0 r s d && record t.bend 1 r s d)

theorem tile_sound {t : Tile} (h : checkTile t = true) : t.Valid := by
  simp only [checkTile,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨x,y⟩,hc⟩,hb⟩,l⟩,m⟩,v⟩,e⟩ := h
  have keep (r s d : ℕ) (hr : r < 2) (hs : s < 2) (hd : d < 4)
      (st : Stamp t.run 0 r s d) : Stamp t.bend 0 r s d ∧ Stamp t.bend 1 r s d := by
    have := every_spec e r s d hr hs hd
    simpa [Bool.or_eq_true,(record_iff _ _ _ _ _).mpr st,record_iff] using this
  refine ⟨x,y,?_,?_,l,m,?_,⟨?_,fun r s d hr hs hd st => (keep r s d hr hs hd st).1⟩,
    ⟨?_,fun r s d hr hs hd st => (keep r s d hr hs hd st).2⟩⟩
  · unfold Duo.Cross; omega
  · unfold Duo.Turns; omega
  · exact fun z hz => (present_iff _ _).mp (v z hz).1.1
  · exact fun z hz => (present_iff _ _).mp (v z hz).1.2
  · exact fun z hz => (present_iff _ _).mp (v z hz).2

def checkPair (t w : Tile) := checkTile t && checkTile w &&
  every fun r s d => record t.run 0 r s d || record w.run 0 r s d

theorem pair_sound {t w : Tile} (h : checkPair t w = true) : Complement t w := by
  simp only [checkPair,Bool.and_eq_true] at h
  refine ⟨tile_sound h.1.1,tile_sound h.1.2,?_⟩
  intro r s d hr hs hd
  simpa only [Bool.or_eq_true,record_iff] using every_spec h.2 r s d hr hs hd

end Ober
