import conjectures.oberwolfach_3_4.Seeds0
import conjectures.oberwolfach_3_4.Seeds1
import conjectures.oberwolfach_3_4.Seeds2
import conjectures.oberwolfach_3_4.Seeds3
import conjectures.oberwolfach_3_4.Designs0
import conjectures.oberwolfach_3_4.Designs1

-- Written by lean_frames.py.
namespace Ober

theorem small_frames (n : ℕ) (hn : n < 97) (h : PlainTo n) (h' : MixedTo n) :
    (4 ≤ n → Plain n) ∧ (5 ≤ n → Mixed (n-1)) := by
  interval_cases n
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨fun _ => plain4,by omega⟩
  · exact ⟨fun _ => plain5,fun _ => mixed4⟩
  · exact ⟨fun _ => plain6,fun _ => mixed5⟩
  · exact ⟨fun _ => plain7,fun _ => mixed6⟩
  · exact ⟨fun _ => plain8,fun _ => mixed7⟩
  · exact ⟨fun _ => plain9,fun _ => mixed8⟩
  · exact ⟨fun _ => plain10,fun _ => mixed9⟩
  · exact ⟨fun _ => plain11,fun _ => mixed10⟩
  · exact ⟨fun _ => plain12,fun _ => mixed11⟩
  · exact ⟨fun _ => plain13,fun _ => mixed12⟩
  · exact ⟨fun _ => plain14,fun _ => mixed13⟩
  · exact ⟨fun _ => plain15,fun _ => mixed14⟩
  · exact ⟨fun _ => design16 h,fun _ => mixed15⟩
  · exact ⟨fun _ => (design17 h h').1,fun _ => (design17 h h').2⟩
  · exact ⟨fun _ => plain18,fun _ => mixed17⟩
  · exact ⟨fun _ => plain19,fun _ => mixed18⟩
  · exact ⟨fun _ => design20 h,fun _ => mixed19⟩
  · exact ⟨fun _ => (design21 h h').1,fun _ => (design21 h h').2⟩
  · exact ⟨fun _ => (design22 h h').1,fun _ => (design22 h h').2⟩
  · exact ⟨fun _ => plain23,fun _ => mixed22⟩
  · exact ⟨fun _ => design24 h,fun _ => mixed23⟩
  · have b := both_cuts (q:=5) (t:=5) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · exact ⟨fun _ => (design26 h h').1,fun _ => (design26 h h').2⟩
  · exact ⟨fun _ => (design27 h h').1,fun _ => (design27 h h').2⟩
  · exact ⟨fun _ => (design28 h h').1,fun _ => (design28 h h').2⟩
  · exact ⟨fun _ => (design29 h h').1,fun _ => (design29 h h').2⟩
  · exact ⟨fun _ => (design30 h h').1,fun _ => (design30 h h').2⟩
  · exact ⟨fun _ => (design31 h h').1,fun _ => (design31 h h').2⟩
  · exact ⟨fun _ => (design32 h h').1,fun _ => (design32 h h').2⟩
  · have b := both_cuts (q:=7) (t:=5) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=7) (t:=6) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=7) (t:=7) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · exact ⟨fun _ => (design36 h h').1,fun _ => (design36 h h').2⟩
  · exact ⟨fun _ => (design37 h h').1,fun _ => (design37 h h').2⟩
  · exact ⟨fun _ => (design38 h h').1,fun _ => (design38 h h').2⟩
  · exact ⟨fun _ => (design39 h h').1,fun _ => (design39 h h').2⟩
  · exact ⟨fun _ => (design40 h h').1,fun _ => (design40 h h').2⟩
  · exact ⟨fun _ => (design41 h h').1,fun _ => (design41 h h').2⟩
  · exact ⟨fun _ => (design42 h h').1,fun _ => (design42 h h').2⟩
  · exact ⟨fun _ => (design43 h h').1,fun _ => (design43 h h').2⟩
  · exact ⟨fun _ => (design44 h h').1,fun _ => (design44 h h').2⟩
  · exact ⟨fun _ => (design45 h h').1,fun _ => (design45 h h').2⟩
  · exact ⟨fun _ => (design46 h h').1,fun _ => (design46 h h').2⟩
  · exact ⟨fun _ => (design47 h h').1,fun _ => (design47 h h').2⟩
  · exact ⟨fun _ => (design48 h h').1,fun _ => (design48 h h').2⟩
  · have b := both_cuts (q:=11) (t:=5) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=6) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=7) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=8) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=9) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=10) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=11) (t:=11) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · exact ⟨fun _ => (design56 h h').1,fun _ => (design56 h h').2⟩
  · have b := both_cuts (q:=13) (t:=5) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=6) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=7) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=8) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=9) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=10) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=11) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=12) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=13) (t:=13) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · exact ⟨fun _ => (design66 h h').1,fun _ => (design66 h h').2⟩
  · exact ⟨fun _ => (design67 h h').1,fun _ => (design67 h h').2⟩
  · exact ⟨fun _ => (design68 h h').1,fun _ => (design68 h h').2⟩
  · exact ⟨fun _ => (design69 h h').1,fun _ => (design69 h h').2⟩
  · exact ⟨fun _ => (design70 h h').1,fun _ => (design70 h h').2⟩
  · exact ⟨fun _ => (design71 h h').1,fun _ => (design71 h h').2⟩
  · exact ⟨fun _ => (design72 h h').1,fun _ => (design72 h h').2⟩
  · have b := both_cuts (q:=17) (t:=5) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=6) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=7) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=8) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=9) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=10) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=11) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=12) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=13) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=14) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=15) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=16) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=17) (t:=17) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=10) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=11) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=12) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=13) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=14) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=15) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=16) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=17) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=18) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · have b := both_cuts (q:=19) (t:=19) (by decide) (by decide) (by decide) rfl h h'
    exact ⟨fun _ => b.1,fun _ => b.2⟩
  · exact ⟨fun _ => (design96 h h').1,fun _ => (design96 h h').2⟩

theorem all_frames (n : ℕ) : (4 ≤ n → Plain n) ∧ (5 ≤ n → Mixed (n-1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h : PlainTo n := fun k hk lt => (ih k lt).1 hk
    have h' : MixedTo n := fun k hk lt => (ih k lt).2 hk
    by_cases hn : n < 97
    · exact small_frames n hn h h'
    · obtain ⟨q,t,hq,h5,ht,e⟩ := exists_cut (Nat.le_of_not_lt hn)
      have b := both_cuts hq h5 ht e h h'
      exact ⟨fun _ => b.1,fun _ => b.2⟩

theorem plain_frame {u : ℕ} (h : 4 ≤ u) : Plain u := (all_frames u).1 h

theorem mixed_frame {u : ℕ} (h : 4 ≤ u) : Mixed u := (all_frames (u+1)).2 (by omega)

end Ober
