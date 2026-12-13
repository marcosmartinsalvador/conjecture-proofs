import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base105_3 : Row 105 3 3 := by
  refine rowCons (realize seed669 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed670 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed671 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed672 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed673 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed674 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed675 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed676 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed677 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed678 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed679 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed680 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed686 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed687 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed688 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed686 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed687 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed688 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed686 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed687 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed688 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed686 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed687 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed688 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed689 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_4 : Row 105 4 4 := by
  refine rowCons (realize seed690 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed691 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed692 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed693 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed694 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed695 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed696 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed697 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed698 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed699 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed700 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed702 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed704 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed705 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed706 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed707 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed708 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed709 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed710 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed705 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed706 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed707 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed708 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed709 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed710 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed705 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed706 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed707 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed708 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed709 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed710 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed705 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed706 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed707 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed708 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed709 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed710 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_5 : Row 105 5 5 := by
  refine rowCons (realize seed711 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed712 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed713 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed714 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed715 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed716 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed717 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed718 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed719 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed723 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed726 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed728 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed726 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed728 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed726 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed728 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed726 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed729 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed730 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed728 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_6 : Row 105 6 6 := by
  refine rowCons (realize seed731 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed732 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed733 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed734 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed735 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed736 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed737 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed739 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed741 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed744 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed745 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed746 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed747 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed744 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed745 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed746 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed747 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed744 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed745 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed746 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed747 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed744 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed745 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed748 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed746 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed747 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_7 : Row 105 7 7 := by
  refine rowCons (realize seed749 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed750 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed751 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed752 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed753 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed754 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed755 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed762 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed763 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed762 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed763 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed762 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed763 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed762 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed763 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed764 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_8 : Row 105 8 8 := by
  refine rowCons (realize seed765 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed766 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed767 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed768 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed769 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed771 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed776 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed777 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed778 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed776 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed777 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed778 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed776 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed777 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed778 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed779 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed776 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed777 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed780 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed778 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed781 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed782 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_9 : Row 105 9 9 := by
  refine rowCons (realize seed783 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed784 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed785 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed786 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed791 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed792 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed793 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed794 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed791 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed792 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed793 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed794 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed791 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed792 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed793 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed794 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed791 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed792 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed793 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed794 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed795 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed796 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed797 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed798 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_10 : Row 105 10 10 := by
  refine rowCons (realize seed799 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed800 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed801 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed806 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed809 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed806 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed809 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed806 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed809 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed806 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed810 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed811 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed809 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed812 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed813 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed814 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_11 : Row 105 11 11 := by
  refine rowCons (realize seed815 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed816 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed820 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed821 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed822 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed820 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed821 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed822 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed820 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed821 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed822 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed820 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed821 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed822 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed824 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed825 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed826 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_12 : Row 105 12 12 := by
  refine rowCons (realize seed827 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed831 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed833 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed831 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed833 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed831 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed833 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed831 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed836 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed833 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed837 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed838 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_13 : Row 105 13 13 := by
  refine rowCons (realize seed839 0 ⟨0,0,0,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed844 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed845 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed846 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_14 : Row 105 14 14 := by
  refine rowCons (realize seed847 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed850 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed847 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed854 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed854 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed855 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed856 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed857 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed858 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_15 : Row 105 15 15 := by
  refine rowCons (realize seed859 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed861 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed863 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed859 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed859 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed866 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_16 : Row 105 16 16 := by
  refine rowCons (realize seed773 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed867 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed868 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed869 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed872 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed872 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed779 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_17 : Row 105 17 17 := by
  refine rowCons (realize seed873 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed874 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed875 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed876 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed877 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed877 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed877 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_18 : Row 105 18 18 := by
  refine rowCons (realize seed807 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed881 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed882 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed881 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed882 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed881 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed882 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed810 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed811 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_19 : Row 105 19 19 := by
  refine rowCons (realize seed883 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed884 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed885 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed886 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed884 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed885 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed886 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed884 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed885 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed886 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_20 : Row 105 20 20 := by
  refine rowCons (realize seed835 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed887 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed888 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed887 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed888 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed887 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed836 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed888 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_21 : Row 105 21 21 := by
  refine rowCons (realize seed727 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed844 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed845 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_22 : Row 105 22 22 := by
  refine rowCons (realize seed847 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed854 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed854 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed855 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed856 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_23 : Row 105 23 23 := by
  refine rowCons (realize seed859 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed859 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed866 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_24 : Row 105 24 24 := by
  refine rowCons (realize seed773 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed872 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed872 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_25 : Row 105 25 25 := by
  refine rowCons (realize seed877 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed877 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_26 : Row 105 26 26 := by
  refine rowCons (realize seed807 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed881 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed882 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed881 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_27 : Row 105 27 27 := by
  refine rowCons (realize seed886 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed884 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed885 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed886 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed823 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_28 : Row 105 28 28 := by
  refine rowCons (realize seed835 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed887 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed888 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed835 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_29 : Row 105 29 29 := by
  refine rowCons (realize seed727 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed843 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed727 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_30 : Row 105 30 30 := by
  refine rowCons (realize seed854 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed853 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed852 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_31 : Row 105 31 31 := by
  refine rowCons (realize seed859 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed864 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed862 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed865 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_32 : Row 105 32 32 := by
  refine rowCons (realize seed773 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed779 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed870 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed871 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_33 : Row 105 33 33 := by
  refine rowCons (realize seed877 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed878 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed879 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed880 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_34 : Row 105 34 34 := by
  refine rowCons (realize seed810 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed811 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base105_35 : Row 105 35 35 := by
  refine rowCons (realize seed886 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri105 : Tri 105 3 := by
  refine triCons base105_3 ?_
  refine triCons base105_4 ?_
  refine triCons base105_5 ?_
  refine triCons base105_6 ?_
  refine triCons base105_7 ?_
  refine triCons base105_8 ?_
  refine triCons base105_9 ?_
  refine triCons base105_10 ?_
  refine triCons base105_11 ?_
  refine triCons base105_12 ?_
  refine triCons base105_13 ?_
  refine triCons base105_14 ?_
  refine triCons base105_15 ?_
  refine triCons base105_16 ?_
  refine triCons base105_17 ?_
  refine triCons base105_18 ?_
  refine triCons base105_19 ?_
  refine triCons base105_20 ?_
  refine triCons base105_21 ?_
  refine triCons base105_22 ?_
  refine triCons base105_23 ?_
  refine triCons base105_24 ?_
  refine triCons base105_25 ?_
  refine triCons base105_26 ?_
  refine triCons base105_27 ?_
  refine triCons base105_28 ?_
  refine triCons base105_29 ?_
  refine triCons base105_30 ?_
  refine triCons base105_31 ?_
  refine triCons base105_32 ?_
  refine triCons base105_33 ?_
  refine triCons base105_34 ?_
  refine triCons base105_35 ?_
  exact endTri (by decide)

theorem base106_3 : Row 106 3 3 := by
  refine rowCons (realize seed889 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed897 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed898 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed900 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed901 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed902 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed897 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed898 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed903 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed900 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed901 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed904 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed897 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_4 : Row 106 4 4 := by
  refine rowCons (realize seed905 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed913 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed914 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed915 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed916 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed917 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed918 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed913 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed919 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed915 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed916 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed917 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed918 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed913 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_5 : Row 106 5 5 := by
  refine rowCons (realize seed920 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed928 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed929 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed930 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed931 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed932 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed933 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed929 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed930 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed931 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_6 : Row 106 6 6 := by
  refine rowCons (realize seed934 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed943 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed944 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed945 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed946 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed947 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed948 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed943 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed944 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed949 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed946 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_7 : Row 106 7 7 := by
  refine rowCons (realize seed950 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed959 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed960 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed961 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed962 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed963 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed959 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed964 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed961 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_8 : Row 106 8 8 := by
  refine rowCons (realize seed965 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed973 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed974 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed975 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed976 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed977 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed973 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed978 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed974 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed975 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed976 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_9 : Row 106 9 9 := by
  refine rowCons (realize seed979 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed989 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed990 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed991 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed992 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed989 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_10 : Row 106 10 10 := by
  refine rowCons (realize seed993 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1001 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1002 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1003 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1001 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1004 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_11 : Row 106 11 11 := by
  refine rowCons (realize seed889 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1005 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1010 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1011 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed902 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1010 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1011 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1012 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_12 : Row 106 12 12 := by
  refine rowCons (realize seed905 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1016 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed914 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1017 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1018 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1019 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1020 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1016 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1021 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1022 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1018 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1019 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_13 : Row 106 13 13 := by
  refine rowCons (realize seed920 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed928 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1026 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1027 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1028 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1029 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1030 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1031 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1032 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1026 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_14 : Row 106 14 14 := by
  refine rowCons (realize seed1033 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1036 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1037 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed945 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1038 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed947 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1039 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_15 : Row 106 15 15 := by
  refine rowCons (realize seed950 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1040 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1041 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1040 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1041 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1042 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1041 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1043 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed960 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1044 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1045 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1046 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1042 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_16 : Row 106 16 16 := by
  refine rowCons (realize seed965 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1048 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1048 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1049 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1048 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed974 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1050 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed976 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed977 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1051 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1049 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed978 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_17 : Row 106 17 17 := by
  refine rowCons (realize seed987 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1052 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1053 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1053 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed989 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1053 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed990 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_18 : Row 106 18 18 := by
  refine rowCons (realize seed993 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1056 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1057 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1056 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1057 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1058 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1001 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1057 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1002 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1058 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_19 : Row 106 19 19 := by
  refine rowCons (realize seed889 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1059 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1059 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1010 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1011 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1059 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed902 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1010 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_20 : Row 106 20 20 := by
  refine rowCons (realize seed905 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1060 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed914 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1017 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1018 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1061 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1062 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1063 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_21 : Row 106 21 21 := by
  refine rowCons (realize seed920 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed928 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1026 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1027 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1028 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1029 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_22 : Row 106 22 22 := by
  refine rowCons (realize seed1035 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1036 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1037 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed945 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1038 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_23 : Row 106 23 23 := by
  refine rowCons (realize seed950 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1040 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1041 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1042 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1041 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1043 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed960 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1044 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_24 : Row 106 24 24 := by
  refine rowCons (realize seed965 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1048 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1049 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1048 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed974 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1050 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed976 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_25 : Row 106 25 25 := by
  refine rowCons (realize seed987 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1053 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed989 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1053 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_26 : Row 106 26 26 := by
  refine rowCons (realize seed993 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1056 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1057 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1058 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1001 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1057 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_27 : Row 106 27 27 := by
  refine rowCons (realize seed889 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1059 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1010 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1011 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1009 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1059 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_28 : Row 106 28 28 := by
  refine rowCons (realize seed905 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1060 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed914 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1017 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1018 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1061 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_29 : Row 106 29 29 := by
  refine rowCons (realize seed920 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1025 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed928 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1026 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_30 : Row 106 30 30 := by
  refine rowCons (realize seed1035 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1034 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1035 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_31 : Row 106 31 31 := by
  refine rowCons (realize seed950 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed958 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1042 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_32 : Row 106 32 32 := by
  refine rowCons (realize seed965 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1049 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_33 : Row 106 33 33 := by
  refine rowCons (realize seed987 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1054 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed988 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_34 : Row 106 34 34 := by
  refine rowCons (realize seed993 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1058 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base106_35 : Row 106 35 35 := by
  refine rowCons (realize seed1010 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri106 : Tri 106 3 := by
  refine triCons base106_3 ?_
  refine triCons base106_4 ?_
  refine triCons base106_5 ?_
  refine triCons base106_6 ?_
  refine triCons base106_7 ?_
  refine triCons base106_8 ?_
  refine triCons base106_9 ?_
  refine triCons base106_10 ?_
  refine triCons base106_11 ?_
  refine triCons base106_12 ?_
  refine triCons base106_13 ?_
  refine triCons base106_14 ?_
  refine triCons base106_15 ?_
  refine triCons base106_16 ?_
  refine triCons base106_17 ?_
  refine triCons base106_18 ?_
  refine triCons base106_19 ?_
  refine triCons base106_20 ?_
  refine triCons base106_21 ?_
  refine triCons base106_22 ?_
  refine triCons base106_23 ?_
  refine triCons base106_24 ?_
  refine triCons base106_25 ?_
  refine triCons base106_26 ?_
  refine triCons base106_27 ?_
  refine triCons base106_28 ?_
  refine triCons base106_29 ?_
  refine triCons base106_30 ?_
  refine triCons base106_31 ?_
  refine triCons base106_32 ?_
  refine triCons base106_33 ?_
  refine triCons base106_34 ?_
  refine triCons base106_35 ?_
  exact endTri (by decide)

theorem base107_3 : Row 107 3 3 := by
  refine rowCons (realize seed1064 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1065 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1068 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1075 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1075 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1076 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_4 : Row 107 4 4 := by
  refine rowCons (realize seed1077 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1079 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1080 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1088 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1088 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1089 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_5 : Row 107 5 5 := by
  refine rowCons (realize seed1090 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1091 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1100 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1101 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1102 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1103 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1100 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1101 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1104 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1105 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1102 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1103 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1100 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_6 : Row 107 6 6 := by
  refine rowCons (realize seed1106 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1114 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1115 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1116 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1114 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1117 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1115 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1116 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_7 : Row 107 7 7 := by
  refine rowCons (realize seed1118 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1126 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1127 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1128 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1129 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1130 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1126 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1127 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1128 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1129 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_8 : Row 107 8 8 := by
  refine rowCons (realize seed1131 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1140 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1141 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1142 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1140 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1141 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1142 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_9 : Row 107 9 9 := by
  refine rowCons (realize seed1143 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1144 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1151 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1151 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1152 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1151 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1152 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1154 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1155 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1151 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1152 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1154 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1156 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1157 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_10 : Row 107 10 10 := by
  refine rowCons (realize seed1158 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1166 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1166 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1166 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1168 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1169 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1166 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1170 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1168 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1171 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1169 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_11 : Row 107 11 11 := by
  refine rowCons (realize seed1172 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1178 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1179 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1180 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1181 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1179 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1182 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1183 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_12 : Row 107 12 12 := by
  refine rowCons (realize seed1184 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1184 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1184 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1190 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1191 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1192 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1193 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1194 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1190 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1191 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1195 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1196 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_13 : Row 107 13 13 := by
  refine rowCons (realize seed1098 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1199 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1200 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1201 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1202 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1199 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1203 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1204 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1205 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1206 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_14 : Row 107 14 14 := by
  refine rowCons (realize seed1106 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1211 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1212 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1213 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1211 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1214 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1212 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_15 : Row 107 15 15 := by
  refine rowCons (realize seed1118 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1218 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1219 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1220 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1221 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1130 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1222 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_16 : Row 107 16 16 := by
  refine rowCons (realize seed1223 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1226 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1227 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1226 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1227 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1228 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1229 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1230 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1227 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1142 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1228 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_17 : Row 107 17 17 := by
  refine rowCons (realize seed1143 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1231 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1233 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1233 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1154 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1236 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1155 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1237 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_18 : Row 107 18 18 := by
  refine rowCons (realize seed1238 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1239 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1238 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1239 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1238 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1240 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1169 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1239 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1238 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1170 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_19 : Row 107 19 19 := by
  refine rowCons (realize seed1172 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1178 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1179 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1242 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1243 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_20 : Row 107 20 20 := by
  refine rowCons (realize seed1184 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1184 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1190 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1191 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1192 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1193 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1194 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_21 : Row 107 21 21 := by
  refine rowCons (realize seed1098 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1199 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1200 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1201 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1202 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1199 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_22 : Row 107 22 22 := by
  refine rowCons (realize seed1106 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1211 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1212 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1213 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_23 : Row 107 23 23 := by
  refine rowCons (realize seed1118 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1218 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1219 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1220 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1221 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_24 : Row 107 24 24 := by
  refine rowCons (realize seed1227 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1226 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1227 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1228 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1229 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1230 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1227 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1142 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_25 : Row 107 25 25 := by
  refine rowCons (realize seed1143 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1233 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1154 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1236 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1155 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_26 : Row 107 26 26 := by
  refine rowCons (realize seed1238 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1239 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1238 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1240 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1169 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1239 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_27 : Row 107 27 27 := by
  refine rowCons (realize seed1172 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1178 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1179 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_28 : Row 107 28 28 := by
  refine rowCons (realize seed1184 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1190 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1191 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_29 : Row 107 29 29 := by
  refine rowCons (realize seed1098 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1199 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1200 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_30 : Row 107 30 30 := by
  refine rowCons (realize seed1106 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1211 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1210 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1212 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_31 : Row 107 31 31 := by
  refine rowCons (realize seed1118 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1217 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1218 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_32 : Row 107 32 32 := by
  refine rowCons (realize seed1227 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1139 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1228 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_33 : Row 107 33 33 := by
  refine rowCons (realize seed1143 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1234 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1235 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1153 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1232 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_34 : Row 107 34 34 := by
  refine rowCons (realize seed1238 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1167 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base107_35 : Row 107 35 35 := by
  refine rowCons (realize seed1172 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1241 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri107 : Tri 107 3 := by
  refine triCons base107_3 ?_
  refine triCons base107_4 ?_
  refine triCons base107_5 ?_
  refine triCons base107_6 ?_
  refine triCons base107_7 ?_
  refine triCons base107_8 ?_
  refine triCons base107_9 ?_
  refine triCons base107_10 ?_
  refine triCons base107_11 ?_
  refine triCons base107_12 ?_
  refine triCons base107_13 ?_
  refine triCons base107_14 ?_
  refine triCons base107_15 ?_
  refine triCons base107_16 ?_
  refine triCons base107_17 ?_
  refine triCons base107_18 ?_
  refine triCons base107_19 ?_
  refine triCons base107_20 ?_
  refine triCons base107_21 ?_
  refine triCons base107_22 ?_
  refine triCons base107_23 ?_
  refine triCons base107_24 ?_
  refine triCons base107_25 ?_
  refine triCons base107_26 ?_
  refine triCons base107_27 ?_
  refine triCons base107_28 ?_
  refine triCons base107_29 ?_
  refine triCons base107_30 ?_
  refine triCons base107_31 ?_
  refine triCons base107_32 ?_
  refine triCons base107_33 ?_
  refine triCons base107_34 ?_
  refine triCons base107_35 ?_
  exact endTri (by decide)

theorem base108_3 : Row 108 3 3 := by
  refine rowCons (realize seed1244 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1253 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1255 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1256 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1258 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1253 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1259 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1255 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1260 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1261 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1258 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1253 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_4 : Row 108 4 4 := by
  refine rowCons (realize seed1262 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1270 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1271 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1272 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1273 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1275 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1276 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1270 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1271 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1277 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1273 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1278 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1276 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1270 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_5 : Row 108 5 5 := by
  refine rowCons (realize seed1279 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1279 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1279 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1279 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1287 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1288 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1289 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1290 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1287 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1288 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1289 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_6 : Row 108 6 6 := by
  refine rowCons (realize seed1291 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1299 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1300 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1302 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1303 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1299 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1304 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1305 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1300 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1306 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1303 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1299 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_7 : Row 108 7 7 := by
  refine rowCons (realize seed1307 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1315 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1316 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1317 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1318 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1315 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1316 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1317 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1318 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_8 : Row 108 8 8 := by
  refine rowCons (realize seed1319 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1328 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1329 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1330 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1331 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1332 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1333 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1328 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1329 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1330 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_9 : Row 108 9 9 := by
  refine rowCons (realize seed1334 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1342 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1343 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1344 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1345 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1346 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1347 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1348 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1349 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_10 : Row 108 10 10 := by
  refine rowCons (realize seed1350 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1358 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1361 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1362 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1363 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1364 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1358 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1361 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1365 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1362 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1366 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_11 : Row 108 11 11 := by
  refine rowCons (realize seed1367 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1368 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1368 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1368 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1370 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1256 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1368 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1371 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1372 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1373 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1374 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1375 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1376 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_12 : Row 108 12 12 := by
  refine rowCons (realize seed1262 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1378 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1379 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1272 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1380 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1381 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1275 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1382 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1378 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1383 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1384 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1380 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_13 : Row 108 13 13 := by
  refine rowCons (realize seed1385 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1389 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1389 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1391 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1392 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1393 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1391 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1290 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1394 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1395 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_14 : Row 108 14 14 := by
  refine rowCons (realize seed1291 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1397 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1398 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1302 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1399 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1397 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1400 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1305 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1398 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_15 : Row 108 15 15 := by
  refine rowCons (realize seed1307 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1401 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1406 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1407 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1408 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1409 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1406 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1407 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_16 : Row 108 16 16 := by
  refine rowCons (realize seed1319 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1410 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1328 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1329 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1330 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1331 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1332 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_17 : Row 108 17 17 := by
  refine rowCons (realize seed1334 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1413 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1413 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1342 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1413 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1343 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1344 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1414 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1345 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1415 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_18 : Row 108 18 18 := by
  refine rowCons (realize seed1350 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1416 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1417 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1362 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1363 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1364 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1416 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_19 : Row 108 19 19 := by
  refine rowCons (realize seed1367 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1418 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1418 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1370 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1256 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1419 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1371 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1420 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_20 : Row 108 20 20 := by
  refine rowCons (realize seed1262 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1378 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1379 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1272 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1380 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1381 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1275 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1421 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1378 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_21 : Row 108 21 21 := by
  refine rowCons (realize seed1390 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1389 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1391 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1392 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1393 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1391 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_22 : Row 108 22 22 := by
  refine rowCons (realize seed1291 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1397 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1398 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1302 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1399 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1397 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_23 : Row 108 23 23 := by
  refine rowCons (realize seed1307 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1406 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1407 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1408 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1409 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_24 : Row 108 24 24 := by
  refine rowCons (realize seed1319 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1328 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1329 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1330 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_25 : Row 108 25 25 := by
  refine rowCons (realize seed1334 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1413 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1342 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1413 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1343 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_26 : Row 108 26 26 := by
  refine rowCons (realize seed1350 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1416 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1417 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1362 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1363 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_27 : Row 108 27 27 := by
  refine rowCons (realize seed1367 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1418 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1370 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1256 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_28 : Row 108 28 28 := by
  refine rowCons (realize seed1262 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1378 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1379 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1272 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1380 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1274 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_29 : Row 108 29 29 := by
  refine rowCons (realize seed1390 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1391 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1390 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1392 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1393 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_30 : Row 108 30 30 := by
  refine rowCons (realize seed1291 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1397 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1398 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1301 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_31 : Row 108 31 31 := by
  refine rowCons (realize seed1307 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1405 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1406 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1404 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1407 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_32 : Row 108 32 32 := by
  refine rowCons (realize seed1319 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1411 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1327 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_33 : Row 108 33 33 := by
  refine rowCons (realize seed1334 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1342 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_34 : Row 108 34 34 := by
  refine rowCons (realize seed1350 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1416 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1359 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1360 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_35 : Row 108 35 35 := by
  refine rowCons (realize seed1367 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1369 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base108_36 : Row 108 36 36 := by
  refine rowCons (realize seed1378 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri108 : Tri 108 3 := by
  refine triCons base108_3 ?_
  refine triCons base108_4 ?_
  refine triCons base108_5 ?_
  refine triCons base108_6 ?_
  refine triCons base108_7 ?_
  refine triCons base108_8 ?_
  refine triCons base108_9 ?_
  refine triCons base108_10 ?_
  refine triCons base108_11 ?_
  refine triCons base108_12 ?_
  refine triCons base108_13 ?_
  refine triCons base108_14 ?_
  refine triCons base108_15 ?_
  refine triCons base108_16 ?_
  refine triCons base108_17 ?_
  refine triCons base108_18 ?_
  refine triCons base108_19 ?_
  refine triCons base108_20 ?_
  refine triCons base108_21 ?_
  refine triCons base108_22 ?_
  refine triCons base108_23 ?_
  refine triCons base108_24 ?_
  refine triCons base108_25 ?_
  refine triCons base108_26 ?_
  refine triCons base108_27 ?_
  refine triCons base108_28 ?_
  refine triCons base108_29 ?_
  refine triCons base108_30 ?_
  refine triCons base108_31 ?_
  refine triCons base108_32 ?_
  refine triCons base108_33 ?_
  refine triCons base108_34 ?_
  refine triCons base108_35 ?_
  refine triCons base108_36 ?_
  exact endTri (by decide)

end Ober
