import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base121_3 : Row 121 3 3 := by
  refine rowCons (realize seed2977 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2978 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2979 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2980 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2981 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2982 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2983 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2984 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2985 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2986 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2987 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2988 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed681 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed682 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed684 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed685 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_4 : Row 121 4 4 := by
  refine rowCons (realize seed2989 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2990 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2991 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2992 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2993 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2994 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2995 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2996 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2997 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2998 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2999 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed701 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3000 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed703 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3001 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed705 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_5 : Row 121 5 5 := by
  refine rowCons (realize seed3002 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3003 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3004 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3005 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3006 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3007 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3008 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3009 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3010 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed721 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3011 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed724 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_6 : Row 121 6 6 := by
  refine rowCons (realize seed3012 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3013 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3014 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3015 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3016 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3017 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3018 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed738 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3019 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed740 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3020 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed742 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed744 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_7 : Row 121 7 7 := by
  refine rowCons (realize seed3021 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3022 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3023 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3024 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3025 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3026 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3027 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed756 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed757 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed758 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed759 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_8 : Row 121 8 8 := by
  refine rowCons (realize seed3028 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3029 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3030 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3031 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3032 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed770 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3033 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed772 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed773 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed776 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_9 : Row 121 9 9 := by
  refine rowCons (realize seed3034 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3035 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3036 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3037 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed787 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed788 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed789 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed790 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed791 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed792 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed793 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_10 : Row 121 10 10 := by
  refine rowCons (realize seed3038 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3039 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3040 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed802 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed803 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed804 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed805 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed806 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed807 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_11 : Row 121 11 11 := by
  refine rowCons (realize seed3041 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3042 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed817 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed818 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed819 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed820 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed683 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed821 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed822 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_12 : Row 121 12 12 := by
  refine rowCons (realize seed3043 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed828 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed829 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed830 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed831 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed832 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed833 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed834 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_13 : Row 121 13 13 := by
  refine rowCons (realize seed3044 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed720 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed840 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed722 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed841 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed842 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed725 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_14 : Row 121 14 14 := by
  refine rowCons (realize seed847 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed848 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed849 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed850 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed743 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed851 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_15 : Row 121 15 15 := by
  refine rowCons (realize seed859 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed860 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed861 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed760 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed761 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_16 : Row 121 16 16 := by
  refine rowCons (realize seed773 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed774 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed775 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed867 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_17 : Row 121 17 17 := by
  refine rowCons (realize seed873 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed874 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed875 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_18 : Row 121 18 18 := by
  refine rowCons (realize seed807 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed808 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base121_19 : Row 121 19 19 := by
  refine rowCons (realize seed883 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri121 : Tri 121 3 := by
  refine triCons base121_3 ?_
  refine triCons base121_4 ?_
  refine triCons base121_5 ?_
  refine triCons base121_6 ?_
  refine triCons base121_7 ?_
  refine triCons base121_8 ?_
  refine triCons base121_9 ?_
  refine triCons base121_10 ?_
  refine triCons base121_11 ?_
  refine triCons base121_12 ?_
  refine triCons base121_13 ?_
  refine triCons base121_14 ?_
  refine triCons base121_15 ?_
  refine triCons base121_16 ?_
  refine triCons base121_17 ?_
  refine triCons base121_18 ?_
  refine triCons base121_19 ?_
  exact endTri (by decide)

theorem base122_3 : Row 122 3 3 := by
  refine rowCons (realize seed889 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed891 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed892 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed893 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed894 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed896 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_4 : Row 122 4 4 := by
  refine rowCons (realize seed905 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed905 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed906 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed910 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed911 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_5 : Row 122 5 5 := by
  refine rowCons (realize seed920 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed927 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed920 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed923 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed925 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_6 : Row 122 6 6 := by
  refine rowCons (realize seed934 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed940 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed941 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed942 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_7 : Row 122 7 7 := by
  refine rowCons (realize seed950 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed955 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed956 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed957 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed950 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_8 : Row 122 8 8 := by
  refine rowCons (realize seed965 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed969 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed970 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed971 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed972 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed965 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed968 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_9 : Row 122 9 9 := by
  refine rowCons (realize seed979 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed982 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed983 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed984 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed985 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed986 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed987 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed980 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_10 : Row 122 10 10 := by
  refine rowCons (realize seed993 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed995 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed996 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed997 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed998 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed999 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1000 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed993 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed994 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_11 : Row 122 11 11 := by
  refine rowCons (realize seed889 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed890 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed899 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1005 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1006 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1007 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed895 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1008 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed889 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_12 : Row 122 12 12 := by
  refine rowCons (realize seed905 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1013 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed907 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed908 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed909 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1014 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1015 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed912 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_13 : Row 122 13 13 := by
  refine rowCons (realize seed920 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed921 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed922 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1023 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed924 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1024 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed926 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_14 : Row 122 14 14 := by
  refine rowCons (realize seed1033 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed935 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed936 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed937 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed938 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed939 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_15 : Row 122 15 15 := by
  refine rowCons (realize seed950 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed951 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed952 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed953 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed954 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_16 : Row 122 16 16 := by
  refine rowCons (realize seed965 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed966 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed967 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1047 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_17 : Row 122 17 17 := by
  refine rowCons (realize seed987 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1052 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed981 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_18 : Row 122 18 18 := by
  refine rowCons (realize seed993 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1055 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base122_19 : Row 122 19 19 := by
  refine rowCons (realize seed889 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri122 : Tri 122 3 := by
  refine triCons base122_3 ?_
  refine triCons base122_4 ?_
  refine triCons base122_5 ?_
  refine triCons base122_6 ?_
  refine triCons base122_7 ?_
  refine triCons base122_8 ?_
  refine triCons base122_9 ?_
  refine triCons base122_10 ?_
  refine triCons base122_11 ?_
  refine triCons base122_12 ?_
  refine triCons base122_13 ?_
  refine triCons base122_14 ?_
  refine triCons base122_15 ?_
  refine triCons base122_16 ?_
  refine triCons base122_17 ?_
  refine triCons base122_18 ?_
  refine triCons base122_19 ?_
  exact endTri (by decide)

theorem base123_3 : Row 123 3 3 := by
  refine rowCons (realize seed3045 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3046 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3047 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1073 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1067 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1069 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1070 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1071 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1072 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_4 : Row 123 4 4 := by
  refine rowCons (realize seed3048 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3049 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3050 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1085 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1087 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1081 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1082 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1083 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1084 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_5 : Row 123 5 5 := by
  refine rowCons (realize seed3051 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3052 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1097 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1098 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1092 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1093 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_6 : Row 123 6 6 := by
  refine rowCons (realize seed1106 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1112 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1113 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1106 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1107 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1108 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1109 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_7 : Row 123 7 7 := by
  refine rowCons (realize seed1118 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1123 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1124 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1125 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1118 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1121 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1122 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_8 : Row 123 8 8 := by
  refine rowCons (realize seed1131 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1135 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1136 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1137 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1138 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1131 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1133 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1134 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_9 : Row 123 9 9 := by
  refine rowCons (realize seed1143 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1144 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1146 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1147 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1148 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1149 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1150 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1143 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1151 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_10 : Row 123 10 10 := by
  refine rowCons (realize seed1158 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1160 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1161 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1162 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1163 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1164 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1165 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1166 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_11 : Row 123 11 11 := by
  refine rowCons (realize seed1172 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1173 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1066 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1174 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1074 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1175 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1176 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1177 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1172 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_12 : Row 123 12 12 := by
  refine rowCons (realize seed1184 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1078 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1086 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1185 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1186 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1187 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1188 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1189 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_13 : Row 123 13 13 := by
  refine rowCons (realize seed1098 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1099 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1197 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1198 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1094 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1095 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1096 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_14 : Row 123 14 14 := by
  refine rowCons (realize seed1106 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1207 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1208 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1209 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1110 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1111 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_15 : Row 123 15 15 := by
  refine rowCons (realize seed1118 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1119 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1120 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1215 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1216 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_16 : Row 123 16 16 := by
  refine rowCons (realize seed1223 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1132 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1224 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1225 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_17 : Row 123 17 17 := by
  refine rowCons (realize seed1143 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1231 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1145 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_18 : Row 123 18 18 := by
  refine rowCons (realize seed1238 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1159 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base123_19 : Row 123 19 19 := by
  refine rowCons (realize seed1172 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri123 : Tri 123 3 := by
  refine triCons base123_3 ?_
  refine triCons base123_4 ?_
  refine triCons base123_5 ?_
  refine triCons base123_6 ?_
  refine triCons base123_7 ?_
  refine triCons base123_8 ?_
  refine triCons base123_9 ?_
  refine triCons base123_10 ?_
  refine triCons base123_11 ?_
  refine triCons base123_12 ?_
  refine triCons base123_13 ?_
  refine triCons base123_14 ?_
  refine triCons base123_15 ?_
  refine triCons base123_16 ?_
  refine triCons base123_17 ?_
  refine triCons base123_18 ?_
  refine triCons base123_19 ?_
  exact endTri (by decide)

theorem base124_3 : Row 124 3 3 := by
  refine rowCons (realize seed1244 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1246 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1249 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1250 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1252 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_4 : Row 124 4 4 := by
  refine rowCons (realize seed1262 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1262 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1267 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_5 : Row 124 5 5 := by
  refine rowCons (realize seed1279 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1286 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1279 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1282 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1283 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1284 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1285 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_6 : Row 124 6 6 := by
  refine rowCons (realize seed1291 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1297 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1298 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1291 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1294 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_7 : Row 124 7 7 := by
  refine rowCons (realize seed1307 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1312 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1313 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1314 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1307 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1308 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1309 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1311 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_8 : Row 124 8 8 := by
  refine rowCons (realize seed1319 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1323 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1324 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1325 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1326 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1319 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1322 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_9 : Row 124 9 9 := by
  refine rowCons (realize seed1334 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1337 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1338 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1339 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1340 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1341 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1334 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1336 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_10 : Row 124 10 10 := by
  refine rowCons (realize seed1350 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1352 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1353 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1354 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1355 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1356 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1357 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1350 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_11 : Row 124 11 11 := by
  refine rowCons (realize seed1367 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1245 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1254 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1247 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1248 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1257 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1368 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1251 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1367 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_12 : Row 124 12 12 := by
  refine rowCons (realize seed1262 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1263 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1264 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1265 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1266 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1377 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1268 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1269 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_13 : Row 124 13 13 := by
  refine rowCons (realize seed1385 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1280 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1281 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1386 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1387 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1388 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1389 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_14 : Row 124 14 14 := by
  refine rowCons (realize seed1291 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1292 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1293 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1396 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1295 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1296 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_15 : Row 124 15 15 := by
  refine rowCons (realize seed1307 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1401 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1402 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1310 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1403 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_16 : Row 124 16 16 := by
  refine rowCons (realize seed1319 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1320 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1321 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1410 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_17 : Row 124 17 17 := by
  refine rowCons (realize seed1334 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1335 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1412 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_18 : Row 124 18 18 := by
  refine rowCons (realize seed1350 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1351 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base124_19 : Row 124 19 19 := by
  refine rowCons (realize seed1367 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri124 : Tri 124 3 := by
  refine triCons base124_3 ?_
  refine triCons base124_4 ?_
  refine triCons base124_5 ?_
  refine triCons base124_6 ?_
  refine triCons base124_7 ?_
  refine triCons base124_8 ?_
  refine triCons base124_9 ?_
  refine triCons base124_10 ?_
  refine triCons base124_11 ?_
  refine triCons base124_12 ?_
  refine triCons base124_13 ?_
  refine triCons base124_14 ?_
  refine triCons base124_15 ?_
  refine triCons base124_16 ?_
  refine triCons base124_17 ?_
  refine triCons base124_18 ?_
  refine triCons base124_19 ?_
  exact endTri (by decide)

end Ober
