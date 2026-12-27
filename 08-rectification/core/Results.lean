import Symmetry
import CriticalLadder
import EqualLadder
import CriticalCubic
import EqualCubic

/-! Main quantitative theorems. Each combines a sharp series-parallel
result with a strict lower bound and a universal upper bound over
arbitrary finite networks. Both choices of the hot terminal are covered. -/
namespace Diode

theorem benchmark_critical :
    Enclosure critical 21 4 (45061974 / 10000000) (1128079 / 250000) := by
  constructor
  · exact critical_attained
  · intro f r h hf hr
    exact ratio_le hf hr (critical_sp h) (critical_sp h.flip)
  · norm_num
  · obtain ⟨f,r,net,hr,t⟩ := CriticalLadder.lower
    have q := ratio_gt (by norm_num : (1:ℝ) ≤ 45061974 / 10000000) hr t
    exact ⟨_,net.realize q.1 hr,q.2⟩
  · rintro _ ⟨V,i,j,u,v,es,f,r,h,hf,hr,rfl⟩
    exact ratio_le hf hr (CriticalCubic.upper h) (CriticalCubic.upper h.flip)

theorem benchmark_equal :
    Enclosure equalBands 3 (43/22) (19608977 / 10000000) (306441 / 156250) := by
  constructor
  · exact equal_attained
  · intro f r h hf hr
    exact ratio_le hf hr (equal_sp h) (equal_sp h.flip)
  · norm_num
  · obtain ⟨f,r,net,hr,t⟩ := EqualLadder.lower
    have q := ratio_gt (by norm_num : (1:ℝ) ≤ 19608977 / 10000000) hr t
    exact ⟨_,net.realize q.1 hr,q.2⟩
  · rintro _ ⟨V,i,j,u,v,es,f,r,h,hf,hr,rfl⟩
    exact ratio_le hf hr (EqualCubic.upper h) (EqualCubic.upper h.flip)

end Diode

