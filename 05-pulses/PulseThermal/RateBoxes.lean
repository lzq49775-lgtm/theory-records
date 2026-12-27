import PulseThermal.FreeResult

/-! Coarse boxes used for uniform estimates near the limiting design. -/

noncomputable section
open Set
namespace PulseThermal.Free

structure Located (A B C p E l t r s : ℝ) : Prop extends Ripple A B C p E l t r s where
  hB : B ∈ Icc (0:ℝ) 0.5
  smallC : C ≤ 0.18
  window : p ∈ Icc (0.57:ℝ) 0.58
  room : E ≤ 0.0012
  first : l ∈ Icc (0.5:ℝ) 0.6
  next : t ∈ Icc (2:ℝ) 3
  third : r ∈ Icc (5:ℝ) 6
  last : s ∈ Icc (20:ℝ) 21

theorem located : ∃ A B C p l t r s : ℝ,
    Located A B C p freeRadius l t r s ∧
    p ∈ Icc (0.57060730709726513851019597:ℝ) 0.57060730709726513851019598 := by
  obtain ⟨x,hx,hs⟩ := Chart.exists_ripple
  unfold Root.solved at hs
  have hb := Chart.loc1 x hx
  have hc := Chart.loc2 x hx
  have hp := Chart.loc3 x hx
  have he := Chart.loc4 x hx
  have hl := Chart.loc5 x hx
  have ht := Chart.loc6 x hx
  have hr := Chart.loc7 x hx
  have hw := Chart.loc8 x hx
  have hu : Root.runAll Chart.chart x 3 < 1 := hp.2.trans_lt (by norm_num)
  obtain ⟨hglb,_⟩ := hs.infimum hu
  have hn : (allBounds (1/2)).Nonempty := by
    obtain ⟨w,hw',h⟩ := hs.approach hu zero_lt_one
    exact ⟨_,_,_,hs.hp,lt_add_of_pos_right _ hw'.1,h⟩
  rw [freeRadius,hglb.csInf_eq hn]
  refine ⟨_,_,_,_,_,_,_,_,⟨hs,?_,?_,?_,?_,?_,?_,?_,?_⟩,hp⟩
  · exact ⟨(le_trans (by norm_num) hb.1),hb.2.trans (by norm_num)⟩
  · exact hc.2.trans (by norm_num)
  · exact ⟨(le_trans (by norm_num) hp.1),hp.2.trans (by norm_num)⟩
  · exact he.2.trans (by norm_num)
  · exact ⟨(le_trans (by norm_num) hl.1),hl.2.trans (by norm_num)⟩
  · exact ⟨(le_trans (by norm_num) ht.1),ht.2.trans (by norm_num)⟩
  · exact ⟨(le_trans (by norm_num) hr.1),hr.2.trans (by norm_num)⟩
  · exact ⟨(le_trans (by norm_num) hw.1),hw.2.trans (by norm_num)⟩

end PulseThermal.Free
