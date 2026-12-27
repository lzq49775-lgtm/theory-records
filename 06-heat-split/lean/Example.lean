import Allocation

/-!
The AMTD example of §2.4. Two identical three-stage branches sharing W=2.
The three prices in flow order are (1,1,2). The hot inlets and hot-side
capacity rates are all 1 and each conductance equals 9.
-/
noncomputable section
namespace AMTD
open HeatSplit

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def sampleStage (p : ℝ) : Stage := ⟨1,2/9+1/1,p⟩
def sample : List Stage := [sampleStage 2,sampleStage 1,sampleStage 1]

theorem sample_hardware :
    (∀ s ∈ sample, s.H = 1 ∧ s.d = 2/9+1/1) ∧ FiniteUnit sample ∧
    sample.map Stage.price = [2,1,1] ∧ Positive (sample.map Stage.price) ∧
    ¬ Allowed (sample.map Stage.price) := by
  have hh : ∀ s ∈ sample, s.H = 1 ∧ s.d = 2/9+1/1 := by
    simp [sample,sampleStage]
  refine ⟨hh,fun s hs => ⟨9,by norm_num,(hh s hs).2⟩,rfl,?_,?_⟩
  · norm_num [sample,sampleStage,Positive]
  · norm_num [sample,sampleStage,Allowed,cap]

theorem sample_feasible : UnitHot sample 1 ∧ approaches sample 1 := by
  have hu : UnitHot sample 1 := by
    norm_num [UnitHot,sample,sampleStage,Good,T,run,step,frac]
  exact ⟨hu,unit_approaches hu⟩

/-- At w=v=1, both terminal approaches at each stage equal 1-t_out. -/
theorem sample_approach_values :
    1 - T [sampleStage 1] 1 = 1/10 ∧
    1 - T [sampleStage 1,sampleStage 1] 1 = 1/100 ∧
    1 - T sample 1 = 1/1000 := by
  norm_num [T,sample,sampleStage,run,step,frac]

theorem sample_derivatives :
    V sample 1 = 126/125 ∧ HasDerivAt (V sample) (10773/10000) 1 ∧
    deriv (deriv (V sample)) 1 = 25839/100000 := by
  have hg := sample_feasible.1.1
  have hm := marginal hg
  have he : (run sample 1).C / 2 = 10773/10000 := by
    norm_num [sample,sampleStage,run,step,frac]
  rw [he] at hm
  have hz := (jet_identity hg).2.2.2
  have hs : (jets (inputs sample 1)).Z = -25839/100000 := by
    norm_num [sample,sampleStage,inputs,T,run,step,frac,jets,advance,eta]
  rw [hs] at hz
  exact ⟨by norm_num [V,sample,sampleStage,run,step,frac],hm,by linarith only [hz]⟩

theorem sample_minimum :
    TwinMinimum sample ∧ HasDerivAt (deriv (twin sample)) (25839/50000) 1 := by
  have hd := sample_derivatives.2.2
  have hu := sample_feasible.1
  refine ⟨twin_minimum hu (by rw [hd]; norm_num),?_⟩
  have hh := (twin_derivatives hu).2.2
  rw [hd,show (2:ℝ)*(25839/100000) = 25839/50000 by norm_num] at hh
  exact hh

theorem sample_improvement :
    approaches sample (99/100) ∧ approaches sample (2-99/100) ∧
    twin sample (99/100) - twin sample 1 = 283562355080268/10972941045214373875 ∧
    twin sample 1 < twin sample (99/100) := by
  norm_num [approaches,twin,revenue,V,sample,sampleStage,run,step,frac]

end AMTD
