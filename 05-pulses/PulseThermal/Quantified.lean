import PulseThermal.PrintedTable
import PulseThermal.Readout

/-! Half-duty results stated directly in the printed numbers. -/

noncomputable section
open Set
namespace PulseThermal
open Timing Grid Table

set_option maxHeartbeats 1300000 in
theorem half_optimum :
    ∃ p ∈ Ioo (0.428577221530310912:ℝ) 0.428577221530330913, p ∈ OpenUnit ∧
      risk (1/2) p ∈ Icc 0.002713664052941060710058073 0.002713664052941060710060074 ∧
      ∀ q ∈ OpenUnit, q ≠ p → risk (1/2) p < risk (1/2) q := by
  have h := row17_certified.2.2.2
  rw [show v row17.d = 1/2 by norm_num [v,Dyadic.val,S,row17],
    show v row17.pLo = 0.428577221530310912 by norm_num [v,Dyadic.val,S,row17],
    show v row17.pHi = 0.428577221530330913 by norm_num [v,Dyadic.val,S,row17],
    show v row17.eLo = 0.002713664052941060710058073 by norm_num [v,Dyadic.val,S,row17],
    show v row17.eHi = 0.002713664052941060710060074 by norm_num [v,Dyadic.val,S,row17]] at h
  exact h

theorem half_print :
    AffineBound (1/2) 0.428577221530 0.5027136641 0.6976018171 0.1976018171 0.002713665 := by
  have h := display17_certified.2.2
  rw [show v row17.d = 1/2 by norm_num [v,Dyadic.val,S,row17],
    show v (p12 display17.first) = 0.428577221530 by norm_num [v,Dyadic.val,S,p12,display17],
    show v (c10 display17.dc) = 0.5027136641 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (c10 display17.early) = 0.6976018171 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (c10 display17.last) = 0.1976018171 by norm_num [v,Dyadic.val,S,c10,display17],
    show v (u9 display17.bound) = 0.002713665 by norm_num [v,Dyadic.val,S,u9,display17]] at h
  exact h

theorem half_precision (q : ℝ) (hq : q ∈ OpenUnit) :
    0.002713664052941060710058073 ≤ risk (1/2) q ∧
    0.002713665 ≤ 1.00000035 * risk (1/2) q ∧
    Sampling.E ≤ 1.000146 * risk (1/2) q := by
  obtain ⟨p,_,_,hE,h⟩ := half_optimum
  have hlo : 0.002713664052941060710058073 ≤ risk (1/2) q := by
    by_cases he : q = p
    · rw [he]; exact hE.1
    exact hE.1.trans (h q hq he).le
  refine ⟨hlo,by linarith only [hlo],?_⟩
  unfold Sampling.E
  linarith only [hlo]

theorem simple_is_earlier :
    ∃ p ∈ OpenUnit, 3/7 < p ∧ risk (1/2) p < risk (1/2) (3/7) ∧
      ∀ q ∈ OpenUnit, risk (1/2) p ≤ risk (1/2) q := by
  obtain ⟨p,hp,hpu,_,h⟩ := half_optimum
  have ht : 3/7 < p := (show (3:ℝ)/7 < 0.428577221530310912 by norm_num).trans hp.1
  refine ⟨p,hpu,ht,h (3/7) Sampling.in_unit ht.ne,?_⟩
  intro q hq
  by_cases he : q = p
  · rw [he]
  exact (h q hq he).le

end PulseThermal
