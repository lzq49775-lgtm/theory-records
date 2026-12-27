import Profiles

noncomputable section
namespace Sharp
open Three Filter
open scoped Topology

variable {q y a m x : ℝ}

theorem high_cont {r : ℝ → ℝ} (hr : ContinuousAt r 0)
    (hp : 0 < 1+x-x*r 0) :
    ContinuousAt (fun e => highFactor x (r e)) 0 ∧
    ContinuousAt (fun e => highFrac x (r e)) 0 := by
  have h : ContinuousAt (fun e => highFactor x (r e)) 0 := by
    unfold highFactor
    exact continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul hr)) hp.ne'
  exact ⟨h,hr.mul h⟩

theorem outputs_cont {r : ℝ → ℝ} (hr : ContinuousAt r 0)
    (hp : 0 < 1+x-x*r 0) :
    ContinuousAt (fun e => heatHigh x (r e) e) 0 ∧
    ContinuousAt (fun e => scoreHigh x (r e) e) 0 := by
  obtain ⟨h1,h2⟩ := high_cont hr hp
  have hc : ContinuousAt (fun e : ℝ => 1-e) 0 := by fun_prop
  have h3 := (high_cont hc (x:=x) (by norm_num)).2
  have h4 : ContinuousAt (fun e => upperTwo x (r e) e) 0 := by
    unfold upperTwo; exact h1.add (h3.mul (by fun_prop))
  have h5 : ContinuousAt (fun e => upperThree x (r e) e) 0 := by
    unfold upperThree; exact h4.add (h3.mul (by unfold second; fun_prop))
  have hf := (h2.mul h1).div_const 2
  have hg := h3.mul (((h1.add h4).div_const 2).sub hf)
  exact ⟨continuousAt_const.mul h5,(hf.add hg).add
    (h3.mul (((h4.add h5).div_const 2).sub hg))⟩

theorem donor_cont (x : ℝ) :
    ContinuousAt (fun e => heatHigh x (1-e) e) 0 ∧ ContinuousAt (donorScore x) 0 :=
  outputs_cont (r:=fun e => 1-e) (by fun_prop) (by norm_num)

theorem recv_cont : ContinuousAt recvScore 0 := by
  unfold recvScore scoreLow published second outlet
  unfold second
  fun_prop

theorem heatLow_cont (x : ℝ) : ContinuousAt (heatLow x) 0 := by
  unfold heatLow outlet second; fun_prop

/-- The limiting denominators are strictly positive. The singular
first hot inlet of the receiver has already cancelled from the output. -/
theorem profile_cont (h : Exact q y a m) : ContinuousAt (profile q y) 0 := by
  obtain ⟨hdh,hds⟩ := donor_cont q
  have hds' := (donor_pos h.q_pos h.q_lt).ne'
  have hrs : recvScore 0 ≠ 0 := by rw [recv_zero]; norm_num
  have hrh := (outputs_cont (x:=y) (r:=fun e => e) continuousAt_id (by
    simpa using (show 0 < 1+y by linarith only [h.y_pos]))).1
  have hd : ContinuousAt (donorBase q) 0 := hdh.div hds hds'
  have hr : ContinuousAt (recvBase y) 0 := (heatLow_cont y).div recv_cont hrs
  have hd' : ContinuousAt (donorChange q) 0 := (hdh.sub (heatLow_cont q)).div hds hds'
  have hr' : ContinuousAt (recvChange y) 0 := (hrh.sub (heatLow_cont y)).div recv_cont hrs
  have hp : 0 < donorBase q 0+recvBase y 0 := by
    rw [(donor_projections h.q_pos h.q_lt).1,(recv_projections h.y_pos).1]
    have := h.q_pos; have := h.y_pos
    have := sub_pos.mpr h.q_lt; have := sub_pos.mpr h.y_lt
    unfold nominalD nominalR; positivity
  exact (hr'.sub hd').div (hd.add hr) hp.ne'

theorem profile_limit (h : Exact q y a m) :
    Tendsto (profile q y) (𝓝[>] 0) (𝓝 a) := by
  rw [← value_zero h]
  exact (profile_cont h).continuousWithinAt

theorem positive_near (h : Exact q y a m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1 ∧ 0 < donorScore q e ∧ 0 < recvScore e := by
  have hd := (donor_cont q).2.eventually (lt_mem_nhds (donor_pos h.q_pos h.q_lt))
  have hr := recv_cont.eventually (lt_mem_nhds (show 0 < recvScore 0 by rw [recv_zero]; norm_num))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hd.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds] with e he hb hp hs
  exact ⟨he,hb,hp,hs⟩

end Sharp
