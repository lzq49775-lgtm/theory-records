import ThreeLinks
import Mathlib.Data.Real.Sqrt

/-! A finite binary tree separates the two currents. The sum of the smaller
flows at its leaves is bounded by their square-root overlap. -/
namespace Diode.Three
noncomputable section
open Filter Topology

def out (a : ℝ) (x : Pt) (f F : ℝ) : Trace :=
  fun φ => term x H (f-F) φ + term x (M a) F φ

structure Shares (t p q : ℝ) : Prop where
  posP : 0 < p
  posQ : 0 < q
  sum : p+q = 1
  diff : q < p
  room : p < t*q

def decay (p q : ℝ) := 2*Real.sqrt (p*q)

variable {t p q a b f r : ℝ}

theorem shares_exist (ht : 1 < t) : ∃ p q, Shares t p q := by
  have e : 0 < t+3 := by linarith
  refine ⟨(t+1)/(t+3),2/(t+3),div_pos (by linarith) e,div_pos (by norm_num) e,?_,?_,?_⟩
  · rw [← add_div,div_eq_iff e.ne'];ring
  · exact (div_lt_div_iff_of_pos_right e).mpr (by linarith)
  · rw [← mul_div_assoc,div_lt_div_iff_of_pos_right e];linarith

theorem Shares.contraction (s : Shares t p q) : decay p q < 1 := by
  have h := Real.sq_sqrt (mul_pos s.posP s.posQ).le
  have l : 4*(p*q) < 1 := by
    nlinarith only [congrArg (fun x : ℝ => x^2) s.sum,sq_pos_of_pos (sub_pos.mpr s.diff)]
  unfold decay
  nlinarith only [l,h]

private theorem combine (s : Shares t p q) (n : ℕ) (f r : ℝ) :
    decay p q ^ n * Real.sqrt ((p*f)*(q*r)) +
      decay p q ^ n * Real.sqrt ((q*f)*(p*r)) =
      decay p q ^ (n+1) * Real.sqrt (f*r) := by
  rw [show (p*f)*(q*r) = (p*q)*(f*r) by ring,show (q*f)*(p*r) = (p*q)*(f*r) by ring,
    Real.sqrt_mul (mul_pos s.posP s.posQ).le,pow_succ]
  unfold decay
  ring

private theorem add_out (x y Z : Pt) (a u v w D E : ℝ) (eq : v+w = u) (φ : Test) :
    term x y v φ + out a y v D φ + (term x Z w φ + out a Z w E φ) =
      out a x u (D+E) φ := by
  rw [← eq];unfold out term;ring

theorem tree (ht : 1 < t) (s : Shares t p q) (ha : 0 < a) (ha' : a < 1/4)
    (n : ℕ) (h : Branch b f r) :
    ∃ F R : ℝ, 0 ≤ F ∧ F ≤ f ∧ 0 ≤ R ∧ R ≤ r ∧
      F+(r-R) ≤ decay p q ^ n * Real.sqrt (f*r) ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), Carry t z (out a (P b f r) f F) (out a (P b f r) r R) := by
  induction n generalizing b f r with
  | zero =>
    have hf := h.posF
    have hr := h.posR
    have sq := Real.sq_sqrt (mul_pos hf hr).le
    have nn := Real.sqrt_nonneg (f*r)
    rcases le_or_gt r f with e|e
    · refine ⟨0,0,le_rfl,hf.le,le_rfl,hr.le,?_,?_⟩
      · simp only [pow_zero,one_mul,sub_zero,zero_add]
        nlinarith only [nn,sq,mul_le_mul_of_nonneg_right e hr.le]
      · filter_upwards [h.toHot ht e] with z k
        apply Carry.change k <;> intro φ <;> simp [out,term]
    · refine ⟨f,r,hf.le,le_rfl,hr.le,le_rfl,?_,?_⟩
      · simp only [pow_zero,one_mul,sub_self,add_zero]
        nlinarith only [nn,sq,mul_le_mul_of_nonneg_left e.le hf.le]
      · filter_upwards [h.toMiddle ht ha ha'] with z k
        apply Carry.change k <;> intro φ <;> simp [out,term]
  | succ n ih =>
    have lo : q < t*p := s.diff.trans (by simpa using mul_lt_mul_of_pos_right ht s.posP)
    obtain ⟨c,hc,lc⟩ := h.descend ht s.posP s.posQ s.room lo
    obtain ⟨d,hd,ld⟩ := h.descend ht s.posQ s.posP lo s.room
    obtain ⟨F,R,F₀,F₁,R₀,R₁,k,carr⟩ := ih hc
    obtain ⟨G,S,G₀,G₁,S₀,S₁,l,darr⟩ := ih hd
    have ef : p*f+q*f = f := by rw [← add_mul,s.sum,one_mul]
    have er : q*r+p*r = r := by rw [← add_mul,add_comm q,s.sum,one_mul]
    refine ⟨F+G,R+S,add_nonneg F₀ G₀,(add_le_add F₁ G₁).trans_eq ef,
      add_nonneg R₀ S₀,(add_le_add R₁ S₁).trans_eq er,?_,?_⟩
    · rw [← combine s n f r]
      linarith only [k,l,er]
    · filter_upwards [lc,carr,ld,darr] with z l₁ c₁ l₂ c₂
      exact ((Carry.plus l₁ c₁).plus (Carry.plus l₂ c₂)).change
        (add_out _ _ _ _ _ _ _ _ _ ef) (add_out _ _ _ _ _ _ _ _ _ er)

theorem separate (ht : 1 < t) (ha : 0 < a) (ha' : a < 1/4) :
    ∃ F R : ℝ, 0 ≤ F ∧ F ≤ 1 ∧ 0 ≤ R ∧ R ≤ 1 ∧ F+(1-R) < a ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), Carry t z (out a O 1 F) (out a O 1 R) := by
  obtain ⟨p,q,s⟩ := shares_exist ht
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha s.contraction
  have root : Branch 1 1 1 := ⟨zero_lt_one,zero_lt_one,zero_lt_one,by norm_num,by norm_num⟩
  obtain ⟨F,R,b,c,d,e,k,l⟩ := tree ht s ha ha' n root
  rw [show P 1 1 1 = O by norm_num [P,O]] at l
  rw [one_mul,Real.sqrt_one,mul_one] at k
  exact ⟨F,R,b,c,d,e,k.trans_lt hn,l⟩

end
end Diode.Three
