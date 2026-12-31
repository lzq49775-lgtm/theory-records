import OddChain
import OddSP
import Sharp
/- Sharpness for every positive band count, reusing Table.limit,
   the even construction, and Three.G (equal to the finite connected model). -/
namespace Diode.Odd
noncomputable section
open Material Bands Filter Topology
local instance : Fintype Material := ⟨{A,B,C},by intro m; cases m <;> simp⟩
local instance : Nonempty Material := ⟨A⟩
variable {ι : Type} {d : Table ι} {S ε : ℝ} {n : ℕ}

theorem witness (hn : 0<n) (hε : 0<ε) :
    ∃ (d : Table Material) (S f r : ℝ), d.N = 2*n+1 ∧ (∀ i, d.T i = i) ∧ d.Optimal S ∧
      1 ≤ S ∧ S < 1+ε ∧ Three.FiniteCore.Physical d f r ∧
      L n-ε < ratio f r / S ∧ ratio f r / S < L n := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), a < 1/8 :=
    Three.near (by fun_prop) (by fun_prop) (by norm_num)
  have h₂ : ∀ᶠ a in 𝓝[>] (0:ℝ), 1+4*a < 1+ε :=
    Three.near (by fun_prop) (by fun_prop) (by linarith)
  have h₃ : ∀ᶠ a in 𝓝[>] (0:ℝ), 1+2*n*a < L n-(2*n+2)*a :=
    Three.near (by fun_prop) (by fun_prop) (by unfold L;linarith)
  have h₄ : ∀ᶠ a in 𝓝[>] (0:ℝ),
      (L n-ε)*(1+4*a)*(1+2*n*a) < L n-(2*n+2)*a :=
    Three.near (by fun_prop) (by fun_prop) (by simp [hε])
  obtain ⟨a,p,u,v,w,y⟩ := (Three.eventual_pos.and (h₁.and (h₂.and (h₃.and h₄)))).exists
  have ht : 1 < 1+4*a := by linarith
  have gain : 1 < (1+4*a)*(1-2*a) := by nlinarith
  obtain ⟨z,f,r,g,phy,fl,fu,rl,ru⟩ := close hn ht p u gain
  obtain ⟨s,opt,sl,su⟩ := sp g n
  have ord : r<f := ru.trans_lt (w.trans_le fl)
  have rp := zero_lt_one.trans_le rl
  refine ⟨tab n (1+4*a) z,s,f,r,rfl,fun i => rfl,opt,sl,su.trans_lt v,phy,?_⟩
  rw [ratio,max_eq_left ord.le,min_eq_right ord.le]
  constructor
  · rw [lt_div_iff₀ opt.1,lt_div_iff₀ rp]
    rcases le_or_gt (L n-ε) 0 with e|e
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg e opt.1.le) rp.le).trans_lt
        (rp.trans ord)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left su e.le) ru rp.le
      (mul_pos e (zero_lt_one.trans ht)).le).trans_lt (y.trans_le fl)
  · rw [div_lt_iff₀ opt.1,div_lt_iff₀ rp,mul_assoc]
    have lp : 0 < L n := by unfold L;positivity
    exact fu.trans_le (le_mul_of_one_le_right lp.le (one_le_mul_of_one_le_of_one_le sl rl))

def gains (m : ℕ) : Set ℝ := {x | ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α)
  (d : Table α) (s : ℝ), d.N=m ∧ d.Optimal s ∧ x=Three.G d / s}
def value (m : ℕ) := sSup (gains m)

theorem cap [Fintype ι] [Nonempty ι] (s : d.Optimal S) :
    IsLUB (Three.rates d) (Three.G d) ∧ Three.G d / S ≤ Table.factor d.N := by
  obtain ⟨T,o,h⟩ := d.limit
  rw [Three.optimum_unique o s] at h
  have u : ∀ q ∈ Three.rates d, q ≤ Table.factor d.N*S := by
    rintro _ ⟨f,r,w,rfl⟩
    exact h f r w
  exact ⟨isLUB_csSup (Three.nonempty_rates d) ⟨_,u⟩,
    (div_le_iff₀ s.1).mpr (csSup_le (Three.nonempty_rates d) u)⟩

theorem lift [Fintype ι] [Nonempty ι] {f r b : ℝ} {m : ℕ} (e : d.N=m)
    (s : d.Optimal S) (w : d.Network f r) (l : b<ratio f r / S) :
    ∃ x ∈ gains m, b < x := by
  have h := (cap s).1.1 (show ratio f r ∈ Three.rates d from ⟨f,r,w,rfl⟩)
  exact ⟨_,⟨ι,inferInstance,inferInstance,d,S,e,s,rfl⟩,
    l.trans_le (div_le_div_of_nonneg_right h s.1.le)⟩

theorem approx (m : ℕ) (hm : 0<m) (he : 0<ε) :
    ∃ x ∈ gains m, (Table.factor m:ℝ)-ε < x := by
  by_cases one : m=1
  · subst m
    let t := 1+ε/2
    have ht : 1<t := by unfold t;linarith
    obtain ⟨s,e,_,u⟩ := sp (show Good t (1/2) from ⟨ht,by norm_num,by norm_num⟩) 0
    let d := tab 0 t (1/2)
    obtain ⟨_,f,r,w,rfl⟩ := Three.nonempty_rates d
    apply lift (d:=d) (show d.N=1 from rfl) e w
    have h : 1 ≤ ratio f r :=
      (one_le_div (lt_min w.1 w.2.1)).mpr ((min_le_left ..).trans (le_max_left ..))
    rw [show Table.factor 1=1 by rfl,Nat.cast_one,lt_div_iff₀ e.1]
    have l := e.2.2 _ _ e.2.1.sp e.1 zero_lt_one
    have sl : 1≤s := le_trans ((one_le_div (lt_min e.1 zero_lt_one)).mpr
      ((min_le_left ..).trans (le_max_left ..))) l
    unfold t at u
    linarith only [u,h,he,mul_le_mul_of_nonneg_left sl he.le]
  rcases show (∃ i, m=2*(i+1)) ∨ (∃ i, 0 < i ∧ m=2*i+1) from by
    by_cases e : m%2=0
    · exact Or.inl ⟨m/2-1,by omega⟩
    · exact Or.inr ⟨m/2,by omega,by omega⟩ with ⟨i,rfl⟩|⟨i,h,rfl⟩
  · obtain ⟨d,s,f,r,e,_,o,w,k,_⟩ := (sharp_even i).2 ε he
    rw [show Table.factor (2*(i+1))=2*i+1 by unfold Table.factor;omega,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact lift e o w k
  · obtain ⟨d,s,f,r,e,_,o,_,_,w,k,_⟩ := witness h he
    rw [show Table.factor (2*i+1)=2*i+1 by unfold Table.factor;omega,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact lift e o ((Three.FiniteCore.network_iff ..).mpr w) k

theorem sharp (m : ℕ) (hm : 0<m) : IsLUB (gains m) (Table.factor m : ℝ) := by
  constructor
  · rintro _ ⟨α,fin,inh,d,s,e,o,rfl⟩
    rw [← e];exact (cap o).2
  · intro u hu
    by_contra! lt
    obtain ⟨x,h,k⟩ := approx m hm (sub_pos.mpr lt)
    linarith only [hu h,k]

theorem formula (m : ℕ) (hm : 0<m) : value m = (Table.factor m : ℝ) := by
  obtain ⟨x,h,_⟩ := approx m hm zero_lt_one
  have e := sharp m hm
  exact (isLUB_csSup (show (gains m).Nonempty from ⟨x,h⟩) ⟨_,e.1⟩).unique e

theorem odd (n : ℕ) : value (2*n+1) = 2*(n:ℝ)+1 := by
  rw [formula _ (by omega),show Table.factor (2*n+1)=2*n+1 by unfold Table.factor;omega]
  push_cast; rfl

theorem five : value 5 = 5 := by
  convert odd 2 using 1; norm_num
end
end Diode.Odd
