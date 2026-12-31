import DualChain
import DualStrict
/- The same unit-band table supplies both the finite physical witness and
   the globally optimal series-parallel ratio. Bool contains exactly two labels. -/
namespace Diode.Dual
noncomputable section
open Bands Filter Topology
variable {ι : Type} {d : Table ι} {S ε : ℝ} {n : ℕ}

def Reciprocal (d : Table Bool) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ i, i<d.N → d.k true i * d.k false i = c

theorem witness (hn : 0<n) (hε : 0<ε) :
    ∃ (d : Table Bool) (S f r : ℝ), d.N = 2*n+1 ∧ (∀ i, d.T i = i) ∧ d.Optimal S ∧
      Reciprocal d ∧ 1 < S ∧ S < 1+ε ∧ Three.FiniteCore.Physical d f r ∧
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
  obtain ⟨z,f,r,g,phy,fl,fu,rl,ru⟩ := close (by linarith) hn ht p u gain
  obtain ⟨s,opt,sl,su⟩ := sp g n
  have ord : r<f := ru.trans_lt (w.trans_le fl)
  have rp := zero_lt_one.trans_le rl
  have prodlaw : Reciprocal (tab n (1+4*a) z true) := by
    have zp := g.2.1
    have lz := sub_pos.mpr g.2.2
    exact ⟨(1+4*a)*(1-z)^2*z^n,by positivity,productLaw n g⟩
  refine ⟨tab n (1+4*a) z true,s,f,r,rfl,fun i => rfl,opt,prodlaw,strictSP hn g opt,su.trans_lt v,phy,?_⟩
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

theorem cap [Fintype ι] [Nonempty ι] (s : d.Optimal S) :
    IsLUB (Three.rates d) (Three.G d) ∧ Three.G d / S ≤ Table.factor d.N := by
  obtain ⟨T,o,h⟩ := d.limit
  rw [Three.optimum_unique o s] at h
  have u : ∀ q ∈ Three.rates d, q ≤ Table.factor d.N*S := by
    rintro _ ⟨f,r,w,rfl⟩
    exact h f r w
  exact ⟨isLUB_csSup (Three.nonempty_rates d) ⟨_,u⟩,
    (div_le_iff₀ s.1).mpr (csSup_le (Three.nonempty_rates d) u)⟩

def values (m : ℕ) (δ : ℝ) := {x : ℝ | ∃ (d : Table Bool) (s : ℝ), d.N=m ∧
  (∀ i, d.T i=i) ∧ Reciprocal d ∧ d.Optimal s ∧ 1 < s ∧ s < 1+δ ∧ x=Three.G d / s}

theorem sharp (hn : 0<n) (hε : 0<ε) :
    IsLUB (values (2*n+1) ε) (L n) := by
  constructor
  · rintro _ ⟨d,s,ne,_,_,op,_,_,rfl⟩
    have b := (cap op).2
    rw [ne,show Table.factor (2*n+1)=2*n+1 by unfold Table.factor;omega,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at b
    exact b
  · intro ub hub
    by_contra! e
    have u : 0<min ε (L n-ub) := lt_min hε (by linarith)
    obtain ⟨d,s,f,r,ne,t,op,rc,l,h,phy,lo,_⟩ := witness hn u
    have h' : s<1+ε := h.trans_le (by linarith [min_le_left ε (L n-ub)])
    have hrate := (cap op).1.1 (show ratio f r ∈ Three.rates d from
      ⟨f,r,(Three.FiniteCore.network_iff ..).mpr phy,rfl⟩)
    have hi : Three.G d / s ≤ ub := hub ⟨d,s,ne,t,rc,op,l,h',rfl⟩
    linarith only [min_le_right ε (L n-ub),lo,hi,div_le_div_of_nonneg_right hrate op.1.le]

theorem three (hε : 0<ε) : IsLUB (values 3 ε) 3 := by
  have h := sharp (n:=1) (by decide) hε
  norm_num [L] at h
  exact h
theorem five (hε : 0<ε) : IsLUB (values 5 ε) 5 := by
  have h := sharp (n:=2) (by decide) hε
  norm_num [L] at h
  exact h
end
end Diode.Dual
