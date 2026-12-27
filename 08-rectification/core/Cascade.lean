import CascadeLinks
import Mathlib.Data.Real.Archimedean

/-!
A constructive result for every even number of bands. Only two material
labels occur. The comparison is against all finite SP networks and both
terminal directions. There is no global constant independent of band count.
-/
namespace Diode.Cascade
noncomputable section
open Ports Material

variable {t l r L a b : ℝ} {n i : ℕ} {K : Lib} {X Y Z' : Pt}

def segment (L f g : ℝ) (A B : Pt) (k : ℝ) : Trace :=
  fun φ => term A B f φ + k*term (O L) (H L) g φ
def Part (K : Lib) (t L : ℝ) (X Y : Pt) (a : ℝ) :=
  Carry K L (segment L (bulk t) (push t) X Y a) (segment L (back t) (draw t) X Y a)

theorem Part.join (u : Part K t L X Y a) (v : Part K t L Y Z' b) :
    Part K t L X Z' (a+b) := by
  apply Carry.change (Carry.plus u v) <;> intro φ <;> unfold segment term <;> ring

theorem Part.origin (K : Lib) (t L : ℝ) (X : Pt) : Part K t L X X 0 := by
  exact ⟨[],by simp,fun φ => by simp [segment,term,action],
    fun φ => by simp [segment,term,action]⟩

theorem basic (u : Port K L X Y (bulk t) (back t)) : Part K t L X Y 0 := by
  apply Carry.change u <;> intro φ <;> simp [segment]

theorem unit (ht : 16 ≤ t) (hi : i+1 < n) (h : slopes t l r) :
    Part (lib t n l r) t (size t n) (P t (size t n) (cut t (i+1)))
      (M t (size t n) (cut t (i+1))) 1 := by
  obtain ⟨a,b⟩ := sides ht hi h
  have u := centerLink ht hi h
  obtain ⟨_,_,_,ef,er,_⟩ := budgets ht
  apply Carry.change (Carry.plus (Carry.plus a b) u)
  · intro φ;unfold segment term;rw [ef];ring
  · intro φ;unfold segment term;rw [er];ring

theorem chain (ht : 16 ≤ t) (hi : i < n) (h : slopes t l r) :
    Part (lib t n l r) t (size t n) (O (size t n)) (start t (size t n) i) i := by
  induction i with
  | zero =>
    rw [Nat.cast_zero,show start t (size t n) 0 = O (size t n) by simp [start]]
    exact Part.origin _ _ _ _
  | succ i ih =>
    have w := (ih (by omega)).join (basic (mainLink ht (show i < n by omega) h false))
    rw [Nat.cast_add,Nat.cast_one]
    have p := w.join (unit ht hi h)
    rw [add_zero] at p
    simpa only [start,if_neg (Nat.succ_ne_zero i)] using p

def mid (t : ℝ) (n : ℕ) : Pt := (cut t n,cut t n)

theorem half (ht : 16 ≤ t) (h : slopes t l r) (i : ℕ) :
    Part (lib t (i+1) l r) t (size t (i+1)) (O (size t (i+1))) (mid t (i+1)) i := by
  have x := (chain ht (Nat.lt_succ_self i) h).join
    (basic (mainLink ht (Nat.lt_succ_self i) h true))
  have e : stop t (size t (i+1)) i true = mid t (i+1) := by
    simp [stop,mid,size]
    ring
  rwa [e,add_zero] at x

theorem other (ht : 16 ≤ t) (i : ℕ) :
    Part (lib t (i+1) t 1) t (size t (i+1)) (mid t (i+1)) (H (size t (i+1))) i := by
  have p := half ht (show slopes t 1 t from Or.inr ⟨rfl,rfl⟩) i
  rw [← mirror_lib ht t 1] at p
  have z := Carry.turnAround p
  have eo (L : ℝ) : reflect L (O L) = H L := by simp [reflect,O,H]
  have eh (L : ℝ) : reflect L (H L) = O L := by simp [reflect,O,H]
  have em (n : ℕ) : reflect (size t n) (mid t n) = mid t n := by
    simp only [reflect,mid,size];congr 1 <;> ring
  apply Carry.change z <;> intro φ <;>
    simp only [segment,term,Function.comp_apply,eo,eh,em] <;> ring

def F (t : ℝ) (i : ℕ) := bulk t+2*i*push t
def Q (t : ℝ) (i : ℕ) := back t+2*i*draw t
def gain (t : ℝ) (i : ℕ) := F t i/Q t i/t
def limit (i : ℕ) : ℝ := 2*i+1

theorem network (ht : 16 ≤ t) (i : ℕ) :
    ∃ (u v : Pt → ℝ) (es : List (Bond Pt)), (∀ e ∈ es, e.m ≠ C) ∧
      Device (lib t (i+1) t 1) (size t (i+1)) (O (size t (i+1))) (H (size t (i+1)))
        u v es (F t i) (Q t i) := by
  have u := (half ht (show slopes t t 1 from Or.inl ⟨rfl,rfl⟩) i).join (other ht i)
  apply Port.device _ (size_pos ht (Nat.succ_pos i))
  apply Carry.change u <;> intro φ <;> simp only [segment,term,F,Q] <;> ring

theorem attainable (ht : 16 ≤ t) (i : ℕ) :
    Achievable (lib t (i+1) t 1) (size t (i+1)) (F t i / Q t i) := by
  obtain ⟨u,v,es,_,net⟩ := network ht i
  have q : 0 < Q t i := by
    obtain ⟨x,y,_⟩ := budgets ht
    unfold Q;positivity
  have b : Q t i < F t i := by
    obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0 ≤ x ∧ t=16+x := ⟨t-16,by linarith,by ring⟩
    rw [e]
    apply sub_pos.mp
    unfold Q F bulk back push draw
    ring_nf
    positivity
  simpa only [ratio,max_eq_left b.le,min_eq_right b.le] using net.realize (q.trans b) q

set_option maxHeartbeats 800000 in
theorem estimate (ht : 16 ≤ t) (i : ℕ) :
    limit i-10*(limit i)^2/t < gain t i ∧ gain t i < limit i := by
  have h := (positive ht).1
  have q : 0 < Q t i := by
    obtain ⟨x,y,_⟩ := budgets ht
    unfold Q;positivity
  unfold gain
  rw [lt_div_iff₀ h,sub_mul,div_mul_cancel₀ _ h.ne',lt_div_iff₀ q,
    div_lt_iff₀ h,div_lt_iff₀ q]
  obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0 ≤ x ∧ t=16+x := ⟨t-16,by linarith,by ring⟩
  rw [e]
  unfold limit F Q bulk back push draw
  constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity

theorem optimalSP (ht : 16 ≤ t) (i : ℕ) :
    SP (lib t (i+1) t 1) 0 (size t (i+1)) (size t (i+1)) 0 t 1 ∧
    (∀ f q : ℝ, SP (lib t (i+1) t 1) 0 (size t (i+1)) (size t (i+1)) 0 f q →
      0 < f → 0 < q → ratio f q ≤ t) := by
  refine ⟨sp_eq ht (Nat.succ_pos i),?_⟩
  exact fun f q h hf hq => ratio_le hf hq (sp_le ht (Nat.succ_pos i) h)
    (sp_le ht (Nat.succ_pos i) h.flip)

/-- For 2(i+1) bands the normalized ratio can be arbitrarily close to 2i+1. -/
theorem near (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 16 ≤ t ∧ Achievable (lib t (i+1) t 1) (size t (i+1)) (F t i/Q t i) ∧
      limit i-ε < gain t i ∧ gain t i < limit i := by
  let t := 16+10*(limit i)^2/ε
  have h : 16 ≤ t := le_add_of_nonneg_right (by positivity)
  have u : 10*(limit i)^2/ε < t := lt_add_of_pos_left _ (by norm_num)
  have a : 10*(limit i)^2/t < ε := (div_lt_iff₀ (positive h).1).mpr
    (by rw [mul_comm ε t]; exact (div_lt_iff₀ he).mp u)
  exact ⟨t,h,attainable h i,(sub_lt_sub_left a _).trans (estimate h i).1,(estimate h i).2⟩

/-- No upper multiplier independent of the number of bands, even for two laws. -/
theorem unbounded (M : ℝ) :
    ∃ (i : ℕ) (t R : ℝ), 16 ≤ t ∧
      SP (lib t (i+1) t 1) 0 (size t (i+1)) (size t (i+1)) 0 t 1 ∧
      (∀ f q : ℝ, SP (lib t (i+1) t 1) 0 (size t (i+1)) (size t (i+1)) 0 f q →
        0 < f → 0 < q → ratio f q ≤ t) ∧
      (∃ (u v : Pt → ℝ) (es : List (Bond Pt)), (∀ e ∈ es, e.m ≠ C) ∧
        Device (lib t (i+1) t 1) (size t (i+1)) (O (size t (i+1))) (H (size t (i+1)))
          u v es (F t i) (Q t i)) ∧
      Achievable (lib t (i+1) t 1) (size t (i+1)) R ∧ M < R/t := by
  obtain ⟨i,hi⟩ := exists_nat_gt M
  obtain ⟨t,ht,h,g,_⟩ := near i (show (0:ℝ) < 1 by norm_num)
  refine ⟨i,t,_,ht,(optimalSP ht i).1,(optimalSP ht i).2,network ht i,h,?_⟩
  change M < gain t i
  unfold limit at g
  linarith only [hi,g,Nat.cast_nonneg (α := ℝ) i]

end
end Diode.Cascade

