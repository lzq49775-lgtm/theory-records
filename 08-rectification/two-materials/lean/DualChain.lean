import DualTree
import DualFar
namespace Diode.Dual
noncomputable section
open Filter Topology
variable {n i : ℕ} {t a b z U V : ℝ}

def offset (i : ℕ) (a : ℝ) : ℝ := if i=0 then 0 else a
def state (n i : ℕ) (a : ℝ) := M n i (offset i a)
def through (n : ℕ) (P : Pt) (b U : ℝ) : Tr :=
  fun φ => flow (O n) P b φ + flow (O n) (H n) U φ

theorem grow (s : Bool) (tt : t≤2) (hi : i ≤ n) (ht : 1<t) (ha : 0<a) (hu : a<1/8)
    (gain : 1 < t*(1-2*a)) (hb : 1-2*a ≤ b) :
    ∃ U V, (i:ℝ)*(1-a) ≤ U ∧ U ≤ i ∧ 0 ≤ V ∧ V ≤ i*a ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), Realizes n t z s (through n (state n i a) b U)
        (through n (state n i a) 1 V) := by
  induction i generalizing b with
  | zero =>
    have o : state n 0 a = O n := by simp [state,offset,M,O]
    rw [o]
    refine ⟨0,0,by simp,by simp,le_rfl,by simp,Eventually.of_forall (fun z => ?_)⟩
    exact ⟨[],by simp,fun φ => by simp [Bands.Table.form,through,flow],
      fun φ => by simp [Bands.Table.form,through,flow]⟩
  | succ i ih =>
    have k : i<n := hi
    obtain ⟨U,V,l,u,p,q,e⟩ := ih k.le (show 1-2*a≤1 by linarith)
    obtain ⟨F,E,pf,pe,ls,w⟩ := route (o:=s) k ht ha (by linarith)
    have aa : 0≤offset i a ∧ offset i a≤a := by
      unfold offset;split <;> constructor <;> linarith
    have g : 1 < t*(1-2*offset i a) := by
      linarith only [gain,mul_le_mul_of_nonneg_left aa.2 (zero_lt_one.trans ht).le]
    have head := entry (s:=s) k ht aa.1 (by linarith [aa.2]) g
    have sm : t*E < 2*a := by linarith only [mul_le_mul_of_nonneg_right tt pe.le,ls,pf]
    have supply := farLinks s (Nat.succ_pos i) hi ht ha (by linarith) pe
      (show t*E<b-F by linarith)
    have bypass := farLinks s (Nat.succ_pos i) hi ht ha (by linarith) pe
      (show t*E<1-F by linarith)
    refine ⟨U+(1-F),V+E,?_,?_,by linarith,?_,?_⟩
    · rw [Nat.cast_succ];linarith
    · rw [Nat.cast_succ];linarith
    · rw [Nat.cast_succ];linarith
    · have eq : state n (i+1) a = M n (i+1) a := by simp [state,offset]
      rw [eq]
      filter_upwards [e,head,w,supply,bypass] with z A B C D G
      apply ((((A.add B).add C).add D.1).add G.2).eqv <;>
        intro φ <;> unfold through splitAt flow state <;> ring

theorem close (tt : t≤2) (hn : 0<n) (ht : 1<t) (ha : 0<a) (hu : a<1/8)
    (gain : 1 < t*(1-2*a)) :
    ∃ z f r, Good t z ∧ Three.FiniteCore.Physical (tab n t z true) f r ∧
      L n - (2*n+2)*a ≤ f ∧ f < L n ∧ 1 ≤ r ∧ r ≤ 1+2*n*a := by
  obtain ⟨U,V,l,u,p,q,c⟩ := grow true tt (le_refl n) ht ha hu gain (le_refl (1-2*a))
  obtain ⟨U',V',l',u',p',q',c'⟩ := grow false tt (le_refl n) ht ha hu gain (le_refl (1-2*a))
  obtain ⟨z,g,e,e'⟩ := ((ev ht).and (c.and c')).exists
  have stateEq : state n n a = M n n a := by simp [state,offset,hn.ne']
  rw [stateEq] at e e'
  have a₁ : turn n (O n) = H n := by simp [turn,O,H]
  have b₁ : turn n (H n) = O n := by simp [turn,O,H]
  have w : Link n t z true (O n) (H n) (1-2*a+U+U') (1+V+V') := by
    apply ((e.add (e'.mirror g)).add (centerLink g n ha (by linarith))).eqv <;>
      intro φ <;> simp only [through,flow,Function.comp_apply,a₁,b₁] <;> ring
  have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (by linarith : 0≤1-a)
  refine ⟨z,1-2*a+U+U',1+V+V',g,finish (by linarith) (by linarith) w,?_,?_,?_,?_⟩ <;>
    first | linarith | unfold L;linarith
end
end Diode.Dual
