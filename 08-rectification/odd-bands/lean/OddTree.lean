import OddFar
/- The branching invariant, Shares and decay are from v1.1.0 ThreeTree.
   New endpoint actions keep the two collectors separate until both trees
   and external supplies can use the same third row. -/
namespace Diode.Odd
noncomputable section
open Filter Topology
variable {n i : ℕ} {t z f r b a p q : ℝ}
def Bx (n i : ℕ) (b f r : ℝ) := X n i (b*f) (b*r)

theorem child (hi : i<n) (w : Three.Branch b f r)
    (P : 0<p) (Q : 0<q) (h : p<t*q) (k : q<t*p) :
    ∃ c, Three.Branch c (p*f) (q*r) ∧
      ∀ z, Good t z → Link n t z (Bx n i b f r) (Bx n i c (p*f) (q*r)) (p*f) (q*r) := by
  have hb := w.scale
  have hf := w.posF
  have hr := w.posR
  have pc : ∀ᶠ c in 𝓝[>] (0:ℝ), c*p < b :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using hb)
  have qc : ∀ᶠ c in 𝓝[>] (0:ℝ), c*q < b :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using hb)
  have lo : ∀ᶠ c in 𝓝[>] (0:ℝ), (b-c*p)*q < t*p*(b-c*q) :=
    Three.near (by fun_prop) (by fun_prop) (by linarith only [mul_lt_mul_of_pos_right k hb])
  have up : ∀ᶠ c in 𝓝[>] (0:ℝ), p*(b-c*q) < t*q*(b-c*p) :=
    Three.near (by fun_prop) (by fun_prop) (by linarith only [mul_lt_mul_of_pos_right h hb])
  obtain ⟨c,hc,u,v,l,s⟩ := (Three.eventual_pos.and (pc.and (qc.and (lo.and up)))).exists
  have x : c*(p*f)<b*f := by rw [← mul_assoc];exact mul_lt_mul_of_pos_right u hf
  have y : c*(q*r)<b*r := by rw [← mul_assoc];exact mul_lt_mul_of_pos_right v hr
  refine ⟨c,⟨hc,mul_pos P hf,mul_pos Q hr,x.le.trans w.topF,y.le.trans w.topR⟩,?_⟩
  intro z g
  apply pair hi g w.topF w.topR (by positivity) (by positivity) x y (mul_pos Q hr)
  · linarith only [mul_lt_mul_of_pos_right l (mul_pos hf hr)]
  · linarith only [mul_lt_mul_of_pos_right s (mul_pos hf hr)]

def splitAt (n i : ℕ) (a : ℝ) (P : Pt) (f F : ℝ) : Tr :=
  fun φ => flow P (M n (i+1) a) F φ + flow P (J (i+1)) (f-F) φ

theorem tree (hi : i<n) (ht : 1<t) (ha : 0<a) (hu : a<1/2)
    (s : Three.Shares t p q) (d : ℕ) (w : Three.Branch b f r) :
    ∃ F R, 0 ≤ F ∧ F ≤ f ∧ 0 ≤ R ∧ R ≤ r ∧ (R=r → F=f) ∧
      F+(r-R) ≤ Three.decay p q ^ d * Real.sqrt (f*r) ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), Realizes n t z (splitAt n i a (Bx n i b f r) f F)
        (splitAt n i a (Bx n i b f r) r R) := by
  have hf := w.posF
  have hr := w.posR
  induction d generalizing b f r with
  | zero =>
    have sq := Real.sq_sqrt (mul_pos hf hr).le
    have nn := Real.sqrt_nonneg (f*r)
    have h := exitLink hi ht (mul_pos w.scale hf) w.topF (mul_pos w.scale hr) w.topR hf hr
      (by ring)
    have le := ext (show i+1 ≤ n from hi)
    rcases le_or_gt r f with k|k
    · refine ⟨0,0,le_rfl,hf.le,le_rfl,hr.le,fun e => (hr.ne e).elim,?_,?_⟩
      · simp only [pow_zero,one_mul,sub_zero,zero_add]
        nlinarith only [nn,sq,mul_le_mul_of_nonneg_right k hr.le]
      · have l : ((i+1:ℕ):ℝ) ≤ L n-((i+1:ℕ):ℝ) := by linarith
        filter_upwards [h _ (boxJ hi) le_rfl l le_rfl l] with z e
        apply Realizes.eqv e <;> intro φ <;> simp [flow,splitAt,Bx]
    · refine ⟨f,r,hf.le,le_rfl,hr.le,le_rfl,fun _ => rfl,?_,?_⟩
      · simp only [pow_zero,one_mul,sub_self,add_zero]
        nlinarith only [nn,sq,mul_le_mul_of_nonneg_left k.le hf.le]
      · have e := h _ (boxM hi ha.le (by linarith))
          (by dsimp only [M];linarith) (by dsimp only [M];linarith)
          (by dsimp only [M];linarith) le_rfl
        filter_upwards [e] with z l
        apply Realizes.eqv l <;> intro φ <;> simp [flow,splitAt,Bx]
  | succ d ih =>
    have pp := s.posP
    have pq := s.posQ
    have o : q<t*p := s.diff.trans (by simpa using mul_lt_mul_of_pos_right ht pp)
    obtain ⟨c,wc,lc⟩ := child hi w pp pq s.room o
    obtain ⟨e,we,le⟩ := child hi w pq pp o s.room
    obtain ⟨F,R,fl,fu,rl,ru,fe,b₁,h₁⟩ := ih wc wc.posF wc.posR
    obtain ⟨G,S,gl,gu,sl,su,ge,b₂,h₂⟩ := ih we we.posF we.posR
    have xf : p*f+q*f=f := by rw [← add_mul,s.sum,one_mul]
    have yr : q*r+p*r=r := by rw [← add_mul,add_comm q,s.sum,one_mul]
    refine ⟨F+G,R+S,add_nonneg fl gl,(add_le_add fu gu).trans_eq xf,
      add_nonneg rl sl,(add_le_add ru su).trans_eq yr,?_,?_,?_⟩
    · intro k
      rw [fe (by linarith only [k,yr,ru,su]),ge (by linarith only [k,yr,ru,su]),xf]
    · rw [show p*f*(q*r)=p*q*(f*r) by ring,Real.sqrt_mul (mul_pos pp pq).le] at b₁
      rw [show q*f*(p*r)=p*q*(f*r) by ring,Real.sqrt_mul (mul_pos pp pq).le] at b₂
      rw [pow_succ];unfold Three.decay at *
      linarith only [b₁,b₂,yr]
    · filter_upwards [h₁,h₂,ev ht] with z a₁ a₂ g
      apply ((Realizes.add (lc z g) a₁).add (Realizes.add (le z g) a₂)).eqv
      · intro φ;unfold splitAt flow
        linarith only [congrArg (fun y => y*(φ (J (i+1))-φ (Bx n i b f r))) xf]
      · intro φ;unfold splitAt flow
        linarith only [congrArg (fun y => y*(φ (J (i+1))-φ (Bx n i b f r))) yr]

theorem route (hi : i<n) (ht : 1<t) (ha : 0<a) (hu : a<1/2) :
    ∃ F E, 0 ≤ F ∧ 0 < E ∧ F+E<a ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), Realizes n t z (splitAt n i a (X n i (1/2) (1/2)) 1 F)
        (splitAt n i a (X n i (1/2) (1/2)) 1 (1-E)) := by
  obtain ⟨p,q,s⟩ := Three.shares_exist ht
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one ha s.contraction
  have root : Three.Branch (1/2) 1 1 := by constructor <;> norm_num
  obtain ⟨F,R,hf,_,_,hr,e,l,w⟩ := tree hi ht ha hu s d root
  simp only [one_mul,Real.sqrt_one,mul_one,Bx] at l w
  have k := l.trans_lt hd
  refine ⟨F,1-R,hf,?_,k,by rwa [sub_sub_cancel]⟩
  rcases hr.eq_or_lt with r|r
  · have u := e r;linarith
  exact sub_pos.mpr r
end
end Diode.Odd
