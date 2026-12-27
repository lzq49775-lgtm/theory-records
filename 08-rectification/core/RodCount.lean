import NetworkLimit

/-!
Rods in a series chain or a two-terminal series-parallel network.
The last parameter of the type constructor before the rod count
specifies whether parallel composition is allowed.
-/
namespace Diode.Bands
noncomputable section

variable {ι : Type} {K : ι → ℝ → ℝ} {v : ℝ → ℝ} {R x X y Y z f r L : ℝ}
variable {n p : ℕ} {par : Bool}

inductive Sized (K : ι → ℝ → ℝ) (par : Bool) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | rod (m : ι) (w : ℝ) (hw : 0 < w) (x X y Y : ℝ) :
      Sized K par 1 x X y Y (w*(K m X-K m x)) (w*(K m y-K m Y))
  | join {n p : ℕ} {x z X y t Y f r : ℝ} :
      Sized K par n x z y t f r → Sized K par p z X t Y f r →
      Sized K par (n+p) x X y Y f r
  | parallel {n p : ℕ} {x X y Y f r g s : ℝ} : par = true →
      Sized K par n x X y Y f r → Sized K par p x X y Y g s →
      Sized K par (n+p) x X y Y (f+g) (r+s)

theorem Sized.sp (h : Sized K par n x X y Y f r) : SP K x X y Y f r := by
  induction h with
  | rod m w hw a b c d => exact SP.link m w hw a b c d
  | join _ _ l u => exact .series l u
  | parallel _ _ _ l u => exact .parallel l u

theorem Sized.flip (h : Sized K par n x X y Y f r) : Sized K par n Y y X x r f := by
  induction h with
  | rod m w hw a b c d => exact .rod m w hw d c b a
  | join _ _ l u => rw [Nat.add_comm]; exact .join u l
  | parallel e _ _ l u => exact .parallel e l u

theorem Sized.chain (h : Sized K false n x X y Y f r) : SeriesOnly K x X y Y f r := by
  induction h with
  | rod m w hw a b c d => exact .link m w hw a b c d
  | join _ _ l u => exact .join l u
  | parallel e => cases e

theorem Sized.admitParallel (h : Sized K false n x X y Y f r) :
    Sized K true n x X y Y f r := by
  induction h with
  | rod m w hw a b c d => exact .rod m w hw a b c d
  | join _ _ l u => exact .join l u
  | parallel e => cases e

theorem _root_.Diode.SP.sized (h : SP K x X y Y f r) : ∃ n, Sized K true n x X y Y f r := by
  induction h with
  | link m w hw a b c d => exact ⟨1,.rod m w hw a b c d⟩
  | series _ _ l u =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := u
    exact ⟨i+j,.join hi hj⟩
  | parallel _ _ l u =>
    obtain ⟨i,hi⟩ := l
    obtain ⟨j,hj⟩ := u
    exact ⟨i+j,.parallel rfl hi hj⟩

def field (K : ι → ℝ → ℝ) (v : ℝ → ℝ) (R : ℝ) (m : ι) (x : ℝ) :=
  K m x + R*K m (v x)

inductive Trace (K : ι → ℝ → ℝ) (v : ℝ → ℝ) (R : ℝ) : ℕ → ℝ → ℝ → Prop
  | seg (m : ι) {x X : ℝ} : x < X → field K v R m x = field K v R m X →
      Trace K v R 1 x X
  | join {x z X : ℝ} {n p : ℕ} :
      Trace K v R n x z → Trace K v R p z X → Trace K v R (n+p) x X

theorem Trace.order (h : Trace K v R n x X) : x < X := by
  induction h with
  | seg _ u _ => exact u
  | join _ _ l r => exact l.trans r

theorem Trace.extendLeft (h : Trace K v R n x X) (o : z < x)
    (e : ∀ m, field K v R m z = field K v R m x) : Trace K v R n z X := by
  induction h with
  | seg m u b => exact .seg m (o.trans u) ((e m).trans b)
  | join _ h l _ => exact .join (l o e) h

theorem Trace.extendRight (h : Trace K v R n x X) (o : X < z)
    (e : ∀ m, field K v R m X = field K v R m z) : Trace K v R n x z := by
  induction h with
  | seg m u b => exact .seg m (u.trans o) (b.trans (e m))
  | join h _ _ r => exact .join h (r o e)

theorem Trace.realise (h : Trace K v R n x X) (hk : ∀ m, StrictMono (K m))
    (dec : ∀ a b, x ≤ a → a < b → b ≤ X → v b < v a) :
    Sized K false n x X (v x) (v X) R 1 := by
  induction h with
  | @seg m a b o e =>
    have t := sub_pos.mpr (hk m (dec _ _ le_rfl o le_rfl))
    have k : K m b-K m a=R*(K m (v a)-K m (v b)) := by
      unfold field at e; linarith only [e]
    have q := Sized.rod (K := K) (par := false) m _ (one_div_pos.mpr t) a b (v a) (v b)
    rw [k,one_div_mul_cancel t.ne',mul_left_comm,one_div_mul_cancel t.ne',mul_one] at q
    exact q
  | join a b l r =>
    exact .join (l (fun x y u o t => dec _ _ u o (t.trans b.order.le)))
      (r (fun x y u o t => dec _ _ (a.order.le.trans u) o t))

/-- Saturation of a comparison curve forces an entire optimal branch.
At a parallel split both branches saturate, so one can be discarded. -/
theorem Sized.tight (h : Sized K par n x X y Y f r) (hk : ∀ m, StrictMono (K m))
    (hR : 0 < R) (wall : ∀ m a b, 0 ≤ a → a ≤ b → b ≤ L →
      field K v R m b ≤ field K v R m a)
    (hx : 0 ≤ x) (o : x < X) (hX : X ≤ L) (hy : v x ≤ y) (hY : Y ≤ v X)
    (eq : f = R*r) :
    y = v x ∧ Y = v X ∧ ∃ q, q ≤ n ∧ Trace K v R q x X := by
  induction h with
  | rod m w hw a b c d =>
    have e := wall m a b hx o.le hX
    unfold field at e
    have s : K m b-K m a = R*(K m c-K m d) := by
      apply mul_left_cancel₀ hw.ne'
      rw [eq];ring
    have u := mul_le_mul_of_nonneg_left ((hk m).monotone hy) hR.le
    have t := mul_le_mul_of_nonneg_left ((hk m).monotone hY) hR.le
    have one : c = v a := by
      apply (hk m).injective
      apply mul_left_cancel₀ hR.ne'
      linarith only [s,e,u,t]
    have two : d = v b := by
      apply (hk m).injective
      apply mul_left_cancel₀ hR.ne'
      linarith only [s,e,u,t]
    refine ⟨one,two,1,le_rfl,.seg m o ?_⟩
    unfold field;linarith only [s,e,u,t]
  | @join i j a z b c t d f r left right l u =>
    have hf : 0 < f := by
      rcases (SP.series left.sp right.sp).sign hk with ⟨_,p⟩|⟨p,_⟩|⟨p,_⟩ <;> linarith
    have az : a < z := by
      rcases left.sp.sign hk with ⟨p,_⟩|⟨_,p⟩|⟨_,p⟩ <;> linarith
    have zb : z < b := by
      rcases right.sp.sign hk with ⟨p,_⟩|⟨_,p⟩|⟨_,p⟩ <;> linarith
    have hz : t = v z := by
      rcases le_total t (v z) with e|e
      · exact (l hx az (zb.le.trans hX) hy e eq).2.1
      · exact (u (hx.trans az.le) zb hX e hY eq).1
    obtain ⟨ec,_,p,hp,h⟩ := l hx az (zb.le.trans hX) hy hz.le eq
    obtain ⟨_,ed,q,hq,k⟩ := u (hx.trans az.le) zb hX hz.ge hY eq
    exact ⟨ec,ed,p+q,Nat.add_le_add hp hq,.join h k⟩
  | @parallel i j a b c d f r g s _ left right l _ =>
    have bound := fun {F Q : ℝ} (net : SP K a b c d F Q) =>
      net.localCompare hk hR v wall hx hX o.le hy hY
    have h1 : f = R*r := by linarith only [bound left.sp,bound right.sp,eq]
    obtain ⟨ec,ed,p,hp,h⟩ := l hx o hX hy hY h1
    exact ⟨ec,ed,p,by omega,h⟩

end
end Diode.Bands

