import PulseThermal.FreeAffine

/-! Separation of the attainable differences of two noisy measurements
and one target. Noise boxes are carried through both scalar lifts. -/
noncomputable section
open Set
namespace PulseThermal.Free

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Point.rev (t : Point) : Point := ⟨-t.x,-t.y,-t.z⟩

def Point.mix (w : ℝ) (s t : Point) : Point :=
  ⟨blend w s.x t.x,blend w s.y t.y,blend w s.z t.z⟩

theorem lift_one (S : Set Point) (X Y : Point → ℝ) (B : ℝ)
    (sym : ∀ t ∈ S, t.rev ∈ S ∧ X t.rev = -X t)
    (mixing : ∀ s ∈ S, ∀ t ∈ S, ∀ w ∈ UnitSeg,
      Point.mix w s t ∈ S ∧ X (Point.mix w s t) = blend w (X s) (X t) ∧
      Y (Point.mix w s t) = blend w (Y s) (Y t))
    (hz : ∀ t ∈ S, X t = 0 → Y t ≤ B) :
    ∃ b, ∀ t ∈ S, Y t ≤ B+b*X t := by
  by_cases h : ∃ j ∈ S, 0 < X j
  · have h' : ∃ i ∈ S, X i < 0 := by
      obtain ⟨j,hj,hx⟩ := h
      exact ⟨j.rev,(sym j hj).1,(sym j hj).2.trans_lt (neg_neg_of_pos hx)⟩
    have hu : ∀ s ∈ S, ∀ t ∈ S, ∀ w ∈ UnitSeg, blend w (X s) (X t) = 0 →
        blend w (Y s) (Y t) ≤ B := by
      intro s hs t ht w hw he
      obtain ⟨hm,hx,hy⟩ := mixing s hs t ht w hw
      exact hy.ge.trans (hz _ hm (hx.trans he))
    simpa only [sub_zero] using support_line S X Y 0 B h' h hu
  refine ⟨0,?_⟩
  intro t ht
  have he : X t = 0 := by
    rcases lt_trichotomy (X t) 0 with hl|he|hr
    · exact (h ⟨_,(sym t ht).1,(neg_pos.mpr hl).trans_eq (sym t ht).2.symm⟩).elim
    · exact he
    · exact (h ⟨t,ht,hr⟩).elim
  simpa only [zero_mul,add_zero] using hz _ ht he

theorem lift_two (S : Set Point) (B : ℝ)
    (sym : ∀ t ∈ S, t.rev ∈ S)
    (mixing : ∀ s ∈ S, ∀ t ∈ S, ∀ w ∈ UnitSeg, Point.mix w s t ∈ S)
    (hz : ∀ t ∈ S, t.x = 0 → t.y = 0 → t.z ≤ B) :
    ∃ b c, ∀ t ∈ S, t.z ≤ B+b*t.x+c*t.y := by
  obtain ⟨c,hc⟩ := lift_one {t ∈ S | t.x = 0} Point.y Point.z B
    (fun t ht => ⟨⟨sym t ht.1,by simp [Point.rev,ht.2]⟩,rfl⟩)
    (fun s hs t ht w hw =>
      ⟨⟨mixing s hs.1 t ht.1 w hw,by simp [Point.mix,hs.2,ht.2,blend]⟩,rfl,rfl⟩)
    (fun t ht => hz t ht.1 ht.2)
  obtain ⟨b,hb⟩ := lift_one S Point.x (fun t => t.z-c*t.y) B
    (fun t ht => ⟨sym t ht,rfl⟩)
    (fun s hs t ht w hw => ⟨mixing s hs t ht w hw,rfl,by dsimp [Point.mix,blend]; ring⟩)
    (fun t ht hx => sub_le_iff_le_add.mpr (hc t ⟨ht,hx⟩))
  exact ⟨b,c,fun t ht => sub_le_iff_le_add.mp (hb t ht)⟩

def orbit (d u v e : ℝ) : Set Point :=
  {t | ∃ μ ν : Law, μ.Physical ∧ ν.Physical ∧
    |t.x-(μ.moment u-ν.moment u)| ≤ 2*e ∧ |t.y-(μ.moment v-ν.moment v)| ≤ 2*e ∧
    t.z = μ.peak d-ν.peak d}

variable {d u v e w r : ℝ} {s t : Point}

theorem orbit_rev (h : t ∈ orbit d u v e) : t.rev ∈ orbit d u v e := by
  obtain ⟨μ,ν,hm,hn,hx,hy,hz⟩ := h
  have rev {x a b : ℝ} (h : |x-(a-b)| ≤ 2*e) : |-x-(b-a)| ≤ 2*e := by
    rwa [show -x-(b-a) = -(x-(a-b)) by ring,abs_neg]
  exact ⟨ν,μ,hn,hm,rev hx,rev hy,by simp [Point.rev,hz]⟩

theorem orbit_mix (hs : s ∈ orbit d u v e) (ht : t ∈ orbit d u v e) (hw : w ∈ UnitSeg) :
    Point.mix w s t ∈ orbit d u v e := by
  obtain ⟨μ,ν,hm,hn,hx,hy,hz⟩ := hs
  obtain ⟨ρ,σ,hp,hq,gx,gy,gz⟩ := ht
  have dist {x y k : ℝ} (h : |x-(μ.moment k-ν.moment k)| ≤ 2*e)
      (g : |y-(ρ.moment k-σ.moment k)| ≤ 2*e) :
      |blend w x y - ((μ.mix ρ hw).moment k-(ν.mix σ hw).moment k)| ≤ 2*e := by
    simp only [Law.moment,Law.mix_avg,blend] at h g ⊢
    rcases abs_le.mp h with ⟨h1,h2⟩
    rcases abs_le.mp g with ⟨g1,g2⟩
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2),
        mul_le_mul_of_nonneg_left g1 hw.1]
    · linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hw.2),
        mul_le_mul_of_nonneg_left g2 hw.1]
  refine ⟨_,_,Law.mix_physical hm hp hw,Law.mix_physical hn hq hw,dist hx gx,dist hy gy,?_⟩
  simp only [Point.mix,hz,gz,Law.peak,Law.mix_avg,blend]
  ring

def noisy (d u v e r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ → ℝ, ∀ μ : Law, μ.Physical → ∀ x y : ℝ,
    |x-μ.moment u| ≤ e → |y-μ.moment v| ≤ e → |μ.peak d-f x y| ≤ r

theorem noisy.support (h : noisy d u v e r) :
    ∃ b c, ∀ t ∈ orbit d u v e, t.z ≤ 2*r+b*t.x+c*t.y := by
  obtain ⟨f,hf⟩ := h
  apply lift_two _ _ (fun _ ht => orbit_rev ht) (fun _ hs _ ht _ hw => orbit_mix hs ht hw)
  rintro t ⟨μ,ν,hm,hn,hx,hy,hz⟩ h1 h2
  rw [h1,zero_sub,abs_neg] at hx
  rw [h2,zero_sub,abs_neg] at hy
  have mid {a b : ℝ} (h : |a-b| ≤ 2*e) :
      |(a+b)/2-a| ≤ e ∧ |(a+b)/2-b| ≤ e := by
    rcases abs_le.mp h with ⟨hl,hr⟩
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hl,hr]
  have hμ := hf μ hm _ _ (mid hx).1 (mid hy).1
  have hν := hf ν hn _ _ (mid hx).2 (mid hy).2
  linarith only [hz,(abs_le.mp hμ).2,(abs_le.mp hν).1]

end PulseThermal.Free
