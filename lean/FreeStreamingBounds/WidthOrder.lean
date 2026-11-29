import Mathlib

open MeasureTheory Set
namespace DistanceWidth
noncomputable section

theorem twoMoment_width {K : ℝ → ℝ} {m B : ℝ} (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hk : MonotoneOn K (Ici 0)) (hu : 0 < K m) :
    1 - (K (B*m) / B) / K m ≤ 1 - 1/B := by
  have hb : 0 < B := by linarith
  have hbm : m ≤ B*m := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) hm]
  have hh := hk hm (hm.trans hbm) hbm
  apply sub_le_sub_left
  apply (le_div_iff₀ hu).2
  apply (le_div_iff₀ hb).2
  calc 1/B * K m * B = K m := by field_simp
       _ ≤ K (B*m) := hh

theorem bounded_convex_antitone {F : ℝ → ℝ} {a C : ℝ}
    (hF : ConvexOn ℝ (Ici a) F) (hu : ∀ t ∈ Ici a, F t ≤ C) : AntitoneOn F (Ici a) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he|hlt
  · simp [he]
  by_contra! hincr
  let d := (F y-F x)/(y-x)
  have hd : 0 < d := div_pos (sub_pos.mpr hincr) (sub_pos.mpr hlt)
  have hcy := hu y hy
  let z := y + ((C-F y)+1)/d
  have hyz : y < z := by dsimp [z]; linarith [div_pos (by linarith : 0 < C-F y+1) hd]
  have hz : z ∈ Ici a := (show a ≤ y from hy).trans hyz.le
  have slope : d * (z-y) ≤ F z-F y := (le_div_iff₀ (sub_pos.mpr hyz)).1
    (hF.slope_mono_adjacent hx hz hlt hyz)
  have hev : d * (z-y) = C-F y+1 := by dsimp [z]; field_simp; ring
  linarith [hu z hz]

theorem momentMinimum_convex (allowed : ℝ → ℝ → Prop) (F : ℝ → ℝ) (a : ℝ)
    (att : ∀ t ∈ Ici a, allowed t (F t))
    (least : ∀ t ∈ Ici a, ∀ c, allowed t c → F t ≤ c)
    (mix : ∀ x y c d α β : ℝ, allowed x c → allowed y d →
      0 ≤ α → 0 ≤ β → α+β=1 → allowed (α*x+β*y) (α*c+β*d)) :
    ConvexOn ℝ (Ici a) F := by
  refine ⟨convex_Ici a, ?_⟩
  intro x hx y hy α β hα hβ hsum
  simp only [smul_eq_mul]
  have ht : a ≤ α*x+β*y := by
    calc a = α*a+β*a := by rw [← add_mul, hsum, one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
  exact least _ ht _ (mix _ _ _ _ _ _ (att x hx) (att y hy) hα hβ hsum)

/-- Enlarging the occupation cap in r/μ units nests allowed measures. -/
theorem density_cap_nested {a b y f : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : f ≤ 3*a^3*y^2) : f ≤ 3*b^3*y^2 := by
  have hc : a^3 ≤ b^3 := by gcongr
  exact hf.trans (by gcongr)

theorem nested_width {l₁ l₂ u₁ u₂ : ℝ} (hl : 0 ≤ l₂) (hl' : l₂ ≤ l₁)
    (hu : 0 < u₁) (hu' : u₁ ≤ u₂) : 1-l₁/u₁ ≤ 1-l₂/u₂ := by
  have h₁ : l₂/u₂ ≤ l₂/u₁ := div_le_div_of_nonneg_left hl hu hu'
  linarith [h₁.trans (div_le_div_of_nonneg_right hl' hu.le)]

theorem layer_scale {F s y : ℝ} (hF : 0 < F) :
    (F*y)*(Real.sqrt ((F*s)^2+(F*y)^2)-F*y) =
    F^2 * (y*(Real.sqrt (s^2+y^2)-y)) := by
  rw [show (F*s)^2+(F*y)^2 = F^2*(s^2+y^2) by ring,
    Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF.le]
  ring

theorem shell_primitive_derivative (s y : ℝ) (hs : 0 < s) :
    HasDerivAt (fun z : ℝ =>
      ((3*z^2-2*s^2) * (s^2+z^2) * Real.sqrt (s^2+z^2) - 3*z^5)/5)
      (3*y^3*(Real.sqrt (s^2+y^2)-y)) y := by
  have di := hasDerivAt_id y
  have dq : HasDerivAt (fun z : ℝ => s^2+z^2) (2*y) y := by
    convert (di.pow 2).const_add (s^2) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hpos : 0 < s^2+y^2 := by positivity
  have den : Real.sqrt (s^2+y^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have root := dq.sqrt hpos.ne'
  have head : HasDerivAt (fun z : ℝ => 3*z^2-2*s^2) (6*y) y := by
    convert ((di.pow 2).const_mul 3).sub_const (2*s^2) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  convert ((((head.mul dq).mul root).sub ((di.pow 5).const_mul 3)).div_const 5) using 1
  all_goals first | rfl | skip
  field_simp [den]
  try simp only [Pi.mul_apply, id_eq]
  ring_nf
  simp only [Real.sq_sqrt (show 0 ≤ y^2+s^2 by positivity)]
  ring

theorem filled_ball_minimizes {ν : Measure ℝ} {K f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hk : MonotoneOn K (Ici 0))
    (hf : ∀ᵐ x ∂ν, 0 ≤ x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (u : ℝ → ℝ) (hu : ∀ x, u x = if x ≤ R then 1 else 0)
    (iu : Integrable u ν) (iF : Integrable f ν)
    (iku : Integrable (fun x => K x*u x) ν) (ikf : Integrable (fun x => K x*f x) ν)
    (hmass : ∫ x, u x ∂ν = ∫ x, f x ∂ν) :
    ∫ x, K x * u x ∂ν ≤ ∫ x, K x * f x ∂ν := by
  have hp : ∀ᵐ x ∂ν, K x*u x - K R*u x ≤ K x*f x - K R*f x := by
    filter_upwards [hf] with x hx
    rw [hu x]
    by_cases h : x ≤ R
    · rw [if_pos h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hk hx.1 hR h)) (sub_nonneg.mpr hx.2.2)]
    · rw [if_neg h]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hk hR hx.1 (le_of_not_ge h))) hx.2.1]
  have h := integral_mono_ae (iku.sub (iu.const_mul (K R))) (ikf.sub (iF.const_mul (K R))) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub iku (iu.const_mul (K R)), integral_sub ikf (iF.const_mul (K R)),
      integral_const_mul, integral_const_mul, hmass] at h
  linarith

theorem region_bound {D : ℝ → ℝ → Prop} {v : ℝ → ℝ → ℝ}
    {x B x₀ B₀ cap : ℝ} (h : D x B) (hx : x ≤ x₀) (hb : B ≤ B₀)
    (expand : ∀ a b t, D a t → a ≤ b → D b t ∧ v a t ≤ v b t)
    (up : ∀ a t u, D a t → t ≤ u → D a u → v a t ≤ v a u)
    (corner : D x₀ B₀) (strict : v x₀ B₀ < cap) : v x B < cap := by
  obtain ⟨h',hv⟩ := expand _ _ _ h hx
  exact (hv.trans (up _ _ _ h' hb corner)).trans_lt strict

/-- Increasing the mass at fixed density decreases the filled-ball distance. -/
theorem ball_mass_decreases (K : ℝ → ℝ) (hc : Continuous K)
    (hk : StrictMonoOn K (Ici 0)) {c m₁ m₂ : ℝ} (h₀ : 0 < c)
    (hm : 0 < m₁) (hmm : m₁ < m₂) :
    (∫ y in (0:ℝ)..1, 3*y^2 * K ((c*m₂^(-(4/3:ℝ)))*y)) <
    (∫ y in (0:ℝ)..1, 3*y^2 * K ((c*m₁^(-(4/3:ℝ)))*y)) := by
  let r₁ := c*m₁^(-(4/3:ℝ))
  let r₂ := c*m₂^(-(4/3:ℝ))
  have hr₂ : 0 < r₂ := mul_pos h₀ (Real.rpow_pos_of_pos (hm.trans hmm) _)
  have hr : r₂ < r₁ := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hm hmm (by norm_num)) h₀
  change (∫ y in (0:ℝ)..1, 3*y^2*K (r₂*y)) < (∫ y in (0:ℝ)..1, 3*y^2*K (r₁*y))
  have hp : ∀ y : ℝ, 0 < y → 3*y^2*K (r₂*y) < 3*y^2*K (r₁*y) := by
    intro y hy
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact hk (mul_nonneg hr₂.le hy.le) (mul_nonneg (hr₂.trans hr).le hy.le)
      (mul_lt_mul_of_pos_right hr hy)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
  · fun_prop
  · fun_prop
  · intro z hz; exact (hp z hz.1).le
  · exact ⟨1, by simp, hp 1 one_pos⟩

end
end DistanceWidth
