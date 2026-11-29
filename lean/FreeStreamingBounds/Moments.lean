import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic

open MeasureTheory Filter Set
namespace DistanceMoments

private theorem strict_support {f : ℝ → ℝ} (hc : StrictConvexOn ℝ (Ioi 0) f)
    {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, ∀ x : ℝ, 0 < x → x ≠ t → f t + d * (x-t) < f x := by
  have hi : t ∈ interior (Ioi (0:ℝ)) := by simpa using ht
  refine ⟨derivWithin f (Ioi t) t, ?_⟩
  intro x hx hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := (hc.slope_lt_leftDeriv hx ht h
      (hc.convexOn.differentiableWithinAt_Iio_of_mem_interior hi)).trans_le
        (hc.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field] at hs
    have := (div_lt_iff₀ (sub_pos.mpr h)).mp hs
    linarith
  · have hs := hc.rightDeriv_lt_slope ht hx h
      (hc.convexOn.differentiableWithinAt_Ioi_of_mem_interior hi)
    rw [slope_def_field] at hs
    have := (lt_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith

theorem lower_and_contact (P : Measure ℝ) [IsProbabilityMeasure P]
    (K : ℝ → ℝ) (μ B : ℝ) (hμ : 0 < μ) (hB : 1 ≤ B)
    (hp : ∀ᵐ x ∂P, 0 ≤ x)
    (h₁ : Integrable (fun x : ℝ => x) P) (h₂ : Integrable (fun x : ℝ => x^2) P)
    (hK : Integrable K P) (mean : ∫ x, x ∂P = μ)
    (second : ∫ x, x^2 ∂P = B*μ^2) (zero : K 0 = 0)
    (hc : StrictConvexOn ℝ (Ioi 0) (fun x => K x / x)) :
    K (B*μ) / B ≤ ∫ x, K x ∂P ∧
    ((∫ x, K x ∂P) = K (B*μ) / B ↔ ∀ᵐ x ∂P, x = 0 ∨ x = B*μ) := by
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let t := B*μ
  have ht : 0 < t := mul_pos hB' hμ
  obtain ⟨d, hd⟩ := strict_support hc ht
  let c := K t / t - d*t
  let Q := fun x : ℝ => c*x + d*x^2
  have hQ : Integrable Q P := (h₁.const_mul c).add (h₂.const_mul d)
  have intQ : ∫ x, Q x ∂P = K t / B := by
    dsimp only [Q]
    rw [integral_add (h₁.const_mul c) (h₂.const_mul d), integral_const_mul,
      integral_const_mul, mean, second]
    dsimp [c,t]
    field_simp
    ring
  have at_zero : Q 0 = K 0 := by simp [Q,zero]
  have at_t : Q t = K t := by
    dsimp [Q,c]
    field_simp [ht.ne']
    ring
  have strict : ∀ x, 0 < x → x ≠ t → Q x < K x := by
    intro x hx hxt
    have hh := (lt_div_iff₀ hx).mp (hd x hx hxt)
    dsimp [Q,c]
    linarith
  have leQ : Q ≤ᵐ[P] K := by
    filter_upwards [hp] with x hx
    rcases eq_or_lt_of_le hx with h | h
    · simpa [←h] using at_zero.le
    by_cases e : x=t
    · simpa [e] using at_t.le
    exact (strict x h e).le
  change K t / B ≤ ∫ x, K x ∂P ∧ _
  constructor
  · rw [←intQ]; exact integral_mono_ae hQ hK leQ
  constructor
  · intro heq
    have h := (integral_eq_iff_of_ae_le hQ hK leQ).mp (intQ.trans heq.symm)
    filter_upwards [hp,h] with x hx eq
    by_contra! hh
    exact (strict x (lt_of_le_of_ne hx hh.1.symm) hh.2).ne eq
  · intro heq
    have h : Q =ᵐ[P] K := by
      filter_upwards [heq] with x hx
      rcases hx with rfl | rfl
      · exact at_zero
      · exact at_t
    exact (integral_congr_ae h).symm.trans intQ

theorem upper_and_strict (P : Measure ℝ) [IsProbabilityMeasure P]
    (K : ℝ → ℝ) (μ B : ℝ) (hμ : 0 < μ) (hp : ∀ᵐ x ∂P, 0 ≤ x)
    (h₁ : Integrable (fun x : ℝ => x) P) (hK : Integrable K P)
    (mean : ∫ x, x ∂P = μ) (second : ∫ x, x^2 ∂P = B*μ^2)
    (hc : StrictConcaveOn ℝ (Ici 0) K) (hcont : ContinuousOn K (Ici 0)) :
    (∫ x, K x ∂P) ≤ K μ ∧ (1 < B → (∫ x, K x ∂P) < K μ) := by
  have hu := hc.concaveOn.le_map_integral (f := fun x : ℝ => x)
    hcont isClosed_Ici hp h₁ hK
  rw [mean] at hu
  refine ⟨hu, ?_⟩
  intro hB
  have hs := hc.ae_eq_const_or_lt_map_average (f := fun x : ℝ => x)
    hcont isClosed_Ici hp h₁ hK
  simp only [average_eq_integral, mean] at hs
  rcases hs with heq | hlt
  · have hc₂ : (fun x : ℝ => x^2) =ᵐ[P] (fun _ => μ^2) := by
      filter_upwards [heq] with x hx using congrArg (fun y : ℝ => y^2) hx
    have hm := integral_congr_ae hc₂
    rw [second] at hm
    simp at hm
    nlinarith [mul_pos (sub_pos.mpr hB) (sq_pos_of_pos hμ)]
  · exact hlt

end DistanceMoments
