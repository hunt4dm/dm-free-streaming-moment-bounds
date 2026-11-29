import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DistanceLayers

noncomputable def layer (s y : ℝ) : ℝ := y * (Real.sqrt (s ^ 2 + y ^ 2) - y)

private theorem root_ge {s y : ℝ} (hy : 0 ≤ y) : y ≤ Real.sqrt (s^2 + y^2) := by
  apply (Real.le_sqrt hy (by positivity)).2
  nlinarith [sq_nonneg s]

theorem layer_nonneg {s y : ℝ} (hy : 0 ≤ y) : 0 ≤ layer s y :=
  mul_nonneg hy (sub_nonneg.mpr (root_ge hy))

theorem layer_small_upper (s y : ℝ) : layer s y ≤ s^2 / 2 := by
  unfold layer
  have hr := Real.sq_sqrt (show 0 ≤ s^2 + y^2 by positivity)
  nlinarith [sq_nonneg (Real.sqrt (s^2 + y^2) - y)]

theorem layer_small_lower {s y : ℝ} (hy : 0 < y) :
    s^2 / 2 - s^4 / 8 * (y^2)⁻¹ ≤ layer s y := by
  let r := Real.sqrt (s^2+y^2)
  have hr : r^2 = s^2 + y^2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ r - y := sub_nonneg.mpr (root_ge hy.le)
  have h : 2*y*(r-y) ≤ s^2 := by nlinarith [sq_nonneg (r-y)]
  have hsq := mul_self_le_mul_self (show 0 ≤ 2*y*(r-y) by positivity) h
  change s^2/2 - s^4/8 * (y^2)⁻¹ ≤ y*(r-y)
  field_simp [hy.ne']
  nlinarith [show r^2*y^2 = (s^2+y^2)*y^2 by rw [hr]]

theorem layer_large_bounds {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    s*y - y^2 ≤ layer s y ∧ layer s y ≤ s*y := by
  have hl : s ≤ Real.sqrt (s^2 + y^2) := (Real.le_sqrt hs (by positivity)).2 (by nlinarith [sq_nonneg y])
  have hu : Real.sqrt (s^2 + y^2) ≤ s+y := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [mul_nonneg hs hy]⟩
  unfold layer
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl hy, mul_le_mul_of_nonneg_right hu hy]

noncomputable def distanceLayer (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ y, layer s y ∂μ

theorem layer_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, 0 ≤ y) (s : ℝ) : Integrable (layer s) μ := by
  apply (integrable_const (s^2/2 : ℝ)).mono'
  · unfold layer
    fun_prop
  · filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (layer_nonneg hy)]
    exact layer_small_upper s y

theorem mean_small_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, 0 < y) (hi : Integrable (fun y : ℝ => (y^2)⁻¹) μ)
    (s : ℝ) :
    s^2/2 - s^4/8 * (∫ y, (y^2)⁻¹ ∂μ) ≤ distanceLayer μ s ∧
      distanceLayer μ s ≤ s^2/2 := by
  have hl := layer_integrable μ (hsupp.mono fun _ h => h.le) s
  constructor
  · have h := integral_mono_ae ((integrable_const (s^2/2 : ℝ)).sub (hi.const_mul (s^4/8))) hl
      (hsupp.mono fun y hy => layer_small_lower (s := s) hy)
    simpa [distanceLayer, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul] using h
  · have h := integral_mono_ae hl (integrable_const (s^2/2 : ℝ))
      (ae_of_all μ (fun y => layer_small_upper s y))
    simpa [distanceLayer] using h

theorem mean_large_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, 0 ≤ y) (h1 : Integrable (fun y : ℝ => y) μ)
    (h2 : Integrable (fun y : ℝ => y^2) μ) {s : ℝ} (hs : 0 ≤ s) :
    s*(∫ y, y ∂μ) - (∫ y, y^2 ∂μ) ≤ distanceLayer μ s ∧
      distanceLayer μ s ≤ s*(∫ y, y ∂μ) := by
  have hl := layer_integrable μ hsupp s
  have hm : (∫ y, s*y ∂μ) = s*(∫ y, y ∂μ) := integral_const_mul s (fun y : ℝ => y)
  constructor
  · have h := integral_mono_ae ((h1.const_mul s).sub h2) hl
      (hsupp.mono fun y hy => (layer_large_bounds hs hy).1)
    simpa [distanceLayer, integral_sub (h1.const_mul s) h2, hm] using h
  · have h := integral_mono_ae hl (h1.const_mul s)
      (hsupp.mono fun y hy => (layer_large_bounds hs hy).2)
    simpa [distanceLayer, hm] using h

/-- The cap may be larger than the attained upper value. No restriction on ε is needed. -/
theorem width_from_common_cap {L U C ε : ℝ} (hL : 0 ≤ L) (hU : 0 < U)
    (hcap : U ≤ C) (hfloor : (1-ε)*C ≤ L) : (U-L)/U ≤ ε := by
  apply (div_le_iff₀ hU).2
  by_cases h : 0 ≤ 1-ε
  · nlinarith [mul_le_mul_of_nonneg_left hcap h]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hU.le]

theorem lower_normalized_width {L U ε : ℝ} (hL : 0 < L) (hU : 0 < U)
    (he : ε < 1) (h : (U-L)/U ≤ ε) : (U-L)/L ≤ ε/(1-ε) := by
  rw [div_le_div_iff₀ hL (sub_pos.mpr he)]
  have := (div_le_iff₀ hU).mp h
  nlinarith

/-- A common upper-normalized width bound on every layer bounds any positive mixture. -/
theorem mixture_envelope {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {l u : α → ℝ} (hl : Integrable l ν) (hu : Integrable u ν)
    {ε : ℝ} (hb : ∀ᵐ t ∂ν, (1-ε)*u t ≤ l t) (hU : 0 < ∫ t, u t ∂ν) :
    ((∫ t, u t ∂ν) - ∫ t, l t ∂ν)/(∫ t, u t ∂ν) ≤ ε := by
  have h := integral_mono_ae (hu.const_mul (1-ε)) hl hb
  rw [integral_const_mul] at h
  rw [div_le_iff₀ hU]
  linarith

/-- Ratio form for comparison with a supremum, including an essential supremum majorant. -/
theorem mixture_envelope_of_width {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {l u : α → ℝ} (hl : Integrable l ν) (hu : Integrable u ν)
    {ε : ℝ} (hp : ∀ᵐ t ∂ν, 0 < u t) (hb : ∀ᵐ t ∂ν, (u t-l t)/u t ≤ ε)
    (hU : 0 < ∫ t, u t ∂ν) :
    ((∫ t, u t ∂ν) - ∫ t, l t ∂ν)/(∫ t, u t ∂ν) ≤ ε := by
  apply mixture_envelope ν hl hu _ hU
  filter_upwards [hp, hb] with t ht he
  have := (div_le_iff₀ ht).mp he
  linarith

theorem distanceLayer_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ y ∂μ, 0 < y) {s : ℝ} (hs : 0 < s) : 0 < distanceLayer μ s := by
  have hn : ∀ᵐ y ∂μ, 0 ≤ layer s y := hsupp.mono fun y hy => layer_nonneg hy.le
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    (layer_integrable μ (hsupp.mono fun _ h => h.le) s)).mp h.symm
  obtain ⟨y, hy, he⟩ := (hsupp.and hz).exists
  have hr : y < Real.sqrt (s^2+y^2) := (Real.lt_sqrt hy.le).2 (by nlinarith [sq_pos_of_pos hs])
  exact (mul_pos hy (sub_pos.mpr hr)).ne' he

theorem width_two_tails (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ y ∂P, 0 < y) (hQ : ∀ᵐ y ∂Q, 0 < y)
    {s m B : ℝ} (hs : 0 < s) (hm : 0 < m)
    (p1 : Integrable (fun y : ℝ => y) P) (q1 : Integrable (fun y : ℝ => y) Q)
    (p2 : Integrable (fun y : ℝ => y^2) P) (pi : Integrable (fun y : ℝ => (y^2)⁻¹) P)
    (mP : (∫ y, y ∂P) = m) (mQ : (∫ y, y ∂Q) = m)
    (bP : (∫ y, y^2 ∂P) ≤ B*m^2) (iP : (∫ y, (y^2)⁻¹ ∂P) ≤ 3) :
    (distanceLayer Q s - distanceLayer P s) / distanceLayer Q s ≤
      min (3*s^2/4) (B*m/s) := by
  have hL := (distanceLayer_pos P hP hs).le
  have hU := distanceLayer_pos Q hQ hs
  have liQ := layer_integrable Q (hQ.mono fun _ h => h.le) s
  apply le_min
  · apply width_from_common_cap hL hU (C := s^2/2)
    · have := integral_mono_ae liQ (integrable_const (s^2/2 : ℝ))
          (ae_of_all Q fun y => layer_small_upper s y)
      simpa [distanceLayer] using this
    · have lo := (mean_small_bounds P hP pi s).1
      nlinarith [mul_le_mul_of_nonneg_left iP (show 0 ≤ s^4/8 by positivity)]
  · apply width_from_common_cap hL hU (C := s*m)
    · have h := integral_mono_ae liQ (q1.const_mul s)
          (hQ.mono fun y hy => (layer_large_bounds hs.le hy.le).2)
      change distanceLayer Q s ≤ ∫ y, s*y ∂Q at h
      rwa [integral_const_mul s (fun y : ℝ => y), mQ] at h
    · have lo := (mean_large_bounds P (hP.mono fun _ h => h.le) p1 p2 hs.le).1
      rw [mP] at lo
      have he : (1-B*m/s)*(s*m) = s*m - B*m^2 := by field_simp
      rw [he]
      linarith

/-- `dy` on the positive ray. Removing zero changes no Lebesgue integrals. -/
noncomputable abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

noncomputable def occupationLaw (f : ℝ → ℝ) : Measure ℝ :=
  ray.withDensity (fun y => ENNReal.ofReal (3*y^2*f y))

private noncomputable def correction : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun y => 3*(1-y^2))

private theorem correction_integrable : Integrable correction ray := by
  have h : IntegrableOn (fun y : ℝ => 3*(1-y^2)) (Ioc 0 1) :=
    (show Continuous (fun y : ℝ => 3*(1-y^2)) by fun_prop).integrableOn_Ioc
  exact ((integrable_indicator_iff measurableSet_Ioc).2 h).restrict

private theorem integral_correction : (∫ y, correction y ∂ray) = 2 := by
  change (∫ y in Ioi (0 : ℝ), (Ioc 0 1).indicator (fun t : ℝ => 3*(1-t^2)) y) = 2
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun _ h => h.1),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y^2) intervalIntegrable_const ((show Continuous (fun y : ℝ => y^2) by fun_prop).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_pow]
  norm_num

theorem occupation_inverse_square (f : ℝ → ℝ) (hf : Measurable f)
    (hbox : ∀ᵐ y ∂ray, 0 ≤ f y ∧ f y ≤ 1)
    (hd : Integrable (fun y : ℝ => 3*y^2*f y) ray)
    (hn : (∫ y, 3*y^2*f y ∂ray) = 1) :
    Integrable (fun y : ℝ => (y^2)⁻¹) (occupationLaw f) ∧
    (∫ y, (y^2)⁻¹ ∂occupationLaw f) ≤ 3 := by
  let d := fun y : ℝ => 3*y^2*f y
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (d y)) := by dsimp [d]; fun_prop
  have hfin : ∀ᵐ y ∂ray, ENNReal.ofReal (d y) < ⊤ := ae_of_all _ (by simp)
  have hpos : ∀ᵐ y ∂ray, 0 < y := ae_restrict_mem measurableSet_Ioi
  have hmaj : ∀ᵐ y ∂ray, 3*f y ≤ d y + correction y := by
    filter_upwards [hbox, hpos] with y hb hy
    by_cases h : y ≤ 1
    · have hmem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy,h⟩
      simp only [d, correction, indicator_of_mem hmem]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1-y^2 by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr h), mul_self_le_mul_self hy.le h])]
    · have hmem : y ∉ Ioc (0 : ℝ) 1 := fun hm => h hm.2
      simp only [d, correction, indicator_of_notMem hmem, add_zero]
      nlinarith [mul_nonneg hb.1 (show 0 ≤ y^2-1 by nlinarith [sq_nonneg (y-1)])]
  have hi : Integrable (fun y => 3*f y) ray := by
    apply (hd.add correction_integrable).mono' (by fun_prop)
    filter_upwards [hbox,hmaj] with y hb hy
    change ‖3 * f y‖ ≤ d y + correction y
    rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hb.1])]
    exact hy
  have he : (fun y => (ENNReal.ofReal (d y)).toReal • (y^2)⁻¹) =ᵐ[ray] (fun y => 3*f y) := by
    filter_upwards [hpos,hbox] with y hy hb
    rw [ENNReal.toReal_ofReal (show 0 ≤ d y by dsimp [d]; nlinarith [mul_nonneg (sq_nonneg y) hb.1]), smul_eq_mul]
    dsimp [d]
    field_simp [hy.ne']
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hmeas hfin).2 (hi.congr he.symm)
  · change (∫ y, (y^2)⁻¹ ∂ray.withDensity (fun y => ENNReal.ofReal (d y))) ≤ 3
    rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin, integral_congr_ae he]
    have h := integral_mono_ae hi (hd.add correction_integrable) hmaj
    have heq : (∫ y, 3*f y ∂ray) ≤ 1+2 := by
      simpa [integral_add hd correction_integrable, hn, integral_correction] using h
    linarith

theorem occupation_probability (f : ℝ → ℝ)
    (hb : ∀ᵐ y ∂ray, 0 ≤ f y)
    (hd : Integrable (fun y : ℝ => 3*y^2*f y) ray)
    (hn : (∫ y, 3*y^2*f y ∂ray) = 1) : IsProbabilityMeasure (occupationLaw f) := by
  have hp : 0 ≤ᵐ[ray] (fun y : ℝ => 3*y^2*f y) := by
    filter_upwards [hb] with y hy
    exact mul_nonneg (by positivity) hy
  constructor
  rw [occupationLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd hp, hn, ENNReal.ofReal_one]

theorem occupation_positive_support (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ y ∂occupationLaw f, 0 < y := by
  unfold occupationLaw
  apply (ae_withDensity_iff (show Measurable (fun y : ℝ => ENNReal.ofReal (3*y^2*f y)) by fun_prop)).2
  filter_upwards [show ∀ᵐ y ∂ray, 0 < y from ae_restrict_mem measurableSet_Ioi] with y hy
  exact fun _ => hy

theorem distanceLayer_zero (μ : Measure ℝ) (hsupp : ∀ᵐ y ∂μ, 0 ≤ y) :
    distanceLayer μ 0 = 0 := by
  unfold distanceLayer
  apply integral_eq_zero_of_ae
  filter_upwards [hsupp] with y hy
  simp [layer, Real.sqrt_sq hy]

/-- An atom at scale zero contributes zero to either mixture. -/
theorem mixture_le_sup_single_layer (P Q ν : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ y ∂P, 0 ≤ y) (hQ : ∀ᵐ y ∂Q, 0 < y)
    (hν : ∀ᵐ s ∂ν, 0 ≤ s)
    (hp : Integrable (distanceLayer P) ν) (hq : Integrable (distanceLayer Q) ν)
    (hU : 0 < ∫ s, distanceLayer Q s ∂ν) :
    let W := fun s => (distanceLayer Q s - distanceLayer P s) / distanceLayer Q s
    ((∫ s, distanceLayer Q s ∂ν) - ∫ s, distanceLayer P s ∂ν)/(∫ s, distanceLayer Q s ∂ν)
        ≤ sSup (W '' Ioi 0) := by
  intro W
  have hb : BddAbove (W '' Ioi 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    apply (div_le_iff₀ (distanceLayer_pos Q hQ hs)).2
    have hn : 0 ≤ distanceLayer P s := integral_nonneg_of_ae (hP.mono fun _ h => layer_nonneg h)
    linarith
  apply mixture_envelope ν hp hq _ hU
  filter_upwards [hν] with s hs
  rcases eq_or_lt_of_le hs with he|he
  · subst s
    simp [distanceLayer_zero P hP, distanceLayer_zero Q (hQ.mono fun _ h => h.le)]
  · have he' := le_csSup hb (show W s ∈ W '' Ioi 0 from ⟨s, he, rfl⟩)
    have := (div_le_iff₀ (distanceLayer_pos Q hQ he)).mp he'
    linarith

end DistanceLayers
