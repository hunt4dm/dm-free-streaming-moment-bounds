import Mathlib

namespace DistanceCold
open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

def path (A : ℝ) (W : ℝ → ℝ) (r : ℝ) :=
  ∫ a in Ioc 0 A, W a * r / √(a^2 + r^2)

private def remFactor (a r : ℝ) := a / √(a^2+r^2)

private theorem factor_bound {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ‖remFactor a r‖ ≤ 1 := by
  have hs : a ≤ √(a^2+r^2) := by
    calc a = √(a^2) := (Real.sqrt_sq ha.le).symm
         _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  rw [remFactor, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (ha.trans_le hs)]
  exact hs

private theorem radiation_primitive (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    ∫ a in Ioc 0 A, 1 / √(a^2+r^2) = log (A+√(A^2+r^2)) - log r := by
  have F (x : ℝ) (hx : x ∈ uIcc 0 A) :
      HasDerivAt (fun a : ℝ => log (a+√(a^2+r^2))) (1/√(x^2+r^2)) x := by
    rw [uIcc_of_le hA.le] at hx
    have hx0 := hx.1
    have hp : 0 < x^2+r^2 := by positivity
    have hs := Real.sqrt_pos.2 hp
    have hg : x+√(x^2+r^2) ≠ 0 := by linarith
    have hd := (((hasDerivAt_id x).pow 2).add_const (r^2)).sqrt hp.ne'
    convert ((hasDerivAt_id x).add hd).log hg using 1 <;> dsimp
    field_simp
    ring
  have hc : Continuous (fun a : ℝ => 1 / √(a^2+r^2)) :=
    continuous_const.div (by fun_prop) (fun a => (Real.sqrt_pos.2 (by positivity)).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt F (hc.intervalIntegrable 0 A)
  rw [intervalIntegral.integral_of_le hA.le] at he
  simpa [Real.sqrt_sq hr.le] using he

theorem logarithmic_expansion {A c : ℝ} (hA : 0 < A) (W : ℝ → ℝ)
    (hW : IntegrableOn (fun a : ℝ => (W a - c)/a) (Ioc 0 A)) :
    Tendsto (fun r => path A W r / r - c*log (2*A/r)) (𝓝[>] 0)
      (𝓝 (∫ a in Ioc 0 A, (W a-c)/a)) := by
  let ν := volume.restrict (Ioc 0 A)
  let g := fun a : ℝ => (W a-c)/a
  have hg : Integrable g ν := hW
  have hap : ∀ᵐ a ∂ν, 0 < a := (ae_restrict_mem measurableSet_Ioc).mono (fun _ ha => ha.1)
  have hm (r : ℝ) : Measurable (fun a : ℝ => remFactor a r) := by unfold remFactor; fun_prop
  have hI (r : ℝ) : Integrable (fun a => g a * remFactor a r) ν := by
    apply hg.norm.mono' (hg.aestronglyMeasurable.mul (hm r).aestronglyMeasurable)
    filter_upwards [hap] with a ha
    change ‖g a * remFactor a r‖ ≤ ‖g a‖
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (factor_bound ha r) (norm_nonneg (g a))
  have hrem : Tendsto (fun r => ∫ a, g a * remFactor a r ∂ν) (𝓝[>] 0) (𝓝 (∫ a, g a ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖g a‖)
    · exact Eventually.of_forall fun r => (hI r).aestronglyMeasurable
    · apply Eventually.of_forall
      intro r
      filter_upwards [hap] with a ha
      rw [norm_mul]; simpa using mul_le_mul_of_nonneg_left (factor_bound ha r) (norm_nonneg (g a))
    · exact hg.norm
    · filter_upwards [hap] with a ha
      have hc : ContinuousAt (fun r : ℝ => g a * remFactor a r) 0 := by
        unfold remFactor
        fun_prop (disch := simp [Real.sqrt_sq ha.le, ha.ne'])
      simpa [remFactor, Real.sqrt_sq ha.le, ha.ne'] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have hlog : Tendsto (fun r : ℝ => c*(log (A+√(A^2+r^2))-log (2*A))) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => c*(log (A+√(A^2+r^2))-log (2*A))) 0 := by
      fun_prop (disch := positivity)
    simpa [Real.sqrt_sq hA.le, two_mul] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  apply Tendsto.congr' (f₁ := fun r => (∫ a, g a * remFactor a r ∂ν) +
    c*(log (A+√(A^2+r^2))-log (2*A))) ?_ (by simpa [ν,g] using hrem.add hlog)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hc : Continuous (fun a : ℝ => 1 / √(a^2+r^2)) :=
    continuous_const.div (by fun_prop) (fun a => (Real.sqrt_pos.2 (by positivity)).ne')
  have hi : Integrable (fun a : ℝ => 1 / √(a^2+r^2)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mp (hc.intervalIntegrable 0 A)
  have hid : path A W r = r * ((∫ a, g a * remFactor a r ∂ν) +
      c*(log (A+√(A^2+r^2))-log r)) := by
    rw [← radiation_primitive A r hA hr', ← integral_const_mul,
      ← integral_add (hI r) (hi.const_mul c), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hap] with a ha
    dsimp [g,remFactor]
    field_simp [ha.ne']
    ring
  rw [hid, Real.log_div (by positivity) hr'.ne']
  field_simp [hr'.ne']
  ring

def effective (A c : ℝ) (W : ℝ → ℝ) :=
  A * exp (∫ a in Ioc 0 A, (W a / c - 1)/a)

theorem effective_expansion {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (W : ℝ → ℝ)
    (hW : IntegrableOn (fun a : ℝ => (W a - c)/a) (Ioc 0 A)) :
    Tendsto (fun r => path A W r / r - c*log (2*effective A c W/r)) (𝓝[>] 0) (𝓝 0) := by
  let J := ∫ a in Ioc 0 A, (W a-c)/a
  have hJ : (∫ a in Ioc 0 A, (W a/c-1)/a) = J/c := by
    dsimp only [J]
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    field_simp [hc.ne', ha.1.ne']
  have heff : effective A c W = A * exp (J/c) := by rw [effective, hJ]
  have h := (logarithmic_expansion hA W hW).sub_const J
  apply Tendsto.congr' _ (by simpa only [←show J = ∫ a in Ioc 0 A, (W a-c)/a from rfl, sub_self] using h)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [heff, log_div (by positivity) hr'.ne', log_div (by positivity) hr'.ne',
    log_mul (by norm_num) hA.ne', log_mul (by norm_num) (mul_pos hA (exp_pos _)).ne',
    log_mul hA.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

theorem cold_relative_width {A c B : ℝ} (hA : 0 < A) (hc : 0 < c) (hB : 1 < B)
    (W : ℝ → ℝ) (hW : IntegrableOn (fun a : ℝ => (W a-c)/a) (Ioc 0 A)) :
    Tendsto (fun r => ((path A W r - path A W (B*r)/B) / path A W r) /
      (log B / log (2*effective A c W/r))) (𝓝[>] 0) (𝓝 1) := by
  let H := 2*effective A c W
  have hH : 0 < H := by dsimp [H,effective]; positivity
  have hb : 0 < B := zero_lt_one.trans hB
  have hlogB : 0 < log B := log_pos hB
  let k := fun r => path A W r / r
  let z := fun r => log (H/r)
  let e := fun r => k r - c*z r
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := effective_expansion hA hc W hW
  have hscale : Tendsto (fun r : ℝ => B*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.const_mul B
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hb hr
  have hz : Tendsto z (𝓝[>] 0) atTop := by
    simpa [z,Function.comp_def,div_eq_mul_inv] using
      tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hH)
  have hdiff : Tendsto (fun r => k r - k (B*r)) (𝓝[>] 0) (𝓝 (c*log B)) := by
    have hp := (he.sub (he.comp hscale)).add_const (c*log B)
    apply Tendsto.congr' _ (by simpa using hp)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    dsimp [Function.comp_def,e,z]
    rw [log_div hH.ne' hr'.ne', log_div hH.ne' (mul_pos hb hr').ne', log_mul hb.ne' hr'.ne']
    ring
  have hden : Tendsto (fun r => k r/z r) (𝓝[>] 0) (𝓝 c) := by
    have h := (he.div_atTop hz).add_const c
    apply Tendsto.congr' _ (by simpa using h)
    filter_upwards [hz.eventually_gt_atTop 0] with r hr
    dsimp [e]
    field_simp [hr.ne']
    ring
  have hrati := (hdiff.div hden hc.ne').div_const (log B)
  apply Tendsto.congr' _ (by simpa [hc.ne', hlogB.ne'] using hrati)
  filter_upwards [self_mem_nhdsWithin, hz.eventually_gt_atTop 0,
    hden.eventually (Ioi_mem_nhds hc)] with r hr hzr hkr
  have hr' : 0 < r := hr
  have hk : k r ≠ 0 := by intro heq; simp [heq] at hkr
  have hpath : path A W r ≠ 0 := by intro h; apply hk; simp [k,h]
  change ((path A W r/r - path A W (B*r)/(B*r))/(path A W r/r/z r))/log B =
    ((path A W r - path A W (B*r)/B)/path A W r)/(log B/z r)
  field_simp [hpath, hr'.ne', hzr.ne', hb.ne', hlogB.ne']

end
end DistanceCold
