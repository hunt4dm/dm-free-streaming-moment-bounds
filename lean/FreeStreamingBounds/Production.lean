import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Filter Set Topology
namespace DecayOccupation
noncomputable section

def occupation (F X : ℝ) := F * (1-Real.exp (-X/F))

theorem detailed_balance (q η f : ℝ) :
    (1+η*f) - Real.exp q * f = 1 - f / ((Real.exp q - η)⁻¹) := by
  simp only [div_inv_eq_mul]; ring

@[simp] theorem empty_initial (F : ℝ) : occupation F 0 = 0 := by simp [occupation]

theorem occupation_bounds {F X : ℝ} (hF : 0 < F) (hX : 0 ≤ X) :
    0 ≤ occupation F X ∧ occupation F X < F := by
  have he : Real.exp (-X/F) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hX) hF.le)
  exact ⟨mul_nonneg hF.le (sub_nonneg.mpr he), by
    unfold occupation
    nlinarith [mul_pos hF (Real.exp_pos (-X/F))]⟩

theorem kinetic_solution {F t j : ℝ} {X : ℝ → ℝ} (hF : 0 < F)
    (hX : HasDerivAt X j t) :
    HasDerivAt (fun s => occupation F (X s)) (j * (1-occupation F (X t)/F)) t := by
  have h := (((hX.neg.div_const F).exp).const_sub 1).const_mul F
  convert! h using 1
  dsimp [occupation]
  field_simp [hF.ne']
  ring

theorem strict_source {F : ℝ} (hF : 0 < F) : StrictMono (occupation F) := by
  intro u v huv
  have he := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg huv) hF)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left he 1) hF

theorem kinetic_unique {F T : ℝ} {X j f : ℝ → ℝ} (hF : 0 < F) (hT : 0 ≤ T)
    (cX : ContinuousOn X (Icc 0 T)) (cf : ContinuousOn f (Icc 0 T))
    (hj : ∀ t ∈ Ioo 0 T, HasDerivAt X (j t) t)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt f (j t * (1-f t/F)) t)
    (zX : X 0 = 0) (zf : f 0 = 0) : f T = occupation F (X T) := by
  rcases hT.eq_or_lt with he|hp
  · subst T; simp [zf,zX]
  let g := fun t => (f t-F)*Real.exp (X t/F)
  have hg : ContinuousOn g (Icc 0 T) := (cf.sub continuousOn_const).mul ((cX.div_const F).rexp)
  have hz (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt g 0 t := by
    have h := ((hf t ht).sub_const F).mul (((hj t ht).div_const F).exp)
    convert! h using 1
    field_simp [hF.ne']
    ring
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hp hg hz
  have eq : (f T-F)*Real.exp (X T/F) = -F := by
    dsimp [g] at ex
    simp [zf,zX] at ex
    field_simp [hp.ne'] at ex
    linarith
  unfold occupation
  rw [neg_div,Real.exp_neg]
  field_simp
  nlinarith [eq]

theorem abundance_strict {ν : Measure ℝ} [NeZero ν] {F φ : ℝ → ℝ} {N M : ℝ}
    (hF : ∀ᵐ q ∂ν, 0 < F q) (hφ : ∀ᵐ q ∂ν, 0 < φ q) (hlt : N < M)
    (hN : Integrable (fun q => occupation (F q) (N * φ q)) ν)
    (hM : Integrable (fun q => occupation (F q) (M * φ q)) ν) :
    (∫ q, occupation (F q) (N*φ q) ∂ν) < ∫ q, occupation (F q) (M*φ q) ∂ν := by
  have lt : ∀ᵐ q ∂ν, occupation (F q) (N*φ q) < occupation (F q) (M*φ q) := by
    filter_upwards [hF,hφ] with q hF hφ
    exact strict_source hF (mul_lt_mul_of_pos_right hlt hφ)
  have le := lt.mono (fun x hx => hx.le)
  refine lt_of_le_of_ne (integral_mono_ae hN hM le) ?_
  intro eq
  obtain ⟨q,neq,eq'⟩ := (lt.and ((integral_eq_iff_of_ae_le hN hM le).mp eq)).exists
  exact neq.ne eq'

theorem normalization_exists_unique {ν : Measure ℝ} [NeZero ν] {F φ : ℝ → ℝ}
    (mF : Measurable F) (mφ : Measurable φ) (iF : Integrable F ν)
    (hF : ∀ᵐ q ∂ν, 0 < F q) (hφ : ∀ᵐ q ∂ν, 0 < φ q)
    {y : ℝ} (hy : 0 < y) (hyF : y < ∫ q, F q ∂ν) :
    ∃! N : ℝ, 0 < N ∧ (∫ q, occupation (F q) (N*φ q) ∂ν) = y := by
  let f := fun (N q : ℝ) => occupation (F q) (N*φ q)
  let A := fun N => ∫ q, f N q ∂ν
  have meas (N : ℝ) : AEStronglyMeasurable (f N) ν := by
    dsimp [f,occupation]; exact (mF.mul (measurable_const.sub
        (((measurable_const.mul mφ).neg.div mF).exp))).aestronglyMeasurable
  have bound (N : ℝ) (hN : 0 ≤ N) : ∀ᵐ q ∂ν, ‖f N q‖ ≤ F q := by
    filter_upwards [hF,hφ] with q hf hp
    obtain ⟨hn,hl⟩ := occupation_bounds hf (mul_nonneg hN hp.le)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hl.le
  have integ (N : ℝ) (hN : 0 ≤ N) : Integrable (f N) ν :=
    iF.mono' (meas N) (bound N hN)
  have cont : ContinuousOn A (Ici 0) := by
    apply continuousOn_of_dominated (bound:=F) (fun N _ => meas N) bound iF
    filter_upwards [hF] with q hf
    dsimp [f,occupation]; fun_prop
  have lim : Tendsto A atTop (𝓝 (∫ q, F q ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence F
      (Eventually.of_forall meas) ((eventually_ge_atTop (0:ℝ)).mono bound) iF
    filter_upwards [hF,hφ] with q hf hp
    have hpos : Tendsto (fun n : ℝ => (n*φ q)/F q) atTop atTop :=
      (tendsto_id.atTop_mul_const hp).atTop_div_const hf
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpos)
    simpa [Function.comp_def,neg_div,f,occupation] using
      (tendsto_const_nhds (x:=F q)).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub he)
  obtain ⟨b,hb,hbig⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually (Ioi_mem_nhds hyF))).exists
  have hz : A 0 = 0 := by simp [A,f]
  obtain ⟨n,hn,he⟩ := intermediate_value_Icc hb
    (cont.mono (show Icc 0 b ⊆ Ici 0 from fun x hx => hx.1)) (show y ∈ Icc (A 0) (A b) by
      exact ⟨hz.symm ▸ hy.le,hbig.le⟩)
  have hnp : 0 < n := by
    rcases hn.1.eq_or_lt with h | h
    · subst n; linarith
    · exact h
  refine ⟨n,⟨hnp,he⟩,?_⟩
  intro m hm
  rcases lt_trichotomy m n with h|h|h
  · have := abundance_strict hF hφ h (integ m hm.1.le) (integ n hnp.le)
    change A m < A n at this
    change 0 < m ∧ A m = y at hm
    linarith [hm.2]
  · exact h
  · have := abundance_strict hF hφ h (integ n hnp.le) (integ m hm.1.le)
    change A n < A m at this
    change 0 < m ∧ A m = y at hm
    linarith [hm.2]

end
end DecayOccupation

namespace ReferenceExpansion
noncomputable section

/-- Excess comoving particle energy relative to its rest-mass contribution. -/
theorem energy_excess {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    0 ≤ Real.sqrt (a^2+r^2) - a ∧ Real.sqrt (a^2+r^2)-a ≤ r := by
  have hs := Real.sq_sqrt (show 0 ≤ a^2+r^2 by positivity)
  have h := Real.sqrt_nonneg (a^2+r^2)
  constructor
  · nlinarith [sq_nonneg r]
  · nlinarith [mul_nonneg ha hr]

theorem averaged_energy_excess {ν : Measure ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hr : ∀ᵐ r ∂ν, 0 ≤ r) (hi : Integrable (fun r : ℝ => r) ν) :
    0 ≤ (∫ r, Real.sqrt (a^2+r^2)-a ∂ν) ∧
    (∫ r, Real.sqrt (a^2+r^2)-a ∂ν) ≤ ∫ r : ℝ, r ∂ν := by
  have both := hr.mono fun r h => energy_excess ha h
  have ih : Integrable (fun r => Real.sqrt (a^2+r^2)-a) ν := by
    apply hi.mono' (by fun_prop)
    filter_upwards [both] with r h
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  exact ⟨integral_nonneg_of_ae (both.mono fun x h => h.1),
    integral_mono_ae ih hi (both.mono fun x h => h.2)⟩

theorem distance_feedback {ν : Measure ℝ} {W R Δ : ℝ → ℝ} {δ R₀ : ℝ}
    (hr : 0 < R₀) (hd : 0 ≤ δ)
    (h : ∀ᵐ a ∂ν, 0 ≤ W a ∧ R₀ ≤ R a ∧ 0 ≤ Δ a ∧ Δ a ≤ δ)
    (hw : Integrable W ν)
    (hi : Integrable (fun a => W a / Real.sqrt (1+Δ a/R a)) ν)
    (hdistance : 0 < ∫ a, W a ∂ν) :
    let loss := 1 - (∫ a, W a / Real.sqrt (1+Δ a/R a) ∂ν)/(∫ a, W a ∂ν)
    0 ≤ loss ∧ loss ≤ 1-1/Real.sqrt (1+δ/R₀) := by
  have hbig : 0 < Real.sqrt (1+δ/R₀) := Real.sqrt_pos.mpr (by positivity)
  have hp : ∀ᵐ a ∂ν,
      W a / Real.sqrt (1+δ/R₀) ≤ W a / Real.sqrt (1+Δ a/R a) ∧
      W a / Real.sqrt (1+Δ a/R a) ≤ W a := by
    filter_upwards [h] with a ⟨hw,hr0,hd0,hdd⟩
    have hra := hr.trans_le hr0
    have hlow : 1 ≤ Real.sqrt (1+Δ a/R a) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have := div_nonneg hd0 hra.le
      linarith
    have hspos := lt_of_lt_of_le zero_lt_one hlow
    have hhigh : Real.sqrt (1+Δ a/R a) ≤ Real.sqrt (1+δ/R₀) := by
      exact Real.sqrt_le_sqrt (by linarith [div_le_div₀ hd hdd hr hr0])
    exact ⟨div_le_div_of_nonneg_left hw hspos hhigh,
      (div_le_iff₀ hspos).mpr (by nlinarith [mul_nonneg hw (sub_nonneg.mpr hlow)])⟩
  have hl := integral_mono_ae (hw.div_const _) hi (hp.mono fun x hx => hx.1)
  have hu := integral_mono_ae hi hw (hp.mono fun x hx => hx.2)
  simp only [integral_div] at hl
  dsimp
  constructor
  · exact sub_nonneg.mpr ((div_le_one hdistance).mpr hu)
  · apply sub_le_sub_left _ 1
    rw [le_div_iff₀ hdistance]
    convert hl using 1; ring

end
end ReferenceExpansion
