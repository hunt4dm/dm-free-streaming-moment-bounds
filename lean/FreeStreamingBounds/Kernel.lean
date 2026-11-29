import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace FreeStreaming.Kernel
open Set MeasureTheory
open scoped ENNReal Topology
noncomputable section

def rad (b x : ℝ) := Real.sqrt (b^2+x^2)
def velocity (b x : ℝ) := x / rad b x
def slope (b x : ℝ) := b^2 / (rad b x)^3
def reduced (b x : ℝ) := rad b x - x
def layer (b x : ℝ) := x * reduced b x

private theorem rad_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < rad b x := by
  unfold rad
  positivity

private theorem rad_sq (b x : ℝ) : (rad b x)^2 = b^2 + x^2 := by
  exact Real.sq_sqrt (by positivity)

theorem rad_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (rad b) (velocity b x) x := by
  have hd : HasDerivAt (fun t : ℝ => b^2+t^2) (2*x) x := by
    apply ((hasDerivAt_const x (b^2)).add ((hasDerivAt_id x).pow 2)).congr_deriv
    simp
  apply (hd.sqrt (by dsimp; positivity)).congr_deriv
  change 2 * x / (2 * rad b x) = x / rad b x
  field_simp

theorem velocity_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (velocity b) (slope b x) x := by
  have hp := (rad_pos hb x).ne'
  apply ((hasDerivAt_id x).div (rad_deriv hb x) hp).congr_deriv
  change (1 * rad b x - x * (x / rad b x)) / (rad b x)^2 = b^2 / (rad b x)^3
  field_simp [hp]
  linear_combination (rad_sq b x)

theorem slope_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (slope b) (-3*b^2*x / (rad b x)^5) x := by
  have hp := (rad_pos hb x).ne'
  apply ((hasDerivAt_const x (b^2)).div ((rad_deriv hb x).pow 3) (pow_ne_zero 3 hp)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, zero_mul, zero_sub, velocity]
  field_simp [hp]

theorem velocity_strictConcave {b : ℝ} (hb : 0 < b) :
    StrictConcaveOn ℝ (Ici 0) (velocity b) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr (fun x => (velocity_deriv hb x).continuousAt)).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : 0<x := hx
  change deriv (deriv (velocity b)) x < 0
  rw [show deriv (velocity b) = slope b from funext (fun t => (velocity_deriv hb t).deriv)]
  rw [(slope_deriv hb x).deriv]
  have hp := rad_pos hb x
  apply div_neg_of_neg_of_pos <;> first | positivity | nlinarith [sq_pos_of_pos hb, mul_pos (sq_pos_of_pos hb) hx']

private theorem reduced_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (reduced b) (velocity b x - 1) x :=
  (rad_deriv hb x).sub (hasDerivAt_id x)

theorem reduced_strictConvex {b : ℝ} (hb : 0 < b) :
    StrictConvexOn ℝ univ (reduced b) := by
  refine strictConvexOn_of_deriv2_pos' convex_univ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr (fun x => (reduced_deriv hb x).continuousAt)).continuousOn
  intro x _
  change 0 < deriv (deriv (reduced b)) x
  rw [show deriv (reduced b) = (fun t => velocity b t - 1) from
    funext (fun t => (reduced_deriv hb t).deriv)]
  rw [((velocity_deriv hb x).sub_const 1).deriv]
  unfold slope
  have hp := rad_pos hb x
  positivity

theorem reduced_eq_ratio {b x : ℝ} (hx : x ≠ 0) : layer b x / x = reduced b x := by
  unfold layer
  field_simp

private def first (b x : ℝ) := reduced b x + x * (velocity b x - 1)
private def second (b x : ℝ) := 2*(velocity b x - 1)+x*slope b x

private theorem layer_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (layer b) (first b x) x := by
  apply ((hasDerivAt_id x).mul (reduced_deriv hb x)).congr_deriv
  simp [first]

private theorem first_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (first b) (second b x) x := by
  apply ((reduced_deriv hb x).add ((hasDerivAt_id x).mul ((velocity_deriv hb x).sub_const 1))).congr_deriv
  unfold second
  simp only [id_eq, one_mul]
  ring

private theorem second_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (second b) (3*b^4 / (rad b x)^5) x := by
  have hp := (rad_pos hb x).ne'
  apply ((((velocity_deriv hb x).sub_const 1).const_mul 2).add
      ((hasDerivAt_id x).mul (slope_deriv hb x))).congr_deriv
  simp only [slope, id_eq, one_mul]
  field_simp [hp]
  linear_combination 3*(rad_sq b x)

theorem layer_third_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (deriv^[3] (layer b)) x = 3*b^4 / (rad b x)^5 := by
  change deriv (deriv (deriv (layer b))) x = _
  rw [show deriv (layer b) = first b from funext (fun t => (layer_deriv hb t).deriv),
      show deriv (first b) = second b from funext (fun t => (first_deriv hb t).deriv),
      (second_deriv hb x).deriv]

theorem layer_third_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < (deriv^[3] (layer b)) x := by
  rw [layer_third_deriv hb]
  have hp := rad_pos hb x
  positivity

/-- The comoving path integral; the endpoints have zero Lebesgue measure. -/
def path (A : ℝ) (W : ℝ → ℝ) (x : ℝ) := ∫ a in Ioo 0 A, W a * velocity a x

theorem velocity_bounds {a x : ℝ} (ha : 0<a) (hx : 0≤x) :
    0 ≤ velocity a x ∧ velocity a x ≤ 1 := by
  have hp := rad_pos ha x
  have hs := rad_sq a x
  unfold velocity
  constructor
  · positivity
  · rw [div_le_one hp]
    nlinarith [sq_nonneg a]

theorem weighted_integrable {A : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (x : ℝ) (hx : 0≤x) :
    IntegrableOn (fun a => W a * velocity a x) (Ioo 0 A) := by
  apply hW.norm.mono'
  · apply hW.aestronglyMeasurable.mul
    have : Measurable (fun a : ℝ => velocity a x) := by unfold velocity rad; fun_prop
    exact this.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
  have h := velocity_bounds ha.1 hx
  rw [norm_mul, Real.norm_eq_abs (velocity a x), abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (norm_nonneg _) h.2

theorem path_concave {A : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0 ≤ W a) :
    ConcaveOn ℝ (Ici 0) (path A W) := by
  apply integral_concaveOn_of_integrand_ae (convex_Ici 0) _ (weighted_integrable hW)
  filter_upwards [hn,ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha ha'
  exact (velocity_strictConcave ha'.1).concaveOn.smul ha

private theorem layer_integral {b x : ℝ} (hb : 0<b) (hx : 0<x) :
    (∫ a in Ioo 0 b, x * velocity x a) = layer b x := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb.le]
  have hd (a : ℝ) : HasDerivAt (fun s => x*rad x s) (x*velocity x a) a :=
    (rad_deriv hx a).const_mul x
  have hc : Continuous (fun s => x * velocity x s) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr (fun t => (velocity_deriv hx t).continuousAt))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hc.intervalIntegrable _ _)]
  simp [layer, reduced, rad, Real.sqrt_sq hx.le, add_comm (x^2) (b^2), mul_sub]

private def slice (x a b : ℝ) := if a<b then x * velocity x a else 0

private theorem slice_inner (M : Measure ℝ) (x a : ℝ) :
    (∫ b, slice x a b ∂M) = M.real (Ioi a) * (x*velocity x a) := by
  have eqf : slice x a = (Ioi a).indicator (fun _ => x*velocity x a) := by
    ext b; by_cases h : a < b <;> simp [slice, Set.indicator, h]
  rw [eqf, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]

theorem path_layer {A x : ℝ} (hx : 0<x) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A))
    (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0≤ W a)
    (M : Measure ℝ) [SFinite M] (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A)
    (ht : ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (W a / a)) :
    path A W x = ∫ b, layer b x ∂M ∧ Integrable (fun b => layer b x) M := by
  let ν := volume.restrict (Ioo 0 A)
  have ha : ∀ᵐ a ∂ν, a ∈ Ioo 0 A := ae_restrict_mem measurableSet_Ioo
  have hleft : (fun a => ∫ b, slice x a b ∂M) =ᵐ[ν] (fun a => W a * velocity a x) := by
    filter_upwards [ha,ht,hn] with a ha' ht' hn'
    rw [slice_inner, measureReal_def, ht', ENNReal.toReal_ofReal (div_nonneg hn' ha'.1.le)]
    unfold velocity rad
    rw [add_comm (x^2) (a^2)]
    field_simp [ha'.1.ne']
  have hnon (a b : ℝ) (h : 0<a) : 0≤slice x a b := by
    unfold slice
    split <;> first | exact mul_nonneg hx.le (velocity_bounds hx h.le).1 | rfl
  have hprod : Integrable (Function.uncurry (slice x)) (ν.prod M) := by
    apply (integrable_prod_iff ?_).mpr
    · constructor
      · filter_upwards [ht] with a ht'
        have eqf : slice x a = (Ioi a).indicator (fun _ => x*velocity x a) := by
          ext b; by_cases h : a < b <;> simp [slice, Set.indicator, h]
        change Integrable (slice x a) M
        rw [eqf, integrable_indicator_iff measurableSet_Ioi]
        exact integrableOn_const (by rw [ht']; exact ENNReal.ofReal_ne_top)
      · apply (weighted_integrable hW x hx.le).congr
        filter_upwards [ha,hleft] with a ha' hl
        rw [← hl]
        apply integral_congr_ae
        filter_upwards with b
        exact (Real.norm_of_nonneg (hnon a b ha'.1)).symm
    · have hm : Measurable (Function.uncurry (slice x)) := by
        unfold Function.uncurry slice velocity rad
        exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
      exact hm.aestronglyMeasurable
  have hright : (fun b => ∫ a, slice x a b ∂ν) =ᵐ[M] (fun b => layer b x) := by
    filter_upwards [hs] with b hb
    have eqf : (fun a => slice x a b) = (Iio b).indicator (fun a => x*velocity x a) := by
      ext a; by_cases h : a < b <;> simp [slice, Set.indicator, h]
    rw [eqf, integral_indicator measurableSet_Iio]
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioo_inter_Iio,
        min_eq_right hb.2, layer_integral hb.1 hx]
  constructor
  · exact (integral_congr_ae hleft.symm).trans ((integral_integral_swap hprod).trans
      (integral_congr_ae hright))
  · exact hprod.integral_prod_right.congr hright

theorem path_ratio_convex {A : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A))
    (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0≤W a)
    (M : Measure ℝ) [SFinite M] (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A)
    (ht : ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (W a / a)) :
    ConvexOn ℝ (Ioi 0) (fun x => path A W x / x) := by
  have hr (x : ℝ) (hx : 0<x) :
      (∫ b, reduced b x ∂M) = path A W x / x ∧ Integrable (fun b => reduced b x) M := by
    have hl := path_layer hx hW hn M hs ht
    have heq : (fun b => reduced b x) = (fun b => layer b x / x) :=
      funext (fun b => (reduced_eq_ratio (b := b) hx.ne').symm)
    rw [heq, integral_div, ← hl.1]
    exact ⟨rfl, hl.2.div_const x⟩
  apply ConvexOn.congr (f := fun x => ∫ b, reduced b x ∂M)
  · apply integral_convexOn_of_integrand_ae (convex_Ioi _) _ (fun x hx => (hr x hx).2)
    filter_upwards [hs] with b hb
    exact (reduced_strictConvex hb.1).convexOn.subset (subset_univ _) (convex_Ioi _)
  · exact fun x hx => (hr x hx).1

theorem path_zero (A : ℝ) (W : ℝ → ℝ) : path A W 0 = 0 := by simp [path, velocity]

private theorem abs_velocity_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |velocity a x| ≤ 1 := by
  have hp := rad_pos ha x
  have hs := rad_sq a x
  rw [velocity,abs_div,abs_of_pos hp,div_le_one hp, abs_le]
  constructor <;> nlinarith [sq_nonneg a]

theorem path_continuous {A : ℝ} {W : ℝ → ℝ} (hW : IntegrableOn W (Ioo 0 A)) :
    Continuous (path A W) := by
  refine continuous_of_dominated (bound := fun a => ‖W a‖) ?_ ?_ hW.norm ?_
  · intro x
    apply hW.aestronglyMeasurable.mul
    have : Measurable (fun a : ℝ => velocity a x) := by unfold velocity rad; fun_prop
    exact this.aestronglyMeasurable
  · intro x
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
    rw [norm_mul,Real.norm_eq_abs (velocity a x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_velocity_le ha.1 x)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
    exact continuous_const.mul (continuous_iff_continuousAt.mpr
      (fun x => (velocity_deriv ha.1 x).continuousAt))

theorem path_bounded (A : ℝ) (W : ℝ → ℝ) (x : ℝ) (hW : IntegrableOn W (Ioo 0 A)) :
    |path A W x| ≤ ∫ a in Ioo 0 A, ‖W a‖ := by
  rw [← Real.norm_eq_abs]
  unfold path
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hW.norm ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
  rw [norm_mul,Real.norm_eq_abs (velocity a x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_velocity_le ha.1 x)

private theorem integral_lt_ae {m : Measure ℝ} (hm : m ≠ 0) {f g : ℝ → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) (hlt : ∀ᵐ x ∂m, f x < g x) :
    (∫ x, f x ∂m) < (∫ x, g x ∂m) := by
  let : (ae m).NeBot := ae_neBot.mpr hm
  have hle : f ≤ᵐ[m] g := hlt.mono (fun _ h => h.le)
  apply lt_of_le_of_ne (integral_mono_ae hf hg hle)
  intro h
  obtain ⟨x,hx,hx'⟩ := (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).1 h)).exists
  exact hx.ne hx'

theorem path_strictConcave {A : ℝ} (hA : 0<A) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0<W a) :
    StrictConcaveOn ℝ (Ici 0) (path A W) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have hu : 0≤p*x+q*y := add_nonneg (mul_nonneg hp.le hx) (mul_nonneg hq.le hy)
  simp only [smul_eq_mul, path]
  rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((weighted_integrable hW x hx).const_mul p)
        ((weighted_integrable hW y hy).const_mul q)]
  apply integral_lt_ae (by simpa [Measure.restrict_eq_zero, Real.volume_Ioo] using hA)
    (((weighted_integrable hW x hx).const_mul p).add ((weighted_integrable hW y hy).const_mul q))
    (weighted_integrable hW _ hu)
  filter_upwards [hn,ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha ha'
  have h := (velocity_strictConcave ha'.1).2 hx hy hxy hp hq hpq
  simp only [smul_eq_mul] at h
  simp only [Pi.add_apply]
  nlinarith [mul_lt_mul_of_pos_left h ha]

theorem path_ratio_strictConvex {A : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A))
    (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0≤ W a)
    (M : Measure ℝ) [SFinite M] (hM : M ≠ 0) (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A)
    (ht : ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (W a / a)) :
    StrictConvexOn ℝ (Ioi 0) (fun x => path A W x / x) := by
  have hred (x : ℝ) (hx : 0<x) :
      path A W x / x = (∫ b, reduced b x ∂M) ∧ Integrable (fun b => reduced b x) M := by
    have hl := path_layer hx hW hn M hs ht
    have heq : (fun b => reduced b x) = (fun b => layer b x / x) :=
      funext (fun b => (reduced_eq_ratio (b := b) hx.ne').symm)
    rw [heq, integral_div, ← hl.1]
    exact ⟨rfl, hl.2.div_const x⟩
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  change 0 < x at hx
  change 0 < y at hy
  have hu : 0<p*x+q*y := by positivity
  simp only [smul_eq_mul]
  rw [(hred _ hu).1,(hred x hx).1,(hred y hy).1,
       ← integral_const_mul,← integral_const_mul,
       ← integral_add ((hred x hx).2.const_mul p) ((hred y hy).2.const_mul q)]
  apply integral_lt_ae hM (hred _ hu).2 (((hred x hx).2.const_mul p).add ((hred y hy).2.const_mul q))
  filter_upwards [hs] with b hb
  exact (reduced_strictConvex hb.1).2 (mem_univ _) (mem_univ _) hxy hp hq hpq

private def third (b x : ℝ) := 3*b^4 / (rad b x)^5

private theorem rad_pos_right (b : ℝ) {x : ℝ} (hx : 0<x) : 0 < rad b x := by
  unfold rad
  positivity

private theorem layer_sq_integrable {A : ℝ} {M : Measure ℝ}
    (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A) (hi : Integrable (fun b => layer b 1) M) :
    Integrable (fun b : ℝ => b^2) M := by
  apply (hi.norm.const_mul (rad A 1 + 1)).mono' (by fun_prop)
  filter_upwards [hs] with b hb
  have hr := rad_pos_right b (show (0:ℝ)<1 by norm_num)
  have hR := rad_pos_right A (show (0:ℝ)<1 by norm_num)
  have hr1 : 1 ≤ rad b 1 := by nlinarith [rad_sq b 1, sq_nonneg b]
  have hrR : rad b 1 ≤ rad A 1 := by
    nlinarith [rad_sq b 1, rad_sq A 1, mul_nonneg (sub_nonneg.mpr hb.2) (show 0≤A+b by linarith [hb.1,hb.2])]
  have he : b^2 = (rad b 1+1)*(rad b 1-1) := by nlinarith [rad_sq b 1]
  change ‖b^2‖ ≤ (rad A 1+1)*‖layer b 1‖
  simp only [layer,reduced,one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg b),
    abs_of_nonneg (sub_nonneg.mpr hr1)]
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

private theorem differentiate_layers {A : ℝ} {M : Measure ℝ} {F D R : ℝ → ℝ → ℝ}
    (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A) (hib : Integrable (fun b : ℝ => b^2) M)
    (hd : ∀ b, 0<b → ∀ x, 0<x → HasDerivAt (F b) (D b x) x)
    (hfactor : ∀ b x, 0<b → 0<x → D b x = b^2 * R b x)
    (hR : ∀ p : ℝ × ℝ, 0<p.2 → ContinuousAt (Function.uncurry R) p)
    (hF : ∀ x, Measurable (fun b => F b x))
    (hD : ∀ x, Measurable (fun b => D b x)) {x : ℝ} (hx : 0<x)
    (hi : Integrable (fun b => F b x) M) :
    Integrable (fun b => D b x) M ∧
    HasDerivAt (fun r => ∫ b, F b r ∂M) (∫ b, D b x ∂M) x := by
  let s := Icc (x/2) (x+1)
  have sm : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have sp {r : ℝ} (hr : r ∈ s) : 0<r := by have := hr.1; linarith
  have hc : ContinuousOn (Function.uncurry R) ((Icc 0 A) ×ˢ s) :=
    fun p hp => (hR p (sp hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := x/2) (b := x+1))).bddAbove_image hc.norm
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le sm
      (Filter.Eventually.of_forall (fun r => (hF r).aestronglyMeasurable)) hi
      (hD x).aestronglyMeasurable _ (hib.const_mul C)
  · filter_upwards [hs] with b hb
    intro r hr
    exact hd b hb.1 r (sp hr)
  · filter_upwards [hs] with b hb
    intro r hr
    rw [hfactor _ _ hb.1 (sp hr),norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg b)
    exact hC (mem_image_of_mem _ (show (b,r) ∈ (Icc 0 A) ×ˢ s from ⟨⟨hb.1.le,hb.2⟩,hr⟩))

private theorem f_factor (b x : ℝ) (hx : 0<x) :
    first b x = b^2 * ((rad b x - x) / ((rad b x)*(rad b x+x))) := by
  have h := rad_pos_right b hx
  have hs := rad_sq b x
  unfold first reduced velocity
  field_simp [h.ne', (add_pos h hx).ne']
  linear_combination (rad b x - x)*hs

private theorem s_factor (b x : ℝ) (hx : 0<x) :
    second b x = b^2 * (-2 / (rad b x * (rad b x+x)) + x / (rad b x)^3) := by
  have h := rad_pos_right b hx
  have hs := rad_sq b x
  unfold second slope velocity
  field_simp [h.ne', (add_pos h hx).ne']
  linear_combination -2*(rad b x)^2*hs

theorem path_derivative_chain {A : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A))
    (hn : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0 ≤ W a)
    (M : Measure ℝ) [SFinite M] (hM : M ≠ 0) (hs : ∀ᵐ b ∂M, b ∈ Ioc 0 A)
    (ht : ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (W a / a)) :
    ∃ K₁ K₂ K₃ : ℝ → ℝ,
      (∀ x, 0<x → HasDerivAt (path A W) (K₁ x) x) ∧
      (∀ x, 0<x → HasDerivAt K₁ (K₂ x) x) ∧
      (∀ x, 0<x → HasDerivAt K₂ (K₃ x) x) ∧ (∀ x, 0<x → 0<K₃ x) := by
  have rep {x : ℝ} (hx : 0<x) := path_layer hx hW hn M hs ht
  have hib := layer_sq_integrable hs (rep (show (0:ℝ)<1 by norm_num)).2
  have d1 {x : ℝ} (hx : 0<x) := differentiate_layers (F:=layer) (D:=first)
    (R := fun b x => (rad b x - x) / (rad b x*(rad b x+x)))
    hs hib (fun _ hb _ _ => layer_deriv hb _) (fun b x _ => f_factor b x)
    (by
      intro p hp
      have h := rad_pos_right p.1 hp
      unfold Function.uncurry
      apply ContinuousAt.div
      · unfold rad; fun_prop
      · unfold rad; fun_prop
      · exact mul_ne_zero h.ne' (add_pos h hp).ne')
    (by intro x; unfold layer reduced rad; fun_prop)
    (by intro x; unfold first reduced velocity rad; fun_prop) hx (rep hx).2
  have d2 {x : ℝ} (hx : 0<x) := differentiate_layers (F:=first) (D:=second)
    (R := fun b x => -2 / (rad b x*(rad b x+x)) + x/(rad b x)^3)
    hs hib (fun _ hb _ _ => first_deriv hb _) (fun b x _ => s_factor b x)
    (by
      intro p hp
      have h := rad_pos_right p.1 hp
      unfold Function.uncurry
      apply ContinuousAt.add
      · apply ContinuousAt.div
        · fun_prop
        · unfold rad; fun_prop
        · exact mul_ne_zero h.ne' (add_pos h hp).ne'
      · apply ContinuousAt.div
        · fun_prop
        · unfold rad; fun_prop
        · exact pow_ne_zero _ h.ne')
    (by intro x; unfold first reduced velocity rad; fun_prop)
    (by intro x; unfold second slope velocity rad; fun_prop) hx (d1 hx).1
  have d3 {x : ℝ} (hx : 0<x) := differentiate_layers (F:=second) (D:=third)
    (R := fun b x => 3*b^2/(rad b x)^5)
    hs hib (fun _ hb _ _ => second_deriv hb _) (by intro b x _ _; unfold third; ring)
    (by
      intro p hp
      have h := rad_pos_right p.1 hp
      unfold Function.uncurry
      apply ContinuousAt.div
      · fun_prop
      · unfold rad; fun_prop
      · exact pow_ne_zero _ h.ne')
    (by intro x; unfold second slope velocity rad; fun_prop)
    (by intro x; unfold third rad; fun_prop) hx (d2 hx).1
  refine ⟨fun x => ∫ b, first b x ∂M, fun x => ∫ b, second b x ∂M,
    fun x => ∫ b, third b x ∂M, ?_, fun _ h => (d2 h).2, fun _ h => (d3 h).2, ?_⟩
  · intro x hx
    apply (d1 hx).2.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with r hr
    exact (rep hr).1
  · intro x hx
    have hpos : ∀ᵐ b ∂M, (0:ℝ) < third b x := by
      filter_upwards [hs] with b hb
      have h := rad_pos_right b hx
      have := hb.1
      unfold third
      positivity
    simpa only [Pi.zero_apply, integral_zero] using integral_lt_ae hM (integrable_zero _ _ _) (d3 hx).1 hpos

end
end FreeStreaming.Kernel
