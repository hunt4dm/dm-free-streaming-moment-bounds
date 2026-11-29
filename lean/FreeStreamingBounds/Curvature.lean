import Mathlib

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WidthCurvature

def rad (x : ℝ) (y : ℝ≥0) : ℝ := Real.sqrt (Real.exp x ^ 2 + (y : ℝ)^2)
def r (x : ℝ) (y : ℝ≥0) : ℝ := (y : ℝ) / rad x y
def k (x : ℝ) (y : ℝ≥0) : ℝ := (y : ℝ) * (rad x y - y)
def k₁ (x : ℝ) (y : ℝ≥0) : ℝ := k x y * (1 + r x y)
def q (v : ℝ) : ℝ := v^3 - v
def k₂ (x : ℝ) (y : ℝ≥0) : ℝ := k x y * ((1 + r x y)^2 + q (r x y))

theorem rad_pos (x : ℝ) (y : ℝ≥0) : 0 < rad x y := by
  unfold rad
  positivity

theorem rad_sq (x : ℝ) (y : ℝ≥0) : rad x y ^ 2 = Real.exp x^2 + (y : ℝ)^2 := by
  exact Real.sq_sqrt (by positivity)

theorem y_le_rad (x : ℝ) (y : ℝ≥0) : (y : ℝ) ≤ rad x y := by
  nlinarith [rad_pos x y, rad_sq x y, y.property, sq_nonneg (Real.exp x)]

theorem r_range (x : ℝ) (y : ℝ≥0) : 0 ≤ r x y ∧ r x y ≤ 1 := by
  exact ⟨div_nonneg y.property (rad_pos x y).le,
    (div_le_one (rad_pos x y)).2 (y_le_rad x y)⟩

theorem k_range (x : ℝ) (y : ℝ≥0) : 0 ≤ k x y ∧ k x y ≤ Real.exp x ^ 2 / 2 := by
  unfold k
  exact ⟨mul_nonneg y.property (sub_nonneg.mpr (y_le_rad x y)), by
    nlinarith [rad_sq x y, sq_nonneg (rad x y - (y:ℝ))]⟩

theorem rad_deriv (x : ℝ) (y : ℝ≥0) :
    HasDerivAt (fun z => rad z y) (Real.exp x ^ 2 / rad x y) x := by
  have h := (((Real.hasDerivAt_exp x).pow 2).add_const ((y:ℝ)^2)).sqrt
      (by positivity : Real.exp x^2 + (y:ℝ)^2 ≠ 0)
  convert h using 1 <;> simp [rad]
  ring

theorem k_deriv (x : ℝ) (y : ℝ≥0) : HasDerivAt (fun z => k z y) (k₁ x y) x := by
  have h := ((rad_deriv x y).sub_const (y:ℝ)).const_mul (y:ℝ)
  convert h using 1 <;> try rfl
  unfold k₁ k r
  field_simp [(rad_pos x y).ne']
  nlinarith [congrArg (fun z : ℝ => (y:ℝ)*z) (rad_sq x y)]

theorem r_deriv (x : ℝ) (y : ℝ≥0) : HasDerivAt (fun z => r z y) (q (r x y)) x := by
  have h := (hasDerivAt_const x (y:ℝ)).div (rad_deriv x y) (rad_pos x y).ne'
  convert h using 1 <;> try rfl
  unfold q r
  field_simp [(rad_pos x y).ne']
  nlinarith [congrArg (fun z : ℝ => (y:ℝ)*z) (rad_sq x y)]

theorem k₁_deriv (x : ℝ) (y : ℝ≥0) : HasDerivAt (fun z => k₁ z y) (k₂ x y) x := by
  have h := (k_deriv x y).mul ((r_deriv x y).const_add 1)
  convert h using 1 <;> try rfl
  dsimp [k₂, k₁]
  ring

def c : ℝ := 2 / (3 * Real.sqrt 3)

theorem q_range {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : -c ≤ q v ∧ q v ≤ 0 := by
  have hs : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 3 := by positivity
  constructor
  · unfold c q
    rw [← neg_div, div_le_iff₀ (by positivity)]
    have h := mul_nonneg (sq_nonneg (Real.sqrt 3*v - 1))
        (show 0 ≤ Real.sqrt 3*v + 2 by positivity)
    nlinarith [show (Real.sqrt 3)^3*v^3 = 3*Real.sqrt 3*v^3 by
      calc
        _ = (Real.sqrt 3)^2 * Real.sqrt 3*v^3 := by ring
        _ = _ := by rw [hs]]
  · unfold q
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1))
      (show 0 ≤ 1+v by linarith)]

theorem c_nonneg : 0 ≤ c := by unfold c; positivity

/-- Upper secant interpolation with a certified bound on negative curvature. -/
theorem upper_interpolation {f d e : ℝ → ℝ} {M a b t : ℝ}
    (fd : ∀ x, HasDerivAt f (d x) x) (de : ∀ x, HasDerivAt d (e x) x)
    (lower : ∀ x, -M ≤ e x) (hM : 0 ≤ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f ((1-t)*a+t*b) ≤ (1-t)*f a+t*f b+M*(b-a)^2/8 := by
  let g := fun x : ℝ => f x + M/2*x^2
  let d₁ := fun x : ℝ => d x + M*x
  have gd (x : ℝ) : HasDerivAt g (d₁ x) x := by
    convert (fd x).add (((hasDerivAt_id x).pow 2).const_mul (M/2)) using 1 <;> try rfl
    simp [d₁]
    ring
  have dd (x : ℝ) : HasDerivAt d₁ (e x + M) x := by
    convert (de x).add ((hasDerivAt_id x).const_mul M) using 1 <;> try rfl
    simp
  have cv : ConvexOn ℝ univ g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_univ) (fun x _ => (gd x).continuousAt.continuousWithinAt)
      (fun x _ => (gd x).hasDerivWithinAt) (fun x _ => (dd x).hasDerivWithinAt)
      (fun x _ => by linarith [lower x])
  have h := cv.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  dsimp [g] at h
  nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg (b-a))) (sq_nonneg (t-1/2))]

theorem abs_interpolation {f d e : ℝ → ℝ} {M a b t : ℝ}
    (fd : ∀ x, HasDerivAt f (d x) x) (de : ∀ x, HasDerivAt d (e x) x)
    (bound : ∀ x, |e x| ≤ M) (hM : 0 ≤ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |f ((1-t)*a+t*b) - ((1-t)*f a+t*f b)| ≤ M*(b-a)^2/8 := by
  have up := upper_interpolation (a:=a) (b:=b) fd de (fun x => (abs_le.mp (bound x)).1) hM ht0 ht1
  have dn := upper_interpolation (a:=a) (b:=b) (fun x => (fd x).neg)
    (fun x => (de x).neg) (fun x => by linarith [(abs_le.mp (bound x)).2]) hM ht0 ht1
  simp only [Pi.neg_apply] at dn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem k₁_range (x : ℝ) (y : ℝ≥0) : 0 ≤ k₁ x y ∧ k₁ x y ≤ Real.exp x ^ 2 := by
  obtain ⟨h0,h1⟩ := r_range x y
  obtain ⟨h2,h3⟩ := k_range x y
  unfold k₁
  exact ⟨mul_nonneg h2 (by linarith), by nlinarith [mul_nonneg h2 (sub_nonneg.mpr h1)]⟩

theorem k₂_range (x : ℝ) (y : ℝ≥0) : 0 ≤ k₂ x y ∧ k₂ x y ≤ 2 * Real.exp x ^ 2 := by
  obtain ⟨h0,h1⟩ := r_range x y
  obtain ⟨h2,h3⟩ := k_range x y
  have hq := (q_range h0 h1).2
  have hs : (1+r x y)^2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 3 + r x y by linarith)]
  unfold k₂
  constructor
  · apply mul_nonneg h2
    unfold q
    nlinarith [sq_nonneg (r x y), pow_nonneg h0 3]
  · nlinarith [mul_nonneg h2 (show 0 ≤ 4 - ((1+r x y)^2+q (r x y)) by linarith)]

variable (μ : Measure ℝ≥0) [IsFiniteMeasure μ]

theorem integral_deriv_bounded (F G : ℝ → ℝ≥0 → ℝ) (x : ℝ) (C D : ℝ)
    (Gmeas : ∀ z, AEStronglyMeasurable (G z) μ)
    (Fmeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (Fbound : ∀ y, ‖F x y‖ ≤ C)
    (Gbound : ∀ y z, z < x+1 → ‖G z y‖ ≤ D)
    (point : ∀ y z, HasDerivAt (fun t => F t y) (G z y) z) :
    Integrable (F x) μ ∧ Integrable (G x) μ ∧
    HasDerivAt (fun z => ∫ y, F z y ∂μ) (∫ y, G x y ∂μ) x := by
  have fi := (integrable_const (μ:=μ) C).mono' (Fmeas x) (ae_of_all μ Fbound)
  refine ⟨fi, ?_⟩
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Iio (x+1))
    (Iio_mem_nhds (by linarith)) (Eventually.of_forall Fmeas) fi (Gmeas x)
    (ae_of_all μ (fun y z hz => Gbound y z hz)) (integrable_const D)
    (ae_of_all μ (fun y z _ => point y z))

omit [IsFiniteMeasure μ] in
theorem k_meas (x : ℝ) : AEStronglyMeasurable (k x) μ := by
  unfold k rad
  fun_prop

omit [IsFiniteMeasure μ] in
theorem k₁_meas (x : ℝ) : AEStronglyMeasurable (k₁ x) μ := by
  unfold k₁ k r rad
  fun_prop

omit [IsFiniteMeasure μ] in
theorem k₂_meas (x : ℝ) : AEStronglyMeasurable (k₂ x) μ := by
  unfold k₂ k r rad q
  fun_prop

def A (x : ℝ) := ∫ y, k x y ∂μ
def A₁ (x : ℝ) := ∫ y, k₁ x y ∂μ
def A₂ (x : ℝ) := ∫ y, k₂ x y ∂μ

theorem A_deriv (x : ℝ) :
    Integrable (k x) μ ∧ Integrable (k₁ x) μ ∧ HasDerivAt (A μ) (A₁ μ x) x := by
  apply integral_deriv_bounded μ k k₁ x (Real.exp x ^ 2 / 2) (Real.exp (x+1) ^ 2)
    (k₁_meas μ) (k_meas μ)
  · intro y
    simpa [Real.norm_eq_abs, abs_of_nonneg (k_range x y).1] using (k_range x y).2
  · intro y z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (k₁_range z y).1]
    exact (k₁_range z y).2.trans (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hz.le) 2)
  · exact fun y z => k_deriv z y

theorem A₁_deriv (x : ℝ) :
    Integrable (k₁ x) μ ∧ Integrable (k₂ x) μ ∧ HasDerivAt (A₁ μ) (A₂ μ x) x := by
  apply integral_deriv_bounded μ k₁ k₂ x (Real.exp x ^ 2) (2 * Real.exp (x+1) ^ 2)
    (k₂_meas μ) (k₁_meas μ)
  · intro y
    simpa [Real.norm_eq_abs, abs_of_nonneg (k₁_range x y).1] using (k₁_range x y).2
  · intro y z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (k₂_range z y).1]
    exact (k₂_range z y).2.trans (by gcongr)
  · exact fun y z => k₁_deriv z y

def score (x : ℝ) := A₁ μ x / A μ x
def curvature (x : ℝ) := A₂ μ x / A μ x - (score μ x)^2

omit [IsFiniteMeasure μ] in
theorem score_mul (x : ℝ) (h : 0 < A μ x) : score μ x * A μ x = A₁ μ x := by
  exact div_mul_cancel₀ _ h.ne'

theorem weighted_identity (x z : ℝ) :
    (∫ y, k x y * ((1 + r x y - z)^2 + q (r x y)) ∂μ) =
        A₂ μ x - 2*z*A₁ μ x + z^2*A μ x := by
  obtain ⟨hk,hk₁,_⟩ := A_deriv μ x
  have hk₂ := (A₁_deriv μ x).2.1
  calc
    _ = ∫ y, k₂ x y - (2*z)*k₁ x y + z^2*k x y ∂μ := by
      apply integral_congr_ae
      exact ae_of_all μ (fun y => by dsimp [k₂,k₁]; ring)
    _ = _ := by rw [integral_add (f:=fun y => k₂ x y - (2*z)*k₁ x y) (g:=fun y => z^2*k x y) (hk₂.sub (hk₁.const_mul _)) (hk.const_mul _),
        integral_sub hk₂ (hk₁.const_mul _), integral_const_mul, integral_const_mul]; rfl

theorem curvature_decomposition (x : ℝ) (h : 0 < A μ x) :
    curvature μ x =
      (∫ y, k x y * ((1 + r x y - score μ x)^2 + q (r x y)) ∂μ) / A μ x := by
  rw [weighted_identity]
  unfold curvature score
  field_simp [h.ne']
  ring

theorem curvature_range (x : ℝ) (h : 0 < A μ x) :
    -c ≤ curvature μ x ∧ curvature μ x ≤ 1/4 := by
  obtain ⟨hk,hk₁,_⟩ := A_deriv μ x
  have hk₂ := (A₁_deriv μ x).2.1
  let z := score μ x
  have hz := score_mul μ x h
  constructor
  · have hb : ∀ y, -c * k x y ≤ k₂ x y - (2*z)*k₁ x y + z^2 * k x y := by
      intro y
      have hq := (q_range (r_range x y).1 (r_range x y).2).1
      have hpos := mul_nonneg (k_range x y).1 (show
          0 ≤ (1+r x y-z)^2 + q (r x y)+c by nlinarith [sq_nonneg (1+r x y-z)])
      dsimp [k₁,k₂]
      nlinarith only [hpos]
    have hi := integral_mono (μ:=μ) (hk.const_mul (-c))
      ((hk₂.sub (hk₁.const_mul (2*z))).add (hk.const_mul (z^2))) hb
    change (∫ y, -c*k x y ∂μ) ≤ ∫ y, k₂ x y-(2*z)*k₁ x y+z^2*k x y ∂μ at hi
    rw [integral_add (f:=fun y => k₂ x y - (2*z)*k₁ x y) (g:=fun y => z^2*k x y) (hk₂.sub (hk₁.const_mul _)) (hk.const_mul _),
      integral_sub hk₂ (hk₁.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul] at hi
    change -c*A μ x ≤ A₂ μ x - 2*z*A₁ μ x+z^2*A μ x at hi
    rw [show curvature μ x = (A₂ μ x - 2*z*A₁ μ x+z^2*A μ x)/A μ x by
      rw [curvature_decomposition μ x h, weighted_identity]]
    exact (le_div_iff₀ h).2 hi
  · have hb : ∀ y, k₂ x y ≤ 3*k₁ x y - 2*k x y := by
      intro y
      obtain ⟨h0,h1⟩ := r_range x y
      have hq := (q_range h0 h1).2
      have hs := mul_nonneg (k_range x y).1 (show
          0 ≤ 3*(1+r x y)-2-((1+r x y)^2+q (r x y)) by
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)])
      dsimp [k₁,k₂]
      nlinarith only [hs]
    have hi := integral_mono (μ:=μ) hk₂ ((hk₁.const_mul 3).sub (hk.const_mul 2)) hb
    change (∫ y, k₂ x y ∂μ) ≤ ∫ y, 3*k₁ x y - 2*k x y ∂μ at hi
    rw [integral_sub (hk₁.const_mul _) (hk.const_mul _), integral_const_mul, integral_const_mul] at hi
    change A₂ μ x ≤ 3*A₁ μ x-2*A μ x at hi
    have hd : A₂ μ x / A μ x ≤ 3*score μ x-2 := by
      apply (div_le_iff₀ h).2
      nlinarith only [hi,hz]
    unfold curvature
    nlinarith only [hd,sq_nonneg (score μ x-3/2)]

theorem logA_deriv (x : ℝ) (h : 0 < A μ x) :
    HasDerivAt (fun z => Real.log (A μ z)) (score μ x) x := by
  exact (A_deriv μ x).2.2.log h.ne'

theorem score_deriv (x : ℝ) (h : 0 < A μ x) :
    HasDerivAt (score μ) (curvature μ x) x := by
  convert (A₁_deriv μ x).2.2.div (A_deriv μ x).2.2 h.ne' using 1 <;> try rfl
  unfold curvature score
  field_simp [h.ne']

variable (ν : Measure ℝ≥0) [IsFiniteMeasure ν]

/-- Universal component-range estimate for the log of the ratio of mixtures. -/
theorem ratio_curvature_bound (x : ℝ) (hμ : 0 < A μ x) (hν : 0 < A ν x) :
    |curvature μ x-curvature ν x| ≤ 1/4+c := by
  obtain ⟨m,M⟩ := curvature_range μ x hμ
  obtain ⟨n,N⟩ := curvature_range ν x hν
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A continuous log-scale cell is certified from its two endpoint log-ratios. -/
theorem ratio_grid (hμ : ∀ x, 0 < A μ x) (hν : ∀ x, 0 < A ν x)
    (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let L := fun x => Real.log (A μ x / A ν x)
    |L ((1-t)*a+t*b)-((1-t)*L a+t*L b)| ≤ (1/4+c)*(b-a)^2/8 := by
  let L := fun x => Real.log (A μ x) - Real.log (A ν x)
  dsimp only
  simp only [Real.log_div (hμ _).ne' (hν _).ne']
  exact
    (abs_interpolation (f:=L) (a:=a) (b:=b)
      (fun x => (logA_deriv μ x (hμ x)).sub (logA_deriv ν x (hν x)))
      (fun x => (score_deriv μ x (hμ x)).sub (score_deriv ν x (hν x)))
      (fun x => ratio_curvature_bound μ ν x (hμ x) (hν x))
      (by linarith [c_nonneg] : 0 ≤ 1/4+c) ht0 ht1)

theorem width_of_log_cell {a b v t δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (he : |Real.log v - ((1-t)*Real.log a+t*Real.log b)| ≤ δ) :
    1-v ≤ 1-min a b*Real.exp (-δ) := by
  have hm : 0 < min a b := lt_min ha hb
  have hl : Real.log (min a b) ≤ (1-t)*Real.log a+t*Real.log b := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log hm (min_le_left a b)) (sub_nonneg.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_log hm (min_le_right a b)) ht0
    linarith
  have expb := Real.exp_le_exp.mpr (show Real.log (min a b)+(-δ) ≤ Real.log v by
    linarith [(abs_le.mp he).1])
  rw [Real.exp_add, Real.exp_log hm, Real.exp_log hv] at expb
  linarith

/-- Direct bound for the upper-normalized width from two endpoint ratios. -/
theorem ratio_width_grid (hμ : ∀ x, 0 < A μ x) (hν : ∀ x, 0 < A ν x)
    (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let R := fun x => A μ x / A ν x
    1 - R ((1-t)*a+t*b) ≤ 1 - min (R a) (R b)*Real.exp (-((1/4+c)*(b-a)^2/8)) := by
  exact width_of_log_cell (div_pos (hμ a) (hν a)) (div_pos (hμ b) (hν b))
    (div_pos (hμ _) (hν _)) ht0 ht1 (ratio_grid μ ν hμ hν a b t ht0 ht1)

/-- The physical atom at zero has kernel zero, so exclude it when taking an individual log. -/
theorem k_pos (x : ℝ) {y : ℝ≥0} (hy : 0 < y) : 0 < k x y := by
  have h : (y : ℝ) < rad x y := by
    nlinarith [rad_pos x y, rad_sq x y, y.property, sq_pos_of_pos (Real.exp_pos x)]
  exact mul_pos hy (sub_pos.mpr h)

theorem logk_deriv (x : ℝ) {y : ℝ≥0} (hy : 0 < y) :
    HasDerivAt (fun z => Real.log (k z y)) (1 + r x y) x := by
  convert (k_deriv x y).log (k_pos x hy).ne' using 1
  exact ((div_eq_iff (k_pos x hy).ne').2 (by unfold k₁; ring)).symm

theorem logk_score_deriv (x : ℝ) (y : ℝ≥0) :
    HasDerivAt (fun z => 1 + r z y) (q (r x y)) x := by
  exact (r_deriv x y).const_add 1

theorem q_minimum : q (1/Real.sqrt 3) = -c := by
  have h : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  unfold q c
  field_simp
  nlinarith only [h]

/-- Real-coordinate occupation kernel, evaluated at s=exp(x). -/
def realA (P : Measure ℝ) (x : ℝ) :=
  ∫ y, y*(Real.sqrt (Real.exp x^2+y^2)-y) ∂P

theorem map_realA (P : Measure ℝ) (hp : ∀ᵐ y ∂P, 0 ≤ y) (x : ℝ) :
    A (P.map Real.toNNReal) x = realA P x := by
  unfold A realA
  rw [integral_map measurable_real_toNNReal.aemeasurable (k_meas (P.map Real.toNNReal) x)]
  apply integral_congr_ae
  filter_upwards [hp] with y hy
  simp [k, rad, Real.coe_toNNReal _ hy]

theorem mapped_positive (P : Measure ℝ) [IsProbabilityMeasure P] (hs : ∀ᵐ y ∂P, 0 < y)
    (x : ℝ) : 0 < A (P.map Real.toNNReal) x := by
  have ha : ∀ᵐ y ∂P.map Real.toNNReal, 0 < y :=
    (ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi).2
      (hs.mono fun y hy => Real.toNNReal_pos.mpr hy)
  let : IsProbabilityMeasure (P.map Real.toNNReal) := Measure.isProbabilityMeasure_map
    measurable_real_toNNReal.aemeasurable
  have hn : ∀ᵐ y ∂P.map Real.toNNReal, 0 ≤ k x y := ae_of_all _ (fun y => (k_range x y).1)
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (A_deriv (P.map Real.toNNReal) x).1).mp h.symm
  obtain ⟨y,hy,he⟩ := (ha.and hz).exists
  exact (k_pos x hy).ne' he

theorem physical_width_grid (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : ∀ᵐ y ∂P, 0 < y) (hq : ∀ᵐ y ∂Q, 0 < y)
    (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let R := fun x => realA P x / realA Q x
    1 - R ((1-t)*a+t*b) ≤ 1 - min (R a) (R b)*Real.exp (-((1/4+c)*(b-a)^2/8)) := by
  have h := ratio_width_grid (P.map Real.toNNReal) (Q.map Real.toNNReal)
    (mapped_positive P hp) (mapped_positive Q hq) a b t ht0 ht1
  simpa only [map_realA P (hp.mono fun _ h => h.le), map_realA Q (hq.mono fun _ h => h.le)] using h

/-- Second ordinary derivative of the actual log ratio on log scale. -/
theorem log_ratio_second_derivative (hμ : ∀ x, 0 < A μ x) (hν : ∀ x, 0 < A ν x) (x : ℝ) :
    |deriv (deriv (fun z => Real.log (A μ z/A ν z))) x| ≤ 1/4+c := by
  let L := fun z => Real.log (A μ z/A ν z)
  have hL : deriv L = (fun z => score μ z-score ν z) := by
    funext z
    have h : HasDerivAt L (score μ z-score ν z) z := by
      have eqL : L = fun t => Real.log (A μ t) - Real.log (A ν t) :=
        funext fun t => Real.log_div (hμ t).ne' (hν t).ne'
      rw [eqL]
      exact (logA_deriv μ z (hμ z)).sub (logA_deriv ν z (hν z))
    exact h.deriv
  change |deriv (deriv L) x| ≤ _
  rw [hL]
  have h := ((score_deriv μ x (hμ x)).sub (score_deriv ν x (hν x))).deriv
  change deriv (fun z => score μ z - score ν z) x = _ at h
  rw [h]
  exact ratio_curvature_bound μ ν x (hμ x) (hν x)

end WidthCurvature
