import Mathlib
import FreeStreamingBounds.ShellGeometry
import FreeStreamingBounds.Pauli

open Set MeasureTheory PauliDistance FreeStreaming.ShellGeometry
open scoped ENNReal NNReal
namespace FreeStreaming.FilledShells
noncomputable section

def density (r : ℝ) : ℝ≥0 := ⟨3*(max r 0)^2,by positivity⟩
def states : Measure ℝ := volume.withDensity (fun x => (density x : ℝ≥0∞))
def occ (a b : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => 1)
private theorem dens_meas : Measurable density :=
  (by unfold density; fun_prop : Continuous density).measurable

private theorem transfer (g : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) :
    (fun x => (density x) • (g x * occ a b x)) =
      (Ioc a b).indicator (fun x => (3*x^2)*g x) := by
  funext x
  by_cases hx : x ∈ Ioc a b
  · simp [occ,hx,density,max_eq_left (ha.trans hx.1.le)]
    rfl
  · simp [occ,hx]

theorem compact_integrable {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x => g x * occ a b x) states := by
  rw [states,integrable_withDensity_iff_integrable_smul dens_meas,transfer g a b ha,
    integrable_indicator_iff measurableSet_Ioc]
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul (by fun_prop)
  exact hg.mono (fun x hx => ha.trans hx.1)

theorem spectrum_moments (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (∫ r, r^k * occ a b r ∂states) = 3*(b^(k+3)-a^(k+3))/(k+3:ℝ) := by
  rw [states,integral_withDensity_eq_integral_smul dens_meas,transfer _ _ _ ha,
    integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hab,
    ← shell_integral a b k]
  apply intervalIntegral.integral_congr; intro r _
  ring

private theorem cap (a b : ℝ) : ∀ᵐ x ∂states, 0 ≤ occ a b x ∧ occ a b x ≤ 1 := by
  filter_upwards with x
  by_cases h : x ∈ Ioc a b <;> simp [occ,h]

theorem large_second {μ : ℝ} (hm : 3/4 < μ) (s K : ℝ → ℝ)
    (s0 : Integrable s states) (s1 : Integrable (fun r => r*s r) states)
    (mass : (∫ r, s r ∂states)=1) (mean : (∫ r, r*s r ∂states)=μ)
    (hK : ContinuousOn K (Ici 0)) (H : ℝ) :
    ∃ g : ℝ → ℝ, EqualFirst states g s ∧ (∀ᵐ r ∂states, 0 ≤ g r ∧ g r ≤ 1) ∧
      Integrable (fun x => K x*g x) states ∧ Integrable (fun x => x^2*g x) states ∧
      H < ∫ x, x^2*g x ∂states := by
  let a := max μ (H/(μ-3/4)) + 1
  have haμ : μ < a := by dsimp [a]; linarith [le_max_left μ (H/(μ-3/4))]
  have haH : H < a*(μ-3/4) := (div_lt_iff₀ (sub_pos.mpr hm)).mp (by
    dsimp [a]; linarith [le_max_right μ (H/(μ-3/4))])
  have ha : 0 ≤ a := by linarith
  obtain ⟨b,hab,hvol,hJ,hJa⟩ := shell_radii a ha
  let u := occ 0 1
  let v := occ a b
  have um : (∫ x, u x ∂states)=1 := by
    simpa [u] using spectrum_moments 0 1 (by norm_num) (by norm_num) 0
  have u1 : (∫ x, x*u x ∂states)=3/4 := by
    have hh := spectrum_moments 0 1 (by norm_num) (by norm_num) 1
    norm_num at hh
    exact hh
  have vm : (∫ x, v x ∂states)=1 := by
    simpa [v,hvol] using spectrum_moments a b ha hab.le 0
  let y := ∫ x, x*v x ∂states
  have vy : y = J (a^3) := by
    unfold y v
    rw [hJ]
    have hh := spectrum_moments a b ha hab.le 1
    norm_num at hh
    linarith
  have hy : μ < y := lt_of_lt_of_le haμ (vy ▸ hJa)
  let t := (μ-3/4)/(y-3/4)
  have hd : 0 < y-3/4 := by linarith
  have ht : 0 < t := div_pos (sub_pos.mpr hm) hd
  have ht' : t < 1 := (div_lt_one hd).mpr (by linarith)
  have htmean : (1-t)*(3/4)+t*y=μ := by
    have hh : t*(y-3/4) = μ-3/4 := div_mul_cancel₀ _ hd.ne'
    linarith only [hh]
  have iu (F : ℝ → ℝ) (h : ContinuousOn F (Ici 0)) :=
    compact_integrable (b:=1) h (show (0:ℝ) ≤ 0 by norm_num)
  have iv (F : ℝ → ℝ) (h : ContinuousOn F (Ici 0)) :=
    compact_integrable (b:=b) h ha
  have mix (F : ℝ → ℝ) (h : ContinuousOn F (Ici 0)) :=
    mixture_moment (f:=u) (g:=v) t (iu F h) (iv F h)
  obtain ⟨im,em⟩ := mix (fun _ => 1) continuousOn_const
  simp only [one_mul,um,vm] at im em
  obtain ⟨i1,e1⟩ := mix id continuousOn_id
  change (∫ x, x*mixture t u v x ∂states) = (1-t)*(∫ x, x*u x ∂states)+t*y at e1
  rw [u1,htmean] at e1
  obtain ⟨i2,e2⟩ := mix (fun x => x^2) (by fun_prop)
  refine ⟨mixture t u v,⟨im,s0,i1,s1,by linarith only [em,mass],e1.trans mean.symm⟩,
    mixture_cap ht.le ht'.le (cap 0 1) (cap a b),(mix K hK).1,i2,?_⟩
  have us : 0 ≤ ∫ x, x^2*u x ∂states := integral_nonneg_of_ae (by
    filter_upwards [cap 0 1] with x hx; exact mul_nonneg (sq_nonneg _) hx.1)
  have vs : a*y ≤ ∫ x, x^2*v x ∂states := by
    unfold y
    rw [← integral_const_mul]
    refine integral_mono ((iv id continuousOn_id).const_mul a) (iv (fun x => x^2) (by fun_prop)) ?_
    intro x
    by_cases hx : x ∈ Ioc a b
    · simp [v,occ,hx]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) (ha.trans hx.1.le)]
    · simp [v,occ,hx]
  rw [e2]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) us,
    mul_nonneg ht.le (sub_nonneg.mpr vs), congrArg (fun z : ℝ => a*z) htmean,
    mul_nonneg ha (sub_nonneg.mpr ht'.le)]

end
end FreeStreaming.FilledShells
