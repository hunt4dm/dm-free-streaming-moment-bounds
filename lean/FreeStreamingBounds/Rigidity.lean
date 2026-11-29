import FreeStreamingBounds.Pauli
import Mathlib

open MeasureTheory Set Filter PauliDistance
namespace FreeStreaming.Rigidity
noncomputable section

private theorem separated {ν : Measure ℝ} {A B h f g : ℝ → ℝ}
    (ia : Integrable A ν) (ib : Integrable B ν) (eq : ∫ x, A x ∂ν = ∫ x, B x ∂ν)
    (factor : ∀ x, B x - A x = h x*(f x-g x))
    (sign : ∀ᵐ x ∂ν, 0 ≤ h x*(f x-g x)) (nz : ∀ᵐ x ∂ν, h x ≠ 0) :
    f =ᵐ[ν] g := by
  have le : A ≤ᵐ[ν] B := by
    filter_upwards [sign] with x hx
    rw [← factor] at hx; linarith
  have e := (integral_eq_iff_of_ae_le ia ib le).1 eq
  filter_upwards [e,nz] with x he hn
  have hz := factor x
  rw [he,sub_self] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hn)

theorem minimum_mean {ν : Measure ℝ} [NullSingletonClass ν] {c : ℝ} {f : ℝ → ℝ}
    (hpos : ∀ᵐ r ∂ν, 0 ≤ r)
    (cap : ∀ᵐ r ∂ν, 0 ≤ f r ∧ f r ≤ 1)
    (imf : Integrable f ν) (imu : Integrable (filled (Icc 0 c)) ν)
    (iff₁ : Integrable (fun r => r*f r) ν) (iu₁ : Integrable (fun r => r*(filled (Icc 0 c)) r) ν)
    (mass : ∫ r, f r ∂ν = ∫ r, (filled (Icc 0 c)) r ∂ν) :
    (∫ r, r*(filled (Icc 0 c)) r ∂ν) ≤ ∫ r, r*f r ∂ν ∧
    ((∫ r, r*(filled (Icc 0 c)) r ∂ν) = ∫ r, r*f r ∂ν → f =ᵐ[ν] (filled (Icc 0 c))) := by
  let u := filled (Icc 0 c)
  let A := fun r => r*u r+c*f r
  let B := fun r => r*f r+c*u r
  have ia : Integrable A ν := iu₁.add (imf.const_mul c)
  have ib : Integrable B ν := iff₁.add (imu.const_mul c)
  have fac (x : ℝ) : B x-A x=(x-c)*(f x-u x) := by dsimp [A,B]; ring
  have sg : ∀ᵐ x ∂ν, 0 ≤ (x-c)*(f x-u x) := by
    filter_upwards [cap,hpos] with x hx hpx
    by_cases h : x ≤ c
    · simp only [u,filled,indicator_of_mem (show x ∈ Icc 0 c from ⟨hpx,h⟩)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hx.2)
    · simp only [u,filled,indicator_of_notMem (show x ∉ Icc 0 c from fun z => h z.2),sub_zero]
      exact mul_nonneg (by linarith) hx.1
  have ea : (∫ x,A x ∂ν) = (∫ x,x*u x ∂ν) + c*(∫ x, u x ∂ν) := by
    dsimp only [A]; rw [integral_add iu₁ (imf.const_mul c),integral_const_mul,mass]
  have eb : (∫ x,B x ∂ν) = (∫ x,x*f x ∂ν) + c*(∫ x, u x ∂ν) := by
    dsimp only [B]; rw [integral_add iff₁ (imu.const_mul c),integral_const_mul]
  constructor
  · have h := integral_mono_ae ia ib (sg.mono fun x hx => sub_nonneg.mp ((fac x).symm ▸ hx))
    linarith
  · intro e
    exact separated ia ib (by linarith) fac sg ((ν.ae_ne c).mono fun _ h => sub_ne_zero.mpr h)

theorem min_second_rigid {ν : Measure ℝ} [NullSingletonClass ν] {f : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hm : EqualTwo ν f (filled (Icc a b))) (cap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1) :
    f =ᵐ[ν] filled (Icc a b) := by
  have hK : StrictConcaveOn ℝ (Ici 0) (fun x : ℝ => -(x^2)) := by
    apply strictConcaveOn_of_slope_strict_anti_adjacent (convex_Ici _)
    intro x y z _ _ hxy hyz
    apply (div_lt_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)).2
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hyz)) (sub_pos.mpr (hxy.trans hyz))]
  apply shell_upper_equality ha hab hpos hK hm.toEqualFirst cap
  · simpa [neg_mul] using hm.second_f.neg
  · simpa [neg_mul] using hm.second_g.neg
  · simp only [neg_mul,integral_neg,hm.second_eq]

end
end FreeStreaming.Rigidity
