import FreeStreamingBounds.Kernel
import Mathlib

open Set MeasureTheory
namespace FreeStreaming.FiniteStart
open Kernel
theorem release_error {A i r : ℝ} (hi : 0 ≤ i) (hiA : i ≤ A) (hr : 0 ≤ r)
    {W : ℝ → ℝ} (hW : IntegrableOn W (Ioo 0 A))
    (hpos : ∀ a ∈ Ioo 0 A, 0 ≤ W a) :
    let late := ∫ a in i..A, W a * velocity a r
    0 ≤ path A W r - late ∧ path A W r - late ≤ ∫ a in (0:ℝ)..i, W a := by
  let f := fun a => W a * velocity a r
  have A0 := hi.trans hiA
  have hf : IntegrableOn f (Ioc 0 A) := by
    have hh := weighted_integrable hW r hr
    simpa [IntegrableOn,restrict_Ioo_eq_restrict_Ioc] using hh
  have w0 : IntegrableOn W (Ioc 0 A) := by
    simpa [IntegrableOn,restrict_Ioo_eq_restrict_Ioc] using hW
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hi).2
    (hf.mono_set (Ioc_subset_Ioc_right hiA))
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hiA).2
    (hf.mono_set (Ioc_subset_Ioc_left hi))
  have he : path A W r - (∫ a in i..A, f a) = ∫ a in (0:ℝ)..i, f a := by
    have hw := intervalIntegral.integral_add_adjacent_intervals h1 h2
    unfold path
    rw [show (volume.restrict (Ioo 0 A)) = volume.restrict (Ioc 0 A) from restrict_Ioo_eq_restrict_Ioc]
    rw [← intervalIntegral.integral_of_le A0]
    change (∫ a in (0:ℝ)..A, f a) - _ = _
    linarith
  change 0 ≤ path A W r - (∫ a in i..A, f a) ∧ _
  rw [he]
  rw [intervalIntegral.integral_of_le hi, intervalIntegral.integral_of_le hi,
    ← restrict_Ioo_eq_restrict_Ioc]
  have wsub : Ioo 0 i ⊆ Ioo 0 A := Ioo_subset_Ioo_right hiA
  have vel : ∀ᵐ a ∂volume.restrict (Ioo 0 i), 0 ≤ f a ∧ f a ≤ W a := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with a ha
    obtain ⟨h0,hmax⟩ := velocity_bounds ha.1 hr
    have hp := hpos a (wsub ha)
    exact ⟨mul_nonneg hp h0,mul_le_of_le_one_right hp hmax⟩
  exact ⟨integral_nonneg_of_ae (vel.mono fun _ h => h.1),
    integral_mono_ae ((weighted_integrable hW r hr).mono_set wsub) (hW.mono_set wsub)
      (vel.mono fun _ h => h.2)⟩
end FreeStreaming.FiniteStart
