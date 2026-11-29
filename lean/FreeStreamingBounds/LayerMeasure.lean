import Mathlib

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace FreeStreaming.LayerMeasure
noncomputable section

theorem exists_layer_measure {A : ℝ} (hA : 0 < A) (V : ℝ → ℝ)
    (hn : ∀ a ∈ Ioo 0 A, 0 ≤ V a) (hm : AntitoneOn V (Ioo 0 A)) :
    ∃ M : Measure ℝ, SigmaFinite M ∧ (∀ᵐ b ∂M, b ∈ Ioc 0 A) ∧
      ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (V a) := by
  let c := Real.log A
  let F := fun u : ℝ => if u < c then -V (Real.exp u) else 0
  have hexp {u : ℝ} (h : u < c) : Real.exp u ∈ Ioo 0 A := by
    exact ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt hA).1 h⟩
  have hF : Monotone F := by
    intro x y hxy
    by_cases hy : y < c
    · have hx := lt_of_le_of_lt hxy hy
      simpa only [F, if_pos hy, if_pos hx, neg_le_neg_iff] using
        hm (hexp hx) (hexp hy) (Real.exp_le_exp.mpr hxy)
    · by_cases hx : x < c
      · simpa [F,hx,hy] using hn _ (hexp hx)
      · simp [F,hx,hy]
  let D := hF.stieltjesFunction
  let ν := D.measure.restrict (Iic c)
  let M := ν.map Real.exp
  have hD : D c = 0 := by
    change Function.rightLim F c = 0
    apply le_antisymm
    · have hh := hF.rightLim_le (show c < c+1 by linarith)
      simpa [F,show ¬ c+1<c by linarith] using hh
    · simpa [F] using hF.le_rightLim (x := c) (y := c) le_rfl
  refine ⟨M, Real.isOpenEmbedding_exp.measurableEmbedding.sigmaFinite_map, ?_, ?_⟩
  · apply (ae_map_iff Real.continuous_exp.measurable.aemeasurable measurableSet_Ioc).2
    filter_upwards [ae_restrict_mem (μ := D.measure) measurableSet_Iic] with u hu
    exact ⟨Real.exp_pos _, (Real.le_log_iff_exp_le hA).1 hu⟩
  · let E := Real.exp '' {u | ¬ ContinuousAt F u}
    have hE : E.Countable := hF.countable_not_continuousAt.image _
    have hne : ∀ᵐ a ∂volume.restrict (Ioo 0 A), a ∉ E := ae_restrict_of_ae (hE.ae_notMem volume)
    filter_upwards [hne,ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha haI
    obtain ⟨ha0,haA⟩ := haI
    have hc : ContinuousAt F (Real.log a) := by
      by_contra bad
      exact ha ⟨Real.log a,bad,Real.exp_log ha0⟩
    have hr : D (Real.log a) = -V a := by
      change Function.rightLim F (Real.log a) = -V a
      rw [hc.continuousWithinAt.rightLim_eq]
      simp only [F,if_pos (Real.log_lt_log ha0 haA),Real.exp_log ha0,c]
    have hset : Real.exp ⁻¹' Ioi a ∩ Iic c = Ioc (Real.log a) c := by
      ext u
      exact and_congr ((Real.log_lt_iff_lt_exp ha0).symm) Iff.rfl
    change (Measure.map Real.exp (D.measure.restrict (Iic c))) (Ioi a) = _
    rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Ioi,
      Measure.restrict_apply (Real.continuous_exp.measurable measurableSet_Ioi),hset,
      StieltjesFunction.measure_Ioc,hD,hr]
    simp
end
end FreeStreaming.LayerMeasure
