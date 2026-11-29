import Mathlib
import FreeStreamingBounds.Kernel
import FreeStreamingBounds.LayerMeasure
import FreeStreamingBounds.Moments
import FreeStreamingBounds.Sharpness

open Filter Set MeasureTheory
open scoped ENNReal Topology
namespace FreeStreaming.Distance
open Kernel LayerMeasure DistanceMoments Sharpness
noncomputable section

/-- Positive expansion weight produces a nonzero layer measure. -/
theorem physical_layers {A : ℝ} (hA : 0 < A) {W : ℝ → ℝ}
    (hpos : ∀ a ∈ Ioo 0 A, 0 < W a)
    (hm : AntitoneOn (fun a => W a/a) (Ioo 0 A)) :
    ∃ M : Measure ℝ, SigmaFinite M ∧ M ≠ 0 ∧ (∀ᵐ b ∂M, b ∈ Ioc 0 A) ∧
      ∀ᵐ a ∂volume.restrict (Ioo 0 A), M (Ioi a) = ENNReal.ofReal (W a/a) := by
  obtain ⟨M,hi,hs,ht⟩ := exists_layer_measure hA _ (fun a ha =>
    (div_pos (hpos a ha) ha.1).le) hm
  have : NeZero (volume.restrict (Ioo 0 A)) := ⟨by
    simpa [Measure.restrict_eq_zero,Real.volume_Ioo] using hA⟩
  obtain ⟨a,hh,ha⟩ := (ht.and (ae_restrict_mem (μ := volume) measurableSet_Ioo)).exists
  refine ⟨M,hi,?_,hs,ht⟩
  intro h
  have hp := ENNReal.ofReal_pos.mpr (div_pos (hpos a ha) ha.1)
  rw [← hh,h] at hp
  simp at hp

theorem physical_bounds {A : ℝ} (hA : 0 < A) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hpos : ∀ a ∈ Ioo 0 A, 0 < W a)
    (hm : AntitoneOn (fun a => W a/a) (Ioo 0 A))
    (P : Measure ℝ) [IsProbabilityMeasure P] {μ B : ℝ} (hμ : 0 < μ) (hB : 1 ≤ B)
    (hp : ∀ᵐ x ∂P, 0 ≤ x)
    (h1 : Integrable (fun x : ℝ => x) P) (h2 : Integrable (fun x : ℝ => x^2) P)
    (mean : (∫ x, x ∂P) = μ) (second : (∫ x, x^2 ∂P) = B*μ^2) :
    let K := path A W
    K (B*μ)/B ≤ (∫ x, K x ∂P) ∧ (∫ x, K x ∂P) ≤ K μ ∧
    ((∫ x, K x ∂P) = K (B*μ)/B ↔ ∀ᵐ x ∂P, x = 0 ∨ x = B*μ) ∧
    (1 < B → (∫ x, K x ∂P) < K μ) := by
  obtain ⟨M,hi,hn,hs,ht⟩ := physical_layers hA hpos hm
  have hwa := (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a:=0) (b:=A))).mono hpos
  have cont := path_continuous hW
  have hK : Integrable (path A W) P := Integrable.of_bound cont.aestronglyMeasurable _
    (ae_of_all _ fun x => path_bounded A W x hW)
  have lo := lower_and_contact P _ μ B hμ hB hp h1 h2 hK mean second (path_zero A W)
    (path_ratio_strictConvex hW (hwa.mono fun _ ha => ha.le) M hn hs ht)
  have up := upper_and_strict P _ μ B hμ hp h1 hK mean second
    (path_strictConcave hA hW hwa) cont.continuousOn
  exact ⟨lo.1,up.1,lo.2,up.2⟩

end
end FreeStreaming.Distance
