import FreeStreamingBounds.Kernel
import FreeStreamingBounds.Production

open MeasureTheory Filter Set Real DecayOccupation FreeStreaming.Kernel
namespace DecayMass
noncomputable section

private theorem integral_strict {μ : Measure ℝ} [NeZero μ] {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hlt : ∀ᵐ q ∂μ, f q < g q) :
    (∫ q, f q ∂μ) < ∫ q, g q ∂μ := by
  have hle := hlt.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) ?_
  intro he
  obtain ⟨q,h1,h2⟩ := (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).1 he)).exists
  exact h1.ne h2

theorem path_strictly_increasing {A : ℝ} (hA : 0<A) {W : ℝ → ℝ}
    (hw : IntegrableOn W (Ioo 0 A)) (hpos : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0<W a) :
    StrictMonoOn (path A W) (Ici 0) := by
  have : NeZero (volume.restrict (Ioo (0:ℝ) A)) :=
    ⟨by simpa [Measure.restrict_eq_zero,Real.volume_Ioo] using hA⟩
  intro x hx y hy hxy
  apply integral_strict (weighted_integrable hw _ hx) (weighted_integrable hw _ hy)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hpos] with a ha hp
  have ha0 : 0<a := ha.1
  apply mul_lt_mul_of_pos_left _ hp
  have hm : StrictMono (velocity a) := by
    apply strictMono_of_deriv_pos
    intro r
    rw [(velocity_deriv ha0 r).deriv]
    unfold FreeStreaming.Kernel.slope rad; positivity
  exact hm hxy

def occupancy (F φ : ℝ → ℝ) (N q : ℝ) := occupation (F q) (N*φ q)

def meanR (ν : Measure ℝ) (F φ : ℝ → ℝ) (T m N : ℝ) :=
  (T/m)*(∫ q, q*occupancy F φ N q ∂ν)/(∫ q, occupancy F φ N q ∂ν)

theorem calibrated_mean (ν : Measure ℝ) (F φ : ℝ → ℝ) (T m N C : ℝ)
    (hm : 0<m) (hC : 0<C) (h : (∫ q, occupancy F φ N q ∂ν)=C/m) :
    meanR ν F φ T m N = (T/C)*(∫ q, q*occupancy F φ N q ∂ν) := by
  unfold meanR
  rw [h]
  field_simp

theorem upper_decreases_with_mass {ν : Measure ℝ} [NeZero ν] {F φ : ℝ → ℝ}
    (hq : ∀ᵐ q ∂ν, 0<q) (hF : ∀ᵐ q ∂ν, 0<F q) (hφ : ∀ᵐ q ∂ν, 0<φ q)
    {T C m₁ m₂ N₁ N₂ : ℝ} (hT : 0<T) (hC : 0<C) (hm : 0<m₁) (hmm : m₁<m₂)
    (hn₂ : 0≤N₂)
    (hi₁ : Integrable (occupancy F φ N₁) ν) (hi₂ : Integrable (occupancy F φ N₂) ν)
    (hj₁ : Integrable (fun q => q*occupancy F φ N₁ q) ν)
    (hj₂ : Integrable (fun q => q*occupancy F φ N₂ q) ν)
    (h₁ : (∫ q, occupancy F φ N₁ q ∂ν)=C/m₁)
    (h₂ : (∫ q, occupancy F φ N₂ q ∂ν)=C/m₂)
    {A : ℝ} (hA : 0<A) {W : ℝ → ℝ} (hw : IntegrableOn W (Ioo 0 A))
    (hpos : ∀ᵐ a ∂volume.restrict (Ioo 0 A), 0<W a) :
    N₂<N₁ ∧ meanR ν F φ T m₂ N₂ < meanR ν F φ T m₁ N₁ ∧
    path A W (meanR ν F φ T m₂ N₂) < path A W (meanR ν F φ T m₁ N₁) := by
  have hm₂ := hm.trans hmm
  have horder : N₂<N₁ := by
    by_contra! h
    have hle : occupancy F φ N₁ ≤ᵐ[ν] occupancy F φ N₂ := by
      filter_upwards [hF,hφ] with q hF hφ
      exact (strict_source hF).monotone (mul_le_mul_of_nonneg_right h hφ.le)
    have hh := integral_mono_ae hi₁ hi₂ hle
    rw [h₁,h₂] at hh
    exact (div_lt_div_of_pos_left hC hm hmm).not_ge hh
  have hl : ∀ᵐ q ∂ν, q*occupancy F φ N₂ q < q*occupancy F φ N₁ q := by
    filter_upwards [hq,hF,hφ] with q hq hF hφ
    exact mul_lt_mul_of_pos_left (strict_source hF (mul_lt_mul_of_pos_right horder hφ)) hq
  have hj := integral_strict hj₂ hj₁ hl
  have inc : meanR ν F φ T m₂ N₂ < meanR ν F φ T m₁ N₁ := by
    rw [calibrated_mean _ _ _ _ _ _ _ hm₂ hC h₂, calibrated_mean _ _ _ _ _ _ _ hm hC h₁]
    exact mul_lt_mul_of_pos_left hj (div_pos hT hC)
  have low : 0 ≤ meanR ν F φ T m₂ N₂ := by
    rw [calibrated_mean _ _ _ _ _ _ _ hm₂ hC h₂]
    apply mul_nonneg (div_nonneg hT.le hC.le) (integral_nonneg_of_ae _)
    filter_upwards [hq,hF,hφ] with q hq hF hφ
    exact mul_nonneg hq.le (occupation_bounds hF (mul_nonneg hn₂ hφ.le)).1
  exact ⟨horder,inc,path_strictly_increasing hA hw hpos low (low.trans inc.le) inc⟩

end
end DecayMass
