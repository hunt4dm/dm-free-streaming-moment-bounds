import Mathlib

open Filter Set
open scoped Topology
namespace FreeStreaming.Sharpness

theorem lower_law (μ B : ℝ) (hμ : 0 < μ) (hB : 1 ≤ B)
    (K : ℝ → ℝ) (h0 : K 0 = 0) :
    let p := 1 / B
    0 ≤ B*μ ∧ 0 ≤ p ∧ p ≤ 1 ∧
    (1-p)*0 + p*(B*μ) = μ ∧
    (1-p)*0^2 + p*(B*μ)^2 = B*μ^2 ∧
    (1-p)*K 0 + p*K (B*μ) = K (B*μ)/B := by
  have h : 0 < B := by linarith
  dsimp
  refine ⟨by positivity, by positivity, (div_le_one h).2 hB, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [h0]; ring

theorem tail_law (μ v t : ℝ) (hv : 0 < v) (ht : 0 < t) (htμ : t ≤ μ) :
    let p := t^2/(v+t^2)
    let x := μ-t
    let y := μ+v/t
    0 ≤ x ∧ x < μ ∧ μ < y ∧ 0 < p ∧ p < 1 ∧
    (1-p)*x + p*y = μ ∧ (1-p)*x^2 + p*y^2 = μ^2+v := by
  have hd : 0 < v+t^2 := by positivity
  dsimp
  refine ⟨by linarith, by linarith, lt_add_of_pos_right _ (div_pos hv ht), by positivity,
    (div_lt_one hd).2 (by linarith), ?_, ?_⟩ <;>
    field_simp <;> ring

theorem tail_limit (μ v C : ℝ) (hμ : 0 < μ) (hv : 0 < v)
    (K : ℝ → ℝ) (hK : ContinuousAt K μ)
    (hbound : ∀ x, 0 ≤ x → 0 ≤ K x ∧ K x ≤ C) :
    Tendsto (fun t : ℝ =>
      (1-t^2/(v+t^2))*K (μ-t) + (t^2/(v+t^2))*K (μ+v/t))
      (𝓝[>] 0) (𝓝 (K μ)) := by
  let p := fun t : ℝ => t^2/(v+t^2)
  have hpc : ContinuousAt p 0 := by dsimp [p]; fun_prop (disch := positivity)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    simpa [p] using hpc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hx : Tendsto (fun t : ℝ => μ-t) (𝓝[>] 0) (𝓝 μ) := by
    simpa using (tendsto_const_nhds (x := μ)).sub
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have htail : Tendsto (fun t => p t * K (μ+v/t)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun t => p t*C) _ _ from by simpa using hp.mul_const C)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact mul_nonneg (by dsimp [p]; positivity) (hbound _ (by positivity)).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact mul_le_mul_of_nonneg_left (hbound _ (by positivity)).2 (by dsimp [p]; positivity)
  simpa [p] using (((tendsto_const_nhds (x := (1:ℝ))).sub hp).mul (hK.tendsto.comp hx)).add htail

theorem relative_minimax (L U : ℝ) (hL : 0 < L) (hLU : L ≤ U) :
    let m := 2*L*U/(L+U)
    let ε := (U-L)/(L+U)
    (∀ x ∈ Icc L U, |m/x-1| ≤ ε) ∧
      (∀ y : ℝ, ε ≤ max (|y/L-1|) (|y/U-1|)) := by
  have hU : 0 < U := lt_of_lt_of_le hL hLU
  have hs : 0 < L+U := by positivity
  dsimp
  constructor
  · intro x hx
    obtain ⟨hl,hu⟩ := hx
    have hx0 : 0 < x := lt_of_lt_of_le hL hl
    apply abs_le.mpr
    constructor <;> field_simp <;> nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hu),
      mul_nonneg hU.le (sub_nonneg.mpr hl)]
  · intro y
    by_contra! hc
    rw [max_lt_iff] at hc
    obtain ⟨h1,h2⟩ := hc
    have ha := (abs_lt.mp h1).2
    have hb := (abs_lt.mp h2).1
    field_simp at ha hb
    linarith

end FreeStreaming.Sharpness
