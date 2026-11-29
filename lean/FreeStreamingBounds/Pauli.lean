import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
namespace PauliDistance

def filled (s : Set ℝ) : ℝ → ℝ := s.indicator (fun _ => 1)

/-- Hypotheses on two occupations with the same population and first moment. -/
structure EqualFirst (ν : Measure ℝ) (f g : ℝ → ℝ) : Prop where
  mass_f : Integrable f ν
  mass_g : Integrable g ν
  first_f : Integrable (fun r => r * f r) ν
  first_g : Integrable (fun r => r * g r) ν
  mass_eq : (∫ r, f r ∂ν) = ∫ r, g r ∂ν
  first_eq : (∫ r, r * f r ∂ν) = ∫ r, r * g r ∂ν

structure EqualTwo (ν : Measure ℝ) (f g : ℝ → ℝ)  : Prop extends EqualFirst ν f g where
  second_f : Integrable (fun r => r^2 * f r) ν
  second_g : Integrable (fun r => r^2 * g r) ν
  second_eq : (∫ r, r^2 * f r ∂ν) = ∫ r, r^2 * g r ∂ν

def affine (a b x : ℝ) := a + b*x
def quadratic (a b c x : ℝ) := affine a b x + c*x^2

private theorem affine_integral {ν : Measure ℝ} {f : ℝ → ℝ} (a b : ℝ)
    (hf : Integrable f ν) (h1 : Integrable (fun x => x*f x) ν) :
    Integrable (fun x => affine a b x * f x) ν ∧
      (∫ x, affine a b x * f x ∂ν) = a*(∫ x, f x ∂ν) + b*(∫ x, x*f x ∂ν) := by
  have h : (fun x => affine a b x * f x) = fun x => a*f x + b*(x*f x) := by
    funext x; unfold affine; ring
  rw [h]
  exact ⟨(hf.const_mul a).add (h1.const_mul b), by
    rw [integral_add (hf.const_mul a) (h1.const_mul b), integral_const_mul, integral_const_mul]⟩

private theorem quadratic_integral {ν : Measure ℝ} {f : ℝ → ℝ} (a b c : ℝ)
    (hf : Integrable f ν) (h1 : Integrable (fun x => x*f x) ν)
    (h2 : Integrable (fun x => x^2*f x) ν) :
    Integrable (fun x => quadratic a b c x * f x) ν ∧
      (∫ x, quadratic a b c x * f x ∂ν) =
        a*(∫ x, f x ∂ν) + b*(∫ x, x*f x ∂ν) + c*(∫ x, x^2*f x ∂ν) := by
  have h : (fun x => quadratic a b c x * f x) =
      fun x => affine a b x * f x + c*(x^2*f x) := by
    funext x; unfold quadratic; ring
  rw [h]
  obtain ⟨hia, hea⟩ := affine_integral a b hf h1
  exact ⟨hia.add (h2.const_mul c), by rw [integral_add hia (h2.const_mul c), hea, integral_const_mul]⟩

private theorem compare_integrals {ν : Measure ℝ} {K Q f g : ℝ → ℝ}
    (hf : Integrable (fun x => K x * f x) ν) (hg : Integrable (fun x => K x * g x) ν)
    (hqf : Integrable (fun x => Q x * f x) ν) (hqg : Integrable (fun x => Q x * g x) ν)
    (hq : (∫ x, Q x * f x ∂ν) = ∫ x, Q x * g x ∂ν)
    (hsign : ∀ᵐ x ∂ν, 0 ≤ (K x - Q x) * (f x - g x)) :
    (∫ x, K x * g x ∂ν) ≤ ∫ x, K x * f x ∂ν := by
  have h := integral_mono_ae (hg.add hqf) (hf.add hqg) (by
    filter_upwards [hsign] with x hx
    change K x * g x + Q x * f x ≤ K x * f x + Q x * g x
    linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add hg hqf, integral_add hf hqg, hq] at h
  linarith

private theorem sign_when_filled {ν : Measure ℝ} {S : Set ℝ} {K Q f : ℝ → ℝ}
    (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hs : ∀ᵐ x ∂ν, (x ∈ S → K x ≤ Q x) ∧ (x ∉ S → Q x ≤ K x)) :
    ∀ᵐ x ∂ν, 0 ≤ (K x - Q x) * (f x - filled S x) := by
  filter_upwards [hcap, hs] with x hx hs
  by_cases h : x ∈ S
  · simp only [filled, indicator_of_mem h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hs.1 h)) (sub_nonpos.mpr hx.2)
  · simp only [filled, indicator_of_notMem h, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (hs.2 h)) hx.1

theorem ball_shell_minimum {ν : Measure ℝ} {f K : ℝ → ℝ} {r₁ r₂ r₃ a b c : ℝ}
    (S := Icc 0 r₁ ∪ Icc r₂ r₃)
    (hm : EqualTwo ν f (filled S)) (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hf : Integrable (fun x => K x*f x) ν)
    (hshell : Integrable (fun x => K x*filled S x) ν)
    (hs : ∀ᵐ x ∂ν, (x ∈ S → K x ≤ quadratic a b c x) ∧
                    (x ∉ S → quadratic a b c x ≤ K x)) :
    (∫ x, K x * filled S x ∂ν) ≤ ∫ x, K x * f x ∂ν := by
  obtain ⟨hfq, hf_eq⟩ := quadratic_integral a b c hm.mass_f hm.first_f hm.second_f
  obtain ⟨hgq, hg_eq⟩ := quadratic_integral a b c hm.mass_g hm.first_g hm.second_g
  apply compare_integrals hf hshell hfq hgq _ (sign_when_filled hcap hs)
  rw [hf_eq, hg_eq, hm.mass_eq, hm.first_eq, hm.second_eq]

/-- A filled shell has the smallest second moment at fixed abundance and mean. -/
theorem shell_min_second {ν : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : EqualFirst ν f (filled (Icc a b)))
    (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hf : Integrable (fun x => x^2*f x) ν)
    (hg : Integrable (fun x => x^2*filled (Icc a b) x) ν) :
    (∫ x, x^2 * filled (Icc a b) x ∂ν) ≤ ∫ x, x^2 * f x ∂ν := by
  obtain ⟨hfq, ef⟩ := affine_integral (-a*b) (a+b) hm.mass_f hm.first_f
  obtain ⟨hgq, eg⟩ := affine_integral (-a*b) (a+b) hm.mass_g hm.first_g
  apply compare_integrals hf hg hfq hgq
  · rw [ef, eg, hm.mass_eq, hm.first_eq]
  · apply sign_when_filled hcap
    filter_upwards with x
    unfold affine
    constructor
    · intro ⟨hax, hxb⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)]
    · intro hx
      rw [mem_Icc, not_and_or] at hx
      rcases hx with hx | hx
      · have ha : x ≤ a := le_of_lt (lt_of_not_ge hx)
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hab))]
      · have hb : b ≤ x := le_of_lt (lt_of_not_ge hx)
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hab.trans hb))]

theorem shell_derivative {r₁ r₂ r₃ u v : ℝ}
    (hn : 1-u+v=0) (hm : r₁-r₂*u+r₃*v=0) :
    r₁^2-r₂^2*u+r₃^2*v=(r₂-r₁)*(r₃-r₁) := by
  linear_combination -(r₂*r₃)*hn + (r₂+r₃)*hm

theorem mix_second {m lo hi : ℝ} (hlo : lo < m) (hhi : m < hi) :
    let t := (m-lo)/(hi-lo)
    0 < t ∧ t < 1 ∧ (1-t)*lo+t*hi = m := by
  dsimp
  have h : 0 < hi - lo := by linarith
  refine ⟨div_pos (by linarith) h, (div_lt_one h).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem secant_sign {K : ℝ → ℝ} {a b x c d : ℝ}
    (hK : ConcaveOn ℝ (Ici 0) K) (ha : 0 ≤ a) (hab : a < b) (hx : 0 ≤ x)
    (hca : K a = affine c d a) (hcb : K b = affine c d b) :
    (x ∈ Icc a b → affine c d x ≤ K x) ∧
    (x ∉ Icc a b → K x ≤ affine c d x) := by
  have hb := ha.trans hab.le
  unfold affine at *
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have h := hK.slope_anti_adjacent hx hb hxa hab
    have hp := (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hxa)).mp h
    rw [hca, hcb] at hp
    refine ⟨fun h => False.elim (hxa.not_ge h.1), fun _ => ?_⟩
    by_contra! hf
    nlinarith [mul_pos (sub_pos.mpr hf) (sub_pos.mpr hab)]
  · simp [hca]
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have h := hK.slope_anti_adjacent ha hb hax hxb
      have hp := (div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)).mp h
      rw [hca, hcb] at hp
      refine ⟨fun _ => ?_, fun h => False.elim (h ⟨hax.le,hxb.le⟩)⟩
      by_contra! hf
      nlinarith [mul_pos (sub_pos.mpr hf) (sub_pos.mpr hab)]
    · simp [hcb]
    · have h := hK.slope_anti_adjacent ha hx hab hbx
      have hp := (div_le_div_iff₀ (sub_pos.mpr hbx) (sub_pos.mpr hab)).mp h
      rw [hca, hcb] at hp
      refine ⟨fun h => False.elim (hbx.not_ge h.2), fun _ => ?_⟩
      by_contra! hf
      nlinarith [mul_pos (sub_pos.mpr hf) (sub_pos.mpr hab)]

theorem shell_upper {ν : Measure ℝ} {f K : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hK : ConcaveOn ℝ (Ici 0) K)
    (hm : EqualFirst ν f (filled (Icc a b)))
    (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hf : Integrable (fun x => K x*f x) ν)
    (hg : Integrable (fun x => K x*filled (Icc a b) x) ν) :
    (∫ x, K x * f x ∂ν) ≤ ∫ x, K x * filled (Icc a b) x ∂ν := by
  let d := (K b - K a)/(b-a)
  let c := K a - d*a
  have ea : K a = affine c d a := by unfold c affine; ring
  have eb : K b = affine c d b := by unfold c d affine; field_simp [sub_ne_zero.mpr hab.ne']; ring
  obtain ⟨hfq, ef⟩ := affine_integral c d hm.mass_f hm.first_f
  obtain ⟨hgq, eg⟩ := affine_integral c d hm.mass_g hm.first_g
  apply compare_integrals hg hf hgq hfq
  · rw [ef, eg, hm.mass_eq, hm.first_eq]
  · filter_upwards [hpos,hcap] with x hx hcap
    have h := secant_sign hK ha hab hx ea eb
    by_cases hs : x ∈ Icc a b
    · simp only [filled,indicator_of_mem hs]
      exact mul_nonneg (sub_nonneg.mpr (h.1 hs)) (sub_nonneg.mpr hcap.2)
    · simp only [filled,indicator_of_notMem hs,zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.2 hs)) (neg_nonpos.mpr hcap.1)

private theorem rolle_step {G G₁ : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hcont : ContinuousOn G (Ici 0))
    (hd : ∀ x, 0 < x → HasDerivAt G (G₁ x) x)
    (hz : G a = G b) : ∃ c ∈ Ioo a b, G₁ c = 0 :=
  exists_hasDerivAt_eq_zero hab (hcont.mono (fun _ h => ha.trans h.1)) hz
    (fun x hx => hd x (ha.trans_lt hx.1))

private theorem inner_rolle_step {G G₁ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : ∀ x, 0 < x → HasDerivAt G (G₁ x) x)
    (hz : G a = G b) : ∃ c ∈ Ioo a b, G₁ c = 0 :=
  exists_hasDerivAt_eq_zero hab
    (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt) hz
    (fun x hx => hd x (ha.trans hx.1))

private theorem four_roots {G G₁ G₂ G₃ : ℝ → ℝ} {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hcont : ContinuousOn G (Ici 0))
    (d₁ : ∀ x, 0 < x → HasDerivAt G (G₁ x) x)
    (d₂ : ∀ x, 0 < x → HasDerivAt G₁ (G₂ x) x)
    (d₃ : ∀ x, 0 < x → HasDerivAt G₂ (G₃ x) x)
    (ea : G a = 0) (eb : G b = 0) (ec : G c = 0) (ed : G d = 0) :
    ∃ ξ, 0 < ξ ∧ G₃ ξ = 0 := by
  obtain ⟨u,hu,eu⟩ := rolle_step ha hab hcont d₁ (ea.trans eb.symm)
  obtain ⟨v,hv,ev⟩ := rolle_step (ha.trans hab.le) hbc hcont d₁ (eb.trans ec.symm)
  obtain ⟨w,hw,ew⟩ := rolle_step (ha.trans (hab.trans hbc).le) hcd hcont d₁ (ec.trans ed.symm)
  obtain ⟨i,hi,ei⟩ := inner_rolle_step (ha.trans_lt hu.1) (hu.2.trans hv.1) d₂ (eu.trans ev.symm)
  obtain ⟨j,hj,ej⟩ := inner_rolle_step ((ha.trans hab.le).trans_lt hv.1) (hv.2.trans hw.1) d₂ (ev.trans ew.symm)
  obtain ⟨k,hk,ek⟩ := inner_rolle_step ((ha.trans_lt hu.1).trans hi.1) (hi.2.trans hj.1) d₃ (ei.trans ej.symm)
  exact ⟨k, ((ha.trans_lt hu.1).trans hi.1).trans hk.1, ek⟩

open Polynomial in
theorem remainder_coeff_pos {K K₁ K₂ K₃ : ℝ → ℝ} {a b c x A B C₀ : ℝ}
    (h0 : ContinuousOn K (Ici 0))
    (d₁ : ∀ t, 0 < t → HasDerivAt K (K₁ t) t)
    (d₂ : ∀ t, 0 < t → HasDerivAt K₁ (K₂ t) t)
    (d₃ : ∀ t, 0 < t → HasDerivAt K₂ (K₃ t) t)
    (hpos : ∀ t, 0 < t → 0 < K₃ t)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hx : 0 ≤ x)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (ea : K a = quadratic A B C₀ a) (eb : K b = quadratic A B C₀ b)
    (ec : K c = quadratic A B C₀ c) :
    0 < (K x - quadratic A B C₀ x) / ((x-a)*(x-b)*(x-c)) := by
  let l := (K x - quadratic A B C₀ x) / ((x-a)*(x-b)*(x-c))
  change 0 < l
  let P : ℝ[X] := C A + C B * X + C C₀ * X^2 + C l * ((X-C a)*(X-C b)*(X-C c))
  let G := fun t => K t - P.eval t
  let D₁ := fun t => K₁ t - P.derivative.eval t
  let D₂ := fun t => K₂ t - P.derivative.derivative.eval t
  let D₃ := fun t => K₃ t - P.derivative.derivative.derivative.eval t
  have evalP (t : ℝ) : P.eval t = quadratic A B C₀ t + l*((t-a)*(t-b)*(t-c)) := by
    simp [P, quadratic, affine]
  have valD (t : ℝ) : D₃ t = K₃ t - 6*l := by
    simp [D₃,P,derivative_add,derivative_mul,derivative_pow]
    ring
  have z₁ : G a = 0 := by simp [G,evalP,ea]
  have z₂ : G b = 0 := by simp [G,evalP,eb]
  have z₃ : G c = 0 := by simp [G,evalP,ec]
  have zx : G x = 0 := by
    dsimp [G]
    rw [evalP]
    dsimp [l]
    field_simp [sub_ne_zero.mpr hxa, sub_ne_zero.mpr hxb, sub_ne_zero.mpr hxc]
    ring
  have hg : ContinuousOn G (Ici 0) := h0.sub P.continuous.continuousOn
  have h1 (t : ℝ) (ht : 0 < t) : HasDerivAt G (D₁ t) t := (d₁ _ ht).sub (P.hasDerivAt t)
  have h2 (t : ℝ) (ht : 0 < t) : HasDerivAt D₁ (D₂ t) t := (d₂ _ ht).sub (P.derivative.hasDerivAt t)
  have h3 (t : ℝ) (ht : 0 < t) : HasDerivAt D₂ (D₃ t) t := (d₃ _ ht).sub (P.derivative.derivative.hasDerivAt t)
  have hh : ∃ t, 0 < t ∧ D₃ t = 0 := by
    rcases lt_or_gt_of_ne hxa with h | h
    · exact four_roots hx h hab hbc hg h1 h2 h3 zx z₁ z₂ z₃
    rcases lt_or_gt_of_ne hxb with hb | hb
    · exact four_roots ha h hb hbc hg h1 h2 h3 z₁ zx z₂ z₃
    rcases lt_or_gt_of_ne hxc with hc | hc
    · exact four_roots ha hab hb hc hg h1 h2 h3 z₁ z₂ zx z₃
    · exact four_roots ha hab hbc hc hg h1 h2 h3 z₁ z₂ z₃ zx
  obtain ⟨t,ht,het⟩ := hh
  rw [valD] at het
  linarith [hpos t ht]

private theorem interpolate_three (K : ℝ → ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ A B C, K a = quadratic A B C a ∧ K b = quadratic A B C b ∧ K c = quadratic A B C c := by
  let m := (K b - K a)/(b-a)
  let C := ((K c-K a)/(c-a) - m)/(c-b)
  let B := m - C*(a+b)
  let A := K a - B*a-C*a^2
  refine ⟨A,B,C,?_,?_,?_⟩
  · dsimp [quadratic,affine,A]; ring
  · dsimp [quadratic,affine,A,B,C,m]
    field_simp [sub_ne_zero.mpr hab.ne',sub_ne_zero.mpr hbc.ne',
      sub_ne_zero.mpr (hab.trans hbc).ne']
    ring
  · dsimp [quadratic,affine,A,B,C,m]
    field_simp [sub_ne_zero.mpr hab.ne',sub_ne_zero.mpr hbc.ne',
      sub_ne_zero.mpr (hab.trans hbc).ne']
    ring

theorem pauli_lower {ν : Measure ℝ} {K K₁ K₂ K₃ f : ℝ → ℝ} {a b c : ℝ}
    (h0 : ContinuousOn K (Ici 0))
    (d₁ : ∀ t, 0 < t → HasDerivAt K (K₁ t) t)
    (d₂ : ∀ t, 0 < t → HasDerivAt K₁ (K₂ t) t)
    (d₃ : ∀ t, 0 < t → HasDerivAt K₂ (K₃ t) t)
    (hk : ∀ t, 0 < t → 0 < K₃ t)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hm : EqualTwo ν f (filled (Icc 0 a ∪ Icc b c)))
    (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hf : Integrable (fun x => K x * f x) ν)
    (hg : Integrable (fun x => K x * filled (Icc 0 a ∪ Icc b c) x) ν) :
    (∫ x, K x * filled (Icc 0 a ∪ Icc b c) x ∂ν) ≤ ∫ x, K x * f x ∂ν := by
  obtain ⟨A,B,C,ea,eb,ec⟩ := interpolate_three K hab hbc
  apply ball_shell_minimum (a:=A) (b:=B) (c:=C) (r₁:=a) (r₂:=b) (r₃:=c)
    (Icc 0 a ∪ Icc b c) hm hcap hf hg
  filter_upwards [hpos] with x hx
  by_cases e : x = a
  · subst x; simp [ea]
  by_cases e' : x = b
  · subst x; simp [eb]
  by_cases e'' : x = c
  · subst x; simp [ec]
  have hp := div_pos_iff.mp (remainder_coeff_pos h0 d₁ d₂ d₃ hk ha hab hbc hx e e' e'' ea eb ec)
  constructor
  · intro hmem
    have hn : (x-a)*(x-b)*(x-c) ≤ 0 := by
      rcases hmem with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr (h.2.trans hab.le)))
          (sub_nonpos.mpr (h.2.trans (hab.trans hbc).le))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sub_nonneg.mpr (hab.le.trans h.1)) (sub_nonneg.mpr h.1)) (sub_nonpos.mpr h.2)
    rcases hp with hp | hp
    · exact False.elim (hn.not_gt hp.2)
    · linarith [hp.1]
  · intro hmem
    have hxa : a < x := by
      by_contra! h
      exact hmem (Or.inl ⟨hx,h⟩)
    have hn : 0 ≤ (x-a)*(x-b)*(x-c) := by
      by_cases hb : x ≤ b
      · exact mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxa.le) (sub_nonpos.mpr hb))
          (sub_nonpos.mpr (hb.trans hbc.le))
      · have hc : c ≤ x := by
          by_contra! h
          exact hmem (Or.inr ⟨le_of_not_ge hb,h.le⟩)
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hxa.le) (sub_nonneg.mpr (le_of_not_ge hb)))
          (sub_nonneg.mpr hc)
    rcases hp with hp | hp
    · linarith [hp.1]
    · exact False.elim (hn.not_gt hp.2)

def mixture (t : ℝ) (f g : ℝ → ℝ) (x : ℝ) := (1-t)*f x + t*g x

theorem mixture_moment {ν : Measure ℝ} {f g H : ℝ → ℝ} (t : ℝ)
    (hf : Integrable (fun x => H x * f x) ν) (hg : Integrable (fun x => H x * g x) ν) :
    Integrable (fun x => H x * mixture t f g x) ν ∧
    (∫ x, H x * mixture t f g x ∂ν) =
      (1-t)*(∫ x, H x*f x ∂ν) + t*(∫ x, H x*g x ∂ν) := by
  have e : (fun x => H x * mixture t f g x) =
      fun x => (1-t)*(H x*f x) + t*(H x*g x) := by
    funext x; unfold mixture; ring
  rw [e]
  exact ⟨(hf.const_mul _).add (hg.const_mul _),by
    rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]⟩

theorem mixture_first {ν : Measure ℝ} {f g : ℝ → ℝ} (hm : EqualFirst ν g f) (t : ℝ) :
    EqualFirst ν (mixture t f g) f := by
  obtain ⟨hi,e⟩ := mixture_moment (f:=f) (g:=g) (ν:=ν) (H:=fun _ => 1) t
    (by simpa using hm.mass_g) (by simpa using hm.mass_f)
  simp only [one_mul,hm.mass_eq] at hi e
  obtain ⟨hi',e'⟩ := mixture_moment (H:=id) t hm.first_g hm.first_f
  change (∫ x, x*mixture t f g x ∂ν) = (1-t)*(∫ x, x*f x ∂ν) + t*(∫ x, x*g x ∂ν) at e'
  rw [hm.first_eq] at e'
  exact ⟨hi,hm.mass_g,hi',hm.first_g,by linarith only [e],by linarith only [e']⟩

theorem mixture_cap {f g : ℝ → ℝ} {ν : Measure ℝ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ᵐ x ∂ν, 0 ≤ g x ∧ g x ≤ 1) :
    ∀ᵐ x ∂ν, 0 ≤ mixture t f g x ∧ mixture t f g x ≤ 1 := by
  filter_upwards [hf,hg] with x hx hy
  unfold mixture
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx.1) (mul_nonneg ht hy.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hx.2),
      mul_nonneg ht (sub_nonneg.mpr hy.2)]

theorem approximate_upper {ν : Measure ℝ} {s K : ℝ → ℝ} {m : ℝ}
    (hcap : ∀ᵐ x ∂ν, 0 ≤ s x ∧ s x ≤ 1)
    (hK : ∀ᵐ x ∂ν, 0 ≤ K x)
    (hsK : Integrable (fun x => K x*s x) ν)
    (hs₂ : Integrable (fun x => x^2*s x) ν)
    (hexcess : (∫ x, x^2*s x ∂ν) < m)
    (harb : ∀ H : ℝ, ∃ g : ℝ → ℝ,
      EqualFirst ν g s ∧ (∀ᵐ x ∂ν, 0 ≤ g x ∧ g x ≤ 1) ∧
      Integrable (fun x => K x*g x) ν ∧ Integrable (fun x => x^2*g x) ν ∧
      H < ∫ x, x^2*g x ∂ν) :
    ∀ ε > 0, ∃ f : ℝ → ℝ,
      EqualFirst ν f s ∧ (∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1) ∧
      Integrable (fun x => K x*f x) ν ∧ Integrable (fun x => x^2*f x) ν ∧
      (∫ x, x^2*f x ∂ν) = m ∧
      (∫ x, K x*s x ∂ν) - ε < ∫ x, K x*f x ∂ν := by
  intro ε he
  let lo := ∫ x, x^2*s x ∂ν
  let D := ∫ x, K x*s x ∂ν
  change lo < m at hexcess
  have hD : 0 ≤ D := integral_nonneg_of_ae (by
    filter_upwards [hK,hcap] with x hk hc
    exact mul_nonneg hk hc.1)
  obtain ⟨g,hg₁,hgcap,hgK,hg₂,hh⟩ := harb (m+(m-lo)*D/ε)
  let hi := ∫ x, x^2*g x ∂ν
  change m+(m-lo)*D/ε < hi at hh
  have hmhi : m < hi := lt_of_le_of_lt
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hexcess.le) hD) he.le)) hh
  let t := (m-lo)/(hi-lo)
  have hmix := mix_second hexcess hmhi
  change 0 < t ∧ t < 1 ∧ (1-t)*lo + t*hi = m at hmix
  obtain ⟨hmiK,emiK⟩ := mixture_moment t hsK hgK
  obtain ⟨hmi₂,emi₂⟩ := mixture_moment t hs₂ hg₂
  refine ⟨mixture t s g,mixture_first hg₁ t,mixture_cap hmix.1.le hmix.2.1.le hcap hgcap,
    hmiK,hmi₂,emi₂.trans hmix.2.2,?_⟩
  have hgD : 0 ≤ ∫ x, K x*g x ∂ν := integral_nonneg_of_ae (by
    filter_upwards [hK,hgcap] with x hk hc
    exact mul_nonneg hk hc.1)
  have hi_pos : 0 < hi-lo := sub_pos.mpr (hexcess.trans hmhi)
  have bound : t * D < ε := by
    dsimp [t]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hi_pos]
    have hq := (div_lt_iff₀ he).mp (show (m-lo)*D/ε < hi-m by linarith)
    nlinarith [mul_pos he (sub_pos.mpr hexcess)]
  rw [emiK]
  change D-ε < (1-t)*D + t*(∫ x, K x*g x ∂ν)
  nlinarith [mul_nonneg hmix.1.le hgD]

private theorem no_three_secant_contacts {K : ℝ → ℝ} {a b c d x : ℝ}
    (hk : StrictConcaveOn ℝ (Ici 0) K) (ha : 0 ≤ a) (hab : a < b) (hx : 0 ≤ x)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (ea : K a = affine c d a) (eb : K b = affine c d b) : K x ≠ affine c d x := by
  intro ex
  have impossible (u v w : ℝ) (hu : 0 ≤ u) (huv : u < v) (hvw : v < w)
      (eu : K u = affine c d u) (ev : K v = affine c d v) (ew : K w = affine c d w) :
      False := by
    have h := hk.slope_anti_adjacent hu (hu.trans (huv.trans hvw).le) huv hvw
    rw [eu,ev,ew] at h
    have hp := (div_lt_div_iff₀ (sub_pos.mpr hvw) (sub_pos.mpr huv)).mp h
    unfold affine at hp
    nlinarith
  rcases lt_or_gt_of_ne hxa with h|h
  · exact impossible x a b hx h hab ex ea eb
  rcases lt_or_gt_of_ne hxb with h'|h'
  · exact impossible a x b ha h h' ea ex eb
  · exact impossible a b x ha hab h' ea eb ex

theorem shell_upper_equality {ν : Measure ℝ} [NullSingletonClass ν] {f K : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (hK : StrictConcaveOn ℝ (Ici 0) K)
    (hm : EqualFirst ν f (filled (Icc a b)))
    (hcap : ∀ᵐ x ∂ν, 0 ≤ f x ∧ f x ≤ 1)
    (hf : Integrable (fun x => K x*f x) ν)
    (hg : Integrable (fun x => K x*filled (Icc a b) x) ν)
    (eq : (∫ x, K x * f x ∂ν) = ∫ x, K x * filled (Icc a b) x ∂ν) :
    f =ᵐ[ν] filled (Icc a b) := by
  let d := (K b - K a)/(b-a)
  let c := K a-d*a
  have ea : K a = affine c d a := by unfold c affine; ring
  have eb : K b = affine c d b := by unfold c d affine; field_simp [sub_ne_zero.mpr hab.ne']; ring
  obtain ⟨hfq, ef⟩ := affine_integral c d hm.mass_f hm.first_f
  obtain ⟨hgq, eg⟩ := affine_integral c d hm.mass_g hm.first_g
  let lo := fun x => K x*f x + affine c d x * filled (Icc a b) x
  let hi := fun x => K x * filled (Icc a b) x + affine c d x * f x
  have le : lo ≤ᵐ[ν] hi := by
    filter_upwards [hpos,hcap] with x hx hcap
    have h := secant_sign hK.concaveOn ha hab hx ea eb
    have sign : 0 ≤ (K x - affine c d x)*(filled (Icc a b) x-f x) := by
      by_cases hs : x ∈ Icc a b
      · simp only [filled,indicator_of_mem hs]
        exact mul_nonneg (sub_nonneg.mpr (h.1 hs)) (sub_nonneg.mpr hcap.2)
      · simp only [filled,indicator_of_notMem hs,zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.2 hs)) (neg_nonpos.mpr hcap.1)
    dsimp [lo,hi]; linarith
  have hev : lo =ᵐ[ν] hi := by
    apply (integral_eq_iff_of_ae_le (hf.add hgq) (hg.add hfq) le).mp
    dsimp [lo,hi]
    rw [integral_add hf hgq,integral_add hg hfq,eq,ef,eg,hm.mass_eq,hm.first_eq]
  filter_upwards [hpos,ν.ae_ne a,ν.ae_ne b,hev] with x hx hxa hxb hxv
  have ne := sub_ne_zero.mpr (no_three_secant_contacts hK ha hab hx hxa hxb ea eb)
  have e : (K x-affine c d x)*(f x-filled (Icc a b) x)=0 := by
    dsimp [lo,hi] at hxv; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne)

end PauliDistance
