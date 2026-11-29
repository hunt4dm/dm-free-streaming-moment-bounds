import FreeStreamingBounds.Distance
import FreeStreamingBounds.Rigidity
import FreeStreamingBounds.FilledShells
import FreeStreamingBounds.ShellExistence

open Set MeasureTheory PauliDistance
open scoped ENNReal Topology
noncomputable section
namespace FreeStreaming.PauliPhysical
open FilledShells ShellGeometry Kernel

def moment (n : ℕ) (f : ℝ → ℝ) := ∫ u, u^n*f u ∂states
def meanDist (K f : ℝ → ℝ) := ∫ u, K u*f u ∂states

structure Law (m v : ℝ) (f : ℝ → ℝ) : Prop where
  cap : ∀ᵐ u ∂states, 0 ≤ f u ∧ f u ≤ 1
  integrable_mass : Integrable f states
  integrable_first : Integrable (fun u => u * f u) states
  integrable_second : Integrable (fun u => u^2 * f u) states
  mass : moment 0 f = 1
  mean : moment 1 f = m
  second : moment 2 f = v

private theorem states_pos : ∀ᵐ u ∂states, 0 ≤ u := by
  unfold states
  rw [ae_withDensity_iff (by unfold density; fun_prop)]
  filter_upwards with u
  contrapose!
  intro hu
  simp [density,max_eq_right hu.le]
  rfl

private theorem ends (a b : ℝ) : filled (Icc a b) =ᵐ[states] occ a b := by
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [volume.ae_ne a] with u hu
  by_cases h : a ≤ u
  · have h' : a < u := lt_of_le_of_ne h hu.symm
    simp [filled,occ,Set.indicator,h,h']
  · have h' : ¬a < u := fun q => h q.le
    simp [filled,occ,Set.indicator,h,h']

private theorem filled_cap (S : Set ℝ) : ∀ᵐ u ∂states, 0 ≤ filled S u ∧ filled S u ≤ 1 := by
  filter_upwards with u
  by_cases h : u ∈ S <;> simp [filled,h]

private theorem single_int {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {a b : ℝ} (ha : 0≤a) :
    Integrable (fun u => g u * filled (Icc a b) u) states := by
  apply (compact_integrable (b:=b) hg ha).congr
  filter_upwards [ends a b] with u hu; rw [hu]

private theorem single_mom (a b : ℝ) (ha : 0≤a) (hab : a≤b) (n : ℕ) :
    moment n (filled (Icc a b)) = ∫ u in a..b, 3*u^(n+2) := by
  rw [shell_integral,← spectrum_moments a b ha hab]
  exact integral_congr_ae ((ends a b).mono fun u hu => by simp [hu])

private theorem split_point {a b c : ℝ} (hab : a < b) (x : ℝ) :
    filled (Icc 0 a ∪ Icc b c) x = filled (Icc 0 a) x + filled (Icc b c) x := by
  by_cases h : x ∈ Icc 0 a
  · have hn : x ∉ Icc b c := fun hh => (lt_of_le_of_lt h.2 hab).not_ge hh.1
    simp [filled,h,hn]
  · by_cases hh : x ∈ Icc b c <;> simp [filled,h,hh]

private theorem split_integral {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {a b c : ℝ} (ha : 0≤a) (hab : a<b) :
    Integrable (fun u => g u * filled (Icc 0 a ∪ Icc b c) u) states ∧
    (∫ u, g u*filled (Icc 0 a ∪ Icc b c) u ∂states) =
    (∫ u, g u*filled (Icc 0 a) u ∂states)+(∫ u, g u*filled (Icc b c) u ∂states) := by
  have h1 := single_int (b:=a) hg (show (0:ℝ)≤0 by rfl)
  have h2 := single_int (b:=c) hg (ha.trans hab.le)
  simp_rw [split_point hab,mul_add]
  exact ⟨h1.add h2,integral_add h1 h2⟩

private theorem lower_candidate {m v : ℝ} (hm : (3/4 : ℝ) < m) (hv : J₂ (shellAt m) < v) :
    ∃ a b c : ℝ, 0<a ∧ a<b ∧ b<c ∧ Law m v (filled (Icc 0 a ∪ Icc b c)) := by
  obtain ⟨a,b,c,ha,hab,hbc,h0,h1,h2⟩ := filled_radii_exist hm hv
  have hint (n : ℕ) := split_integral (g:= fun u => u^n) (by fun_prop) (c:=c) ha.le hab
  have eqm (n : ℕ) :
      moment n (filled (Icc 0 a ∪ Icc b c)) =
       (∫ u in (0:ℝ)..a, 3*u^(n+2))+(∫ u in b..c, 3*u^(n+2)) := by
    rw [← single_mom _ _ (by rfl) ha.le n,← single_mom _ _ (ha.le.trans hab.le) hbc.le n]
    exact (hint n).2
  refine ⟨a,b,c,ha,hab,hbc, filled_cap _, ?_, ?_, (hint 2).1, ?_, ?_, ?_⟩
  · simpa using (hint 0).1
  · simpa using (hint 1).1
  · exact (eqm 0).trans h0
  · exact (eqm 1).trans h1
  · exact (eqm 2).trans h2

private theorem upper_candidate {m : ℝ} (hm : (3/4 : ℝ) < m) :
    ∃ a b : ℝ, 0≤a ∧ a<b ∧ Law m (J₂ (shellAt m)) (filled (Icc a b)) := by
  let t := shellAt m
  obtain ⟨ht,htm⟩ := shellAt_spec m hm.le
  let a := t^(3⁻¹:ℝ)
  let b := (t+1)^(3⁻¹:ℝ)
  have ht' : 0≤t+1 := by change 0 ≤ shellAt m + 1; linarith
  have ha : 0 ≤ a := Real.rpow_nonneg ht _
  have hab : a<b := Real.rpow_lt_rpow ht (by linarith : t<t+1) (by positivity)
  have ap (n : ℕ) : a^n=t^(n/3:ℝ) := by
    unfold a; rw [← Real.rpow_mul_natCast ht]; congr 1; ring
  have bp (n : ℕ) : b^n=(t+1)^(n/3:ℝ) := by
    unfold b; rw [← Real.rpow_mul_natCast ht']; congr 1; ring
  have eqm (n : ℕ) := (single_mom a b ha hab.le n).trans (shell_integral a b n)
  have hint (n : ℕ) := single_int (g:= fun u => u^n) (by fun_prop) (b:=b) ha
  refine ⟨a,b,ha,hab,filled_cap _, ?_, ?_, hint 2, ?_, ?_, ?_⟩
  · simpa using hint 0
  · simpa using hint 1
  · rw [eqm 0]; norm_num [ap,bp]
  · rw [eqm 1, ← htm]; change _ = J t
    norm_num [ap,bp,J]; ring
  · rw [eqm 2]; change _ = J₂ t
    norm_num [ap,bp,J₂]; ring

private theorem equal_first {m v v' : ℝ} {f g : ℝ → ℝ} (hf : Law m v f) (hg : Law m v' g) :
    EqualFirst states f g :=
  ⟨hf.integrable_mass,hg.integrable_mass,hf.integrable_first,hg.integrable_first,
   by simpa [moment] using hf.mass.trans hg.mass.symm,
   by simpa [moment] using hf.mean.trans hg.mean.symm⟩

private theorem equal_two {m v : ℝ} {f g : ℝ → ℝ} (hf : Law m v f) (hg : Law m v g) :
    EqualTwo states f g :=
  ⟨equal_first hf hg,hf.integrable_second,hg.integrable_second,hf.second.trans hg.second.symm⟩

theorem physical_pauli_bounds {A R : ℝ} (hA : 0 < A) (hR : 0 < R) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hpos : ∀ a ∈ Ioo 0 A, 0 < W a)
    (hmono : AntitoneOn (fun a => W a/a) (Ioo 0 A))
    {m v : ℝ} (hm : (3/4 : ℝ) < m) (hv : J₂ (shellAt m) < v) :
    let K := fun u => path A W (R*u)
    ∃ a b c d e : ℝ, 0<a ∧ a<b ∧ b<c ∧ 0≤d ∧ d<e ∧
      Law m v (filled (Icc 0 a ∪ Icc b c)) ∧ Law m (J₂ (shellAt m)) (filled (Icc d e)) ∧
      (∀ f, Law m v f → meanDist K (filled (Icc 0 a ∪ Icc b c)) ≤ meanDist K f ∧
        meanDist K f < meanDist K (filled (Icc d e))) ∧
      ∀ ε > 0, ∃ f, Law m v f ∧ meanDist K (filled (Icc d e))-ε < meanDist K f := by
  let K := fun u => path A W (R*u)
  obtain ⟨M,hσ,hM,hs,ht⟩ := Distance.physical_layers hA hpos hmono
  have hw := (ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=A))).mono hpos
  obtain ⟨D₁,D₂,D₃,d₁,d₂,d₃,h₃⟩ := path_derivative_chain hW (hw.mono fun _ h => h.le) M hM hs ht
  have chain (F D : ℝ → ℝ) (c : ℝ) (hd : ∀ x, 0<x → HasDerivAt F (D x) x)
      (x : ℝ) (hx : 0<x) : HasDerivAt (fun y => c*F (R*y)) ((c*R)*D (R*x)) x := by
    apply (((hd _ (mul_pos hR hx)).comp x ((hasDerivAt_id x).const_mul R)).const_mul c).congr_deriv
    simp; ring
  have hc : Continuous K := (path_continuous hW).comp (continuous_const.mul continuous_id)
  have sc := path_strictConcave hA hW hw
  have hsconc : StrictConcaveOn ℝ (Ici 0) K := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy hxy p q hp hq hpq
    have hne : R*x≠R*y := by intro he; exact hxy (mul_left_cancel₀ hR.ne' he)
    have H := sc.2 (mul_nonneg hR.le hx) (mul_nonneg hR.le hy) hne hp hq hpq
    simp only [smul_eq_mul,K]
    simp only [smul_eq_mul] at H
    convert H using 2
    ring
  have hknn : ∀ᵐ u ∂states, 0≤K u := by
    filter_upwards [states_pos] with u hu
    apply integral_nonneg_of_ae
    filter_upwards [hw,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=A))] with a ha ha'
    exact mul_nonneg ha.le (div_nonneg (mul_nonneg hR.le hu) (Real.sqrt_nonneg _))
  have ik (f : ℝ → ℝ) (hi : Integrable f states) : Integrable (fun u => K u*f u) states := by
    apply (hi.norm.const_mul (∫ a in Ioo 0 A, ‖W a‖)).mono' (hc.aestronglyMeasurable.mul hi.1)
    filter_upwards with u
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (path_bounded A W (R*u) hW) (norm_nonneg _)
  obtain ⟨a,b,c,ha,hab,hbc,hL⟩ := lower_candidate hm hv
  obtain ⟨d,e,hdd,hde,hU⟩ := upper_candidate hm
  refine ⟨a,b,c,d,e,ha,hab,hbc,hdd,hde,hL,hU,?_,?_⟩
  · intro f hf
    constructor
    · apply pauli_lower (K₁:= fun u => R*D₁ (R*u)) (K₂:=fun u => (R*R)*D₂ (R*u))
        (K₃:=fun u => (R*R*R)*D₃ (R*u)) hc.continuousOn _ (chain _ _ _ d₂)
        (chain _ _ _ d₃) _ ha.le hab hbc states_pos (equal_two hf hL) hf.cap
        (ik _ hf.integrable_mass) (ik _ hL.integrable_mass)
      · intro u hu; simpa [K] using chain _ _ 1 d₁ u hu
      · intro u hu; exact mul_pos (by positivity) (h₃ _ (mul_pos hR hu))
    · have close := shell_upper hdd hde states_pos hsconc.concaveOn (equal_first hf hU)
            hf.cap (ik _ hf.integrable_mass) (ik _ hU.integrable_mass)
      apply lt_of_le_of_ne close
      intro heq
      let : NullSingletonClass states := by unfold states; infer_instance
      have same := shell_upper_equality hdd hde states_pos hsconc (equal_first hf hU)
        hf.cap (ik _ hf.integrable_mass) (ik _ hU.integrable_mass) heq
      have momEq : moment 2 f = moment 2 (filled (Icc d e)) :=
        integral_congr_ae (same.mono fun u hu => by simp [hu])
      exact hv.ne (hU.second.symm.trans (momEq.symm.trans hf.second))
  · intro ε hε
    have habund : (∫ u, filled (Icc d e) u ∂states)=1 := by simpa [moment] using hU.mass
    have hmean : (∫ u, u*filled (Icc d e) u ∂states)=m := by simpa [moment] using hU.mean
    have excess : (∫ u, u^2*filled (Icc d e) u ∂states)<v := hU.second.trans_lt hv
    obtain ⟨f,hf,hcap,_,hf2,hm2,hdist⟩ := approximate_upper hU.cap hknn
      (ik _ hU.integrable_mass) hU.integrable_second excess
      (large_second hm _ _ hU.integrable_mass hU.integrable_first habund hmean hc.continuousOn)
      ε hε
    refine ⟨f,⟨hcap,hf.mass_f,hf.first_f,hf2,?_,?_,hm2⟩,hdist⟩
    · simpa [moment] using hf.mass_eq.trans habund
    · simpa [moment] using hf.first_eq.trans hmean

/-- At the minimum mean the unit ball is the only allowed occupation. -/
theorem boundary_mean {m v : ℝ} {f : ℝ → ℝ} (hf : Law m v f) :
    3/4 ≤ m ∧ (m=3/4 → f =ᵐ[states] filled (Icc 0 1) ∧ v=3/5) := by
  let : NullSingletonClass states := by unfold states; infer_instance
  let u := filled (Icc 0 1)
  have I (k : ℕ) := single_int (g := fun x => x^k) (by fun_prop) (b:=1) (show (0:ℝ)≤0 by rfl)
  have moments (k : ℕ) := (single_mom (0:ℝ) 1 le_rfl zero_le_one k).trans (shell_integral 0 1 k)
  have h0 : (∫ r, u r ∂states)=1 := by simpa [u,moment] using moments 0
  have h1 : (∫ r, r*u r ∂states)=3/4 := by
    have Q := moments 1
    norm_num [moment] at Q
    exact Q
  have h2 : moment 2 u=3/5 := by
    have Q := moments 2
    norm_num at Q
    exact Q
  have hmf : (∫ r, f r ∂states)=1 := by simpa [moment] using hf.mass
  have hmean : (∫ r, r*f r ∂states)=m := by simpa [moment] using hf.mean
  obtain ⟨h,h'⟩ := Rigidity.minimum_mean states_pos hf.cap hf.integrable_mass
    (show Integrable u states by simpa [u] using I 0) hf.integrable_first
    (show Integrable (fun r => r*u r) states by simpa [u] using I 1) (hmf.trans h0.symm)
  refine ⟨h1.symm.trans_le (h.trans_eq hmean),?_⟩
  intro he
  have heq := h' (h1.trans (hmean.trans he).symm)
  exact ⟨heq, hf.second.symm.trans ((integral_congr_ae (heq.mono fun r hr => by
    rw [hr])).trans h2)⟩

theorem boundary_second {m v : ℝ} {f : ℝ → ℝ} (hm : (3/4 : ℝ) < m) (hf : Law m v f) :
    J₂ (shellAt m) ≤ v ∧ ∃ d e, 0≤d ∧ d<e ∧ Law m (J₂ (shellAt m)) (filled (Icc d e)) ∧
      (v = J₂ (shellAt m) → f =ᵐ[states] filled (Icc d e)) := by
  let : NullSingletonClass states := by unfold states; infer_instance
  obtain ⟨d,e,hd,hde,hU⟩ := upper_candidate hm
  have hs := shell_min_second hde.le (equal_first hf hU) hf.cap hf.integrable_second hU.integrable_second
  change moment 2 _ ≤ moment 2 _ at hs
  rw [hU.second,hf.second] at hs
  refine ⟨hs,d,e,hd,hde,hU,?_⟩
  intro hv
  subst v
  exact Rigidity.min_second_rigid hd hde states_pos (equal_two hf hU) hf.cap

end FreeStreaming.PauliPhysical
