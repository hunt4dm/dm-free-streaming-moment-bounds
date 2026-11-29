import FreeStreamingBounds.Distance

open Filter Set MeasureTheory
open scoped ENNReal Topology
namespace FreeStreaming.Distance
open Kernel Sharpness
noncomputable section

def twoAtoms (p x y : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1-p)) • Measure.dirac x + (ENNReal.ofReal p) • Measure.dirac y

theorem twoAtoms_prob {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    IsProbabilityMeasure (twoAtoms p x y) := by
  constructor
  simp [twoAtoms, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp]

private theorem scaled_dirac_int (p x : ℝ) (F : ℝ → ℝ) :
    Integrable F (ENNReal.ofReal p • Measure.dirac x) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem twoAtoms_integrable (p x y : ℝ) (F : ℝ → ℝ) : Integrable F (twoAtoms p x y) :=
  (scaled_dirac_int (1-p) x F).add_measure (scaled_dirac_int p y F)

theorem twoAtoms_integral {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) (F : ℝ → ℝ) :
    (∫ t, F t ∂twoAtoms p x y) = (1-p)*F x + p*F y := by
  rw [twoAtoms,integral_add_measure (scaled_dirac_int (1-p) x F) (scaled_dirac_int p y F)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]

theorem twoAtoms_nonnegative (p : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᵐ t ∂twoAtoms p x y, 0 ≤ t := by
  apply ae_add_measure_iff.mpr
  exact ⟨Measure.ae_smul_measure (by simpa using hx) _,Measure.ae_smul_measure (by simpa using hy) _⟩

def distances (A : ℝ) (W : ℝ → ℝ) (μ B : ℝ) : Set ℝ :=
  {d | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, 0 ≤ x) ∧
    Integrable (fun x : ℝ => x) P ∧ Integrable (fun x : ℝ => x^2) P ∧
    (∫ x, x ∂P) = μ ∧ (∫ x : ℝ, x^2 ∂P) = B*μ^2 ∧ (∫ x, path A W x ∂P) = d}

private theorem twoAtoms_value {A μ B p x y : ℝ} {W : ℝ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (em : (1-p)*x+p*y=μ) (es : (1-p)*x^2+p*y^2=B*μ^2) :
    (1-p)*path A W x + p*path A W y ∈ distances A W μ B := by
  refine ⟨twoAtoms p x y,twoAtoms_prob hp hp' x y,twoAtoms_nonnegative p hx hy,
    twoAtoms_integrable _ _ _ _,twoAtoms_integrable _ _ _ _,?_,?_,twoAtoms_integral hp hp' _ _ _⟩
  · exact (twoAtoms_integral hp hp' x y id).trans em
  · exact (twoAtoms_integral hp hp' x y (fun t => t^2)).trans es

theorem physical_extrema {A : ℝ} (hA : 0 < A) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hpos : ∀ a ∈ Ioo 0 A, 0 < W a)
    (hm : AntitoneOn (fun a => W a/a) (Ioo 0 A))
    {μ B : ℝ} (hμ : 0 < μ) (hB : 1 ≤ B) :
    IsLeast (distances A W μ B) (path A W (B*μ)/B) ∧
    IsLUB (distances A W μ B) (path A W μ) ∧
    (path A W μ ∈ distances A W μ B ↔ B=1) := by
  have bounds {v : ℝ} (hv : v ∈ distances A W μ B) :
      path A W (B*μ)/B ≤ v ∧ v ≤ path A W μ ∧ (1 < B → v < path A W μ) := by
    obtain ⟨P,hprob,hp,h1,h2,emean,es,rfl⟩ := hv
    let := hprob
    have h := physical_bounds hA hW hpos hm P hμ hB hp h1 h2 emean es
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  have lo : path A W (B*μ)/B ∈ distances A W μ B := by
    obtain ⟨hnode,hp,hp',e1,e2,ed⟩ := lower_law μ B hμ hB _ (path_zero A W)
    rw [← ed]
    exact twoAtoms_value hp hp' le_rfl hnode e1 e2
  have max_iff : path A W μ ∈ distances A W μ B ↔ B=1 := by
    constructor
    · intro h
      by_contra! hn
      exact (lt_irrefl _) ((bounds h).2.2 (lt_of_le_of_ne hB hn.symm))
    · rintro rfl
      simpa using lo
  refine ⟨⟨lo,fun v hv => (bounds hv).1⟩,⟨fun v hv => (bounds hv).2.1,?_⟩,max_iff⟩
  intro C hC
  rcases hB.eq_or_lt with e | hB'
  · exact hC (max_iff.mpr e.symm)
  let v := (B-1)*μ^2
  have hv : 0 < v := mul_pos (sub_pos.mpr hB') (sq_pos_of_pos hμ)
  have hk (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ path A W x ∧ path A W x ≤ ∫ a in Ioo 0 A, ‖W a‖ := by
    refine ⟨?_,(le_abs_self _).trans (path_bounded _ _ _ hW)⟩
    unfold path
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with a ha
    exact mul_nonneg (hpos a ha).le (by unfold velocity rad; positivity)
  apply le_of_tendsto (tail_limit μ v _ hμ hv _ (path_continuous hW).continuousAt hk)
  have htμ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < μ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hμ)
  filter_upwards [self_mem_nhdsWithin, htμ] with t ht ht'
  have ht0 : 0 < t := ht
  obtain ⟨hx,_,hy,hp,hp',em,es⟩ := tail_law μ v t hv ht0 ht'.le
  exact hC (twoAtoms_value hp.le hp'.le hx (hμ.trans hy).le em
    (es.trans (by dsimp [v]; ring)))

theorem distances_mix {A μ B p u v : ℝ} {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : u ∈ distances A W μ B) (hv : v ∈ distances A W μ B) :
    (1-p)*u+p*v ∈ distances A W μ B := by
  obtain ⟨P,pi,pp,p1,p2,pm,ps,pu⟩ := hu
  obtain ⟨Q,qi,qp,q1,q2,qm,qs,qv⟩ := hv
  let := pi
  let := qi
  let R := ENNReal.ofReal (1-p) • P + ENNReal.ofReal p • Q
  have hr : IsProbabilityMeasure R := by
    constructor
    simp [R,Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp') hp]
  have inte {F : ℝ → ℝ} (iP : Integrable F P) (iQ : Integrable F Q) :
      Integrable F R ∧ (∫ x, F x ∂ R) = (1-p)*(∫ x, F x ∂P)+p*(∫ x, F x ∂Q) := by
    have ia := iP.smul_measure (c:=ENNReal.ofReal (1-p)) ENNReal.ofReal_ne_top
    have ib := iQ.smul_measure (c:=ENNReal.ofReal p) ENNReal.ofReal_ne_top
    refine ⟨ia.add_measure ib,?_⟩
    dsimp only [R]
    rw [integral_add_measure ia ib]
    simp [integral_smul_measure, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]
  obtain ⟨r1,e1⟩ := inte p1 q1
  obtain ⟨r2,e2⟩ := inte p2 q2
  have ki (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable (path A W) m :=
    Integrable.of_bound (path_continuous hW).aestronglyMeasurable _
      (ae_of_all _ (fun x => path_bounded A W x hW))
  refine ⟨R,hr,ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure pp _,Measure.ae_smul_measure qp _⟩,r1,r2,?_,?_,?_⟩
  · rw [e1,pm,qm]; ring
  · rw [e2,ps,qs]; ring
  · rw [(inte (ki P) (ki Q)).2,pu,qv]

theorem physical_values {A : ℝ} (hA : 0 < A) {W : ℝ → ℝ}
    (hW : IntegrableOn W (Ioo 0 A)) (hpos : ∀ a ∈ Ioo 0 A, 0 < W a)
    (hm : AntitoneOn (fun a => W a/a) (Ioo 0 A))
    {μ B : ℝ} (hμ : 0 < μ) (hB : 1 ≤ B) :
    distances A W μ B = if B = 1 then {path A W μ} else Ico (path A W (B*μ)/B) (path A W μ) := by
  obtain ⟨lo,ub,max_iff⟩ := physical_extrema hA hW hpos hm hμ hB
  split_ifs with eq
  · subst B
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      exact le_antisymm (ub.1 hx) (by simpa using lo.2 hx)
    · rintro rfl; exact max_iff.mpr rfl
  · ext x
    constructor
    · intro hx
      refine ⟨lo.2 hx,lt_of_le_of_ne (ub.1 hx) ?_⟩
      rintro rfl
      exact eq (max_iff.mp hx)
    · rintro ⟨hl,hu⟩
      obtain ⟨y,hy,hxy⟩ : ∃ y ∈ distances A W μ B, x < y := by
        by_contra! h
        exact hu.not_ge (ub.2 h)
      let L := path A W (B*μ)/B
      change L ≤ x at hl
      let p := (x-L)/(y-L)
      have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hxy.le))
      have hd := sub_pos.mpr (hl.trans_lt hxy)
      have hp' : p ≤ 1 := (div_le_one hd).mpr (by linarith)
      have he : (1-p)*L + p*y = x := by
        dsimp [p]; field_simp [hd.ne']; ring
      rw [←he]
      exact distances_mix hW hp hp' lo.1 hy

end
end FreeStreaming.Distance
