import FreeStreamingBounds.ShellGeometry

open Set Real
noncomputable section
namespace FreeStreaming.ShellGeometry

def J₂ (x : ℝ) := (3/5:ℝ)*((x+1)^(5/3:ℝ)-x^(5/3:ℝ))

private lemma Jzero : J 0 = 3/4 := by norm_num [J,Real.zero_rpow]

private def Jmap (x : Ici (0:ℝ)) : Ici (3/4:ℝ) :=
  ⟨J x, by rw [← Jzero]; exact shell_mean_strict.monotoneOn (by simp) x.2 x.2⟩

private def shellIso : Ici (0:ℝ) ≃o Ici (3/4:ℝ) :=
  StrictMono.orderIsoOfSurjective Jmap
    (fun x y h => shell_mean_strict x.2 y.2 h)
    (fun y => by
      obtain ⟨x,⟨hx,heq⟩,_⟩ := unique_shell_mean y y.2
      exact ⟨⟨x,hx⟩,Subtype.ext heq⟩)

def shellAt (m : ℝ) : ℝ := (shellIso.symm ⟨max (3/4) m, (show (3/4:ℝ) ≤ max _ m from le_max_left _ _)⟩).val

@[fun_prop] lemma shellAt_cont : Continuous shellAt := by
  unfold shellAt
  exact continuous_subtype_val.comp (shellIso.symm.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk _))

lemma shellAt_spec (m : ℝ) (hm : 3/4 ≤ m) :
    0 ≤ shellAt m ∧ J (shellAt m) = m := by
  let y : Ici (3/4:ℝ) := ⟨max (3/4) m, (show (3/4:ℝ) ≤ max _ m from le_max_left _ _)⟩
  refine ⟨(shellIso.symm y).2,?_⟩
  have h := congrArg Subtype.val (shellIso.apply_symm_apply y)
  change J (shellAt m) = max (3/4) m at h
  rwa [max_eq_right hm] at h

lemma power_third (x : ℝ) (h : 0 ≤ x) (n : ℕ) :
    x^((n:ℝ)/3) = (x^(1/3:ℝ))^n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]; congr 1; ring

/-- A normalized filled shell has nonnegative variance. -/
theorem shell_variance {x : ℝ} (hx : 0 ≤ x) : (J x)^2 ≤ J₂ x := by
  let a := x^(1/3:ℝ)
  let b := (x+1)^(1/3:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : a ≤ b := Real.rpow_le_rpow hx (by linarith) (by norm_num)
  have hcub (z : ℝ) (hz : 0 ≤ z) : (z^(1/3:ℝ))^3 = z := by
    have := power_third z hz 3
    norm_num at this
    exact this.symm
  have hdiff : b^3-a^3=1 := by
    dsimp [a,b]; rw [hcub (x+1) (by positivity), hcub x hx]; ring
  have hpoly : 0 ≤ 16*(b^5-a^5)*(b^3-a^3)-15*(b^4-a^4)^2 := by
    let d := b-a
    have hd : 0 ≤ d := sub_nonneg.mpr hb
    calc 0 ≤ d^4*(20*a^4+40*a^3*d+28*a^2*d^2+8*a*d^3+d^4) := by positivity
         _ = _ := by dsimp [d]; ring
  rw [hdiff] at hpoly
  unfold J J₂
  have hf (z : ℝ) (hz : 0 ≤ z) : z^(4/3:ℝ)=(z^(1/3:ℝ))^4 := by
    simpa using power_third z hz 4
  have hf' (z : ℝ) (hz : 0 ≤ z) : z^(5/3:ℝ)=(z^(1/3:ℝ))^5 := by
    simpa using power_third z hz 5
  rw [hf (x+1) (by positivity),hf x hx,hf' (x+1) (by positivity),hf' x hx]
  change ((3/4:ℝ)*(b^4-a^4))^2 ≤ 3/5*(b^5-a^5)
  nlinarith only [hpoly]

def requested (m v : ℝ) := m*(1+v)^(4/3:ℝ)-(3/4:ℝ)*v^(4/3:ℝ)

private lemma requested_gt {m v : ℝ} (hm : 3/4 < m) (hv : 0 ≤ v) :
    J v < requested m v := by
  unfold J requested
  rw [add_comm v 1]
  have hp : 0 < (1+v)^(4/3:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  nlinarith [mul_pos (sub_pos.mpr hm) hp]

lemma requested_spec {m v : ℝ} (hm : 3/4 < m) (hv : 0 ≤ v) :
    v < shellAt (requested m v) ∧ J (shellAt (requested m v)) = requested m v := by
  have hlo : 3/4 ≤ J v := by rw [← Jzero]; exact shell_mean_strict.monotoneOn (by simp) hv hv
  have h := requested_gt hm hv
  obtain ⟨hx,heq⟩ := shellAt_spec _ (hlo.trans h.le)
  exact ⟨(shell_mean_strict.lt_iff_lt hv hx).mp (h.trans_eq heq.symm), heq⟩

def splitSecond (v x : ℝ) :=
  ((3/5:ℝ)*v^(5/3:ℝ) + J₂ x)/(1+v)^(5/3:ℝ)

private lemma second_large {m v : ℝ} (hm : 3/4 < m) (hv : 0 ≤ v) :
    (m-3/4)^2 * (1+v) ≤ splitSecond v (shellAt (requested m v)) := by
  obtain ⟨hgt,hj⟩ := requested_spec hm hv
  have hs := shell_variance (hv.trans hgt.le)
  rw [hj] at hs
  have hpos : 0 < 1+v := by linarith
  have h4 : 0 < (1+v)^(4/3:ℝ) := Real.rpow_pos_of_pos hpos _
  have h5 : 0 < (1+v)^(5/3:ℝ) := Real.rpow_pos_of_pos hpos _
  have hle := Real.rpow_le_rpow hv (show v ≤ 1+v by linarith) (by norm_num : 0≤(4/3:ℝ))
  have hlow : (m-3/4)*(1+v)^(4/3:ℝ) ≤ requested m v := by
    unfold requested; linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hm.le) h4.le) hlow 2
  have hscale : ((1+v)^(4/3:ℝ))^2 = (1+v)*(1+v)^(5/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    conv_rhs => lhs; rw [← Real.rpow_one (1+v)]
    rw [← Real.rpow_add hpos]; norm_num
  rw [mul_pow,hscale] at hsq
  unfold splitSecond
  apply (le_div_iff₀ h5).2
  nlinarith [hsq, Real.rpow_nonneg hv (5/3:ℝ)]

theorem split_exists {m M₂ : ℝ} (hm : 3/4 < m) (hM : J₂ (shellAt m) < M₂) :
    ∃ v x : ℝ, 0 < v ∧ v < x ∧
      ((3/4:ℝ)*v^(4/3:ℝ) + J x)/(1+v)^(4/3:ℝ) = m ∧ splitSecond v x = M₂ := by
  let S := fun v => splitSecond v (shellAt (requested m v))
  have hS0 : S 0 = J₂ (shellAt m) := by
    norm_num [S,splitSecond,requested,Real.zero_rpow]
  let V := max 0 (M₂/(m-3/4)^2)
  have hV : 0 ≤ V := le_max_left _ _
  have hk : 0 < (m-3/4)^2 := sq_pos_of_pos (sub_pos.mpr hm)
  have hMV : M₂ ≤ S V := by
    have h := (div_le_iff₀ hk).1 (le_max_right 0 (M₂/(m-3/4)^2))
    exact (show M₂ ≤ (m-3/4)^2*(1+V) by nlinarith).trans (second_large hm hV)
  have hc : ContinuousOn S (Icc 0 V) := by
    unfold S splitSecond requested J₂
    apply ContinuousOn.div
    · apply Continuous.continuousOn; fun_prop (disch := norm_num)
    · apply Continuous.continuousOn; fun_prop (disch := norm_num)
    · intro x hx; exact (Real.rpow_pos_of_pos (by linarith [hx.1]) _).ne'
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc hV hc
    (show M₂ ∈ Icc (S 0) (S V) from ⟨hS0 ▸ hM.le,hMV⟩)
  obtain ⟨hgt,hj⟩ := requested_spec hm hv.1
  have hv' : 0 < v := by
    rcases eq_or_lt_of_le hv.1 with e|h; · subst v; linarith
    exact h
  refine ⟨v,_,hv',hgt,?_,heq⟩
  rw [hj]; unfold requested
  apply (div_eq_iff (Real.rpow_pos_of_pos (by linarith : 0 < 1+v) _).ne').2
  ring

theorem filled_radii_exist {m M₂ : ℝ} (hm : 3/4 < m) (hM : J₂ (shellAt m) < M₂) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧
      (∫ r in (0:ℝ)..a, 3*r^2)+(∫ r in b..c, 3*r^2) = 1 ∧
      (∫ r in (0:ℝ)..a, 3*r^3)+(∫ r in b..c, 3*r^3) = m ∧
      (∫ r in (0:ℝ)..a, 3*r^4)+(∫ r in b..c, 3*r^4) = M₂ := by
  obtain ⟨v,x,hv,hx,hmom,hsec⟩ := split_exists hm hM
  let d := 1+v
  have hd : 0 < d := by dsimp [d]; linarith
  let rad := fun z : ℝ => (z/d)^(1/3:ℝ)
  have hpos : 0 < rad v := Real.rpow_pos_of_pos (div_pos hv hd) _
  have hinc (z w : ℝ) (hz : 0 ≤ z) (hzw : z < w) : rad z < rad w :=
    Real.rpow_lt_rpow (div_nonneg hz hd.le) ((div_lt_div_iff_of_pos_right hd).2 hzw) (by norm_num)
  have hrad (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
      rad z ^ n = z^((n:ℝ)/3) / d^((n:ℝ)/3) := by
    rw [← Real.div_rpow hz hd.le]
    exact (power_third (z/d) (div_nonneg hz hd.le) n).symm
  have hcub (z : ℝ) (hz : 0 ≤ z) : rad z ^ 3 = z/d := by simpa using hrad z hz 3
  have hx0 := hv.le.trans hx.le
  have hp : 0 ≤ x+1 := by linarith
  refine ⟨rad v,rad x,rad (x+1),hpos,hinc _ _ hv.le hx,hinc _ _ hx0 (by linarith),?_,?_,?_⟩
  · rw [shell_integral 0 (rad v) 0,shell_integral (rad x) (rad (x+1)) 0]
    norm_num
    rw [hcub v hv.le, hcub (x+1) hp,hcub x hx0]
    field_simp [hd.ne']
    dsimp [d]; ring
  · rw [shell_integral 0 (rad v) 1,shell_integral (rad x) (rad (x+1)) 1]
    norm_num
    have h4 (z : ℝ) (hz : 0 ≤ z) : rad z^4 = z^(4/3:ℝ)/d^(4/3:ℝ) := by simpa using hrad z hz 4
    rw [h4 v hv.le,h4 (x+1) hp,h4 x hx0]
    rw [← hmom]; unfold J
    change _ = ((3/4:ℝ)*v^(4/3:ℝ)+_)/d^(4/3:ℝ)
    ring
  · rw [shell_integral 0 (rad v) 2,shell_integral (rad x) (rad (x+1)) 2]
    norm_num
    have h5 (z : ℝ) (hz : 0 ≤ z) : rad z^5 = z^(5/3:ℝ)/d^(5/3:ℝ) := by simpa using hrad z hz 5
    rw [h5 v hv.le,h5 (x+1) hp,h5 x hx0]
    rw [← hsec]; unfold splitSecond J₂
    change _ = ((3/5:ℝ)*v^(5/3:ℝ)+_)/d^(5/3:ℝ)
    ring

end FreeStreaming.ShellGeometry
