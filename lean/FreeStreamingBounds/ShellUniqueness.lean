import FreeStreamingBounds.ShellExistence

open Set Filter Real
open scoped Topology
noncomputable section
namespace FreeStreaming.ShellGeometry

private lemma differentiable_inverse {y : ℝ} (hy : 3/4 < y) : DifferentiableAt ℝ shellAt y := by
  obtain ⟨hx,he⟩ := shellAt_spec y hy.le
  have hx' : 0 < shellAt y := by
    rcases eq_or_lt_of_le hx with e|h
    · rw [←e] at he
      norm_num [J,Real.zero_rpow] at he
      linarith
    exact h
  let x := shellAt y
  have h1 := ((hasDerivAt_id x).add_const 1).rpow_const (p := (4/3:ℝ))
    (Or.inl (show (id x + 1) ≠ 0 by dsimp [x]; linarith))
  have h2 := (hasDerivAt_id x).rpow_const (p := (4/3:ℝ)) (Or.inl hx'.ne')
  have hJ := (h1.sub h2).const_mul (3/4:ℝ)
  have hp := Real.rpow_lt_rpow hx (show x < x+1 by linarith) (by norm_num : 0 < (4/3:ℝ)-1)
  have hn : (3/4:ℝ)*((1*(4/3)*(x+1)^((4/3:ℝ)-1))-(1*(4/3)*x^((4/3:ℝ)-1))) ≠ 0 := by linarith
  apply (HasDerivAt.of_local_left_inverse shellAt_cont.continuousAt hJ ?_ ?_).differentiableAt
  · exact hn
  · filter_upwards [lt_mem_nhds hy] with z hz using (shellAt_spec _ hz.le).2

private def inner (v : ℝ) := v/(1+v)
private def mid (m v : ℝ) := shellAt (requested m v)/(1+v)
private def outer (m v : ℝ) := (shellAt (requested m v)+1)/(1+v)
private def moment (p : ℝ) (v b c : ℝ) := (v^p+c^p-b^p)/p

private lemma coordinates {m v : ℝ} (hm : 3/4 < m) (hv : 0 < v) :
    0 < inner v ∧ inner v < mid m v ∧ mid m v < outer m v ∧
    inner v + outer m v - mid m v = 1 ∧
    moment (4/3) (inner v) (mid m v) (outer m v) = m ∧
    moment (5/3) (inner v) (mid m v) (outer m v) = splitSecond v (shellAt (requested m v)) := by
  obtain ⟨hx,he⟩ := requested_spec hm hv.le
  have hd : 0 < 1+v := by linarith
  have hh := hv.trans hx
  refine ⟨div_pos hv hd, (div_lt_div_iff_of_pos_right hd).2 hx,
    (div_lt_div_iff_of_pos_right hd).2 (by linarith), ?_,?_,?_⟩
  · unfold inner mid outer; field_simp
    ring
  · unfold moment inner mid outer
    rw [Real.div_rpow hv.le hd.le,Real.div_rpow (by positivity) hd.le,Real.div_rpow hh.le hd.le]
    change (3/4:ℝ)*((shellAt (requested m v)+1)^(4/3:ℝ) - (shellAt (requested m v))^(4/3:ℝ)) = m*(1+v)^(4/3:ℝ)-(3/4:ℝ)*v^(4/3:ℝ) at he
    have h4 := (Real.rpow_pos_of_pos hd (4/3:ℝ)).ne'
    field_simp
    nlinarith only [he]
  · unfold moment inner mid outer splitSecond J₂
    rw [Real.div_rpow hv.le hd.le,Real.div_rpow (by positivity) hd.le,Real.div_rpow hh.le hd.le]
    ring

private lemma moment_deriv {a b c : ℝ → ℝ} {a' b' c' v : ℝ}
    (ha : HasDerivAt a a' v) (hb : HasDerivAt b b' v) (hc : HasDerivAt c c' v)
    (ha0 : 0 < a v) (hb0 : 0 < b v) (hc0 : 0 < c v)
    {p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun t => moment p (a t) (b t) (c t))
      ((a v)^(p-1)*a' + (c v)^(p-1)*c' - (b v)^(p-1)*b') v := by
  unfold moment
  convert (((ha.rpow_const (p := p) (Or.inl ha0.ne')).add
    (hc.rpow_const (p := p) (Or.inl hc0.ne'))).sub
    (hb.rpow_const (p := p) (Or.inl hb0.ne'))).div_const p using 1
  all_goals try rfl
  field_simp

theorem splitSecond_strict {m : ℝ} (hm : 3/4 < m) :
    StrictMonoOn (fun v => splitSecond v (shellAt (requested m v))) (Ioi 0) := by
  have hd (v : ℝ) (hv : 0 < v) :
      ∃ D, 0 < D ∧ HasDerivAt (fun t => splitSecond t (shellAt (requested m t))) D v := by
    obtain ⟨ha,hab,hbc,_,_,_⟩ := coordinates hm hv
    have hb := ha.trans hab
    have hc := hb.trans hbc
    have hv1 : 0 < 1+v := by linarith
    have hx := (requested_spec hm hv.le).1
    have hy : 3/4 < requested m v := by
      have h : J 0 < J (shellAt (requested m v)) := shell_mean_strict (by simp)
        ((hv.trans hx).le) (hv.trans hx)
      rw [(requested_spec hm hv.le).2] at h
      norm_num [J,Real.zero_rpow] at h ⊢
      linarith [h]
    have hi := differentiable_inverse hy
    have hreq : DifferentiableAt ℝ (requested m) v := by
      unfold requested; fun_prop (disch := first | positivity | norm_num)
    have hX := hi.comp v hreq
    have hmid : DifferentiableAt ℝ (mid m) v := by
      unfold mid; apply hX.div (by fun_prop) hv1.ne'
    have hout : DifferentiableAt ℝ (outer m) v := by
      unfold outer; apply (hX.add_const 1).div (by fun_prop) hv1.ne'
    let b' := deriv (mid m) v
    let c' := deriv (outer m) v
    let a' := 1/(1+v)^2
    have ha' : HasDerivAt inner a' v := by
      unfold inner
      convert (hasDerivAt_id v).div ((hasDerivAt_const v (1:ℝ)).add (hasDerivAt_id v)) hv1.ne' using 1
      all_goals try rfl
      dsimp [a']
      ring
    have hb' : HasDerivAt (mid m) b' v := hmid.hasDerivAt
    have hc' : HasDerivAt (outer m) c' v := hout.hasDerivAt
    have hder0 := (ha'.add hc').sub hb'
    have z0 : a'+c'-b'=0 := by
      have hh := hder0.congr_of_eventuallyEq (f₁ := fun _ => 1) (by
        filter_upwards [lt_mem_nhds hv] with t ht using (coordinates hm ht).2.2.2.1.symm)
      simpa using hh.deriv.symm
    have hder1 := moment_deriv ha' hb' hc' ha hb hc (by norm_num : (4/3:ℝ)≠0)
    have z1 := (hder1.congr_of_eventuallyEq (f₁ := fun _ => m) (by
      filter_upwards [lt_mem_nhds hv] with t ht using (coordinates hm ht).2.2.2.2.1.symm)).deriv
    rw [deriv_const, show (4/3:ℝ)-1=1/3 by norm_num] at z1
    let a := (inner v)^(1/3:ℝ)
    let b := (mid m v)^(1/3:ℝ)
    let c := (outer m v)^(1/3:ℝ)
    change 0 = a*a'+c*c'-b*b' at z1
    have hab' : a < b := Real.rpow_lt_rpow ha.le hab (by norm_num)
    have hbc' : b < c := Real.rpow_lt_rpow hb.le hbc (by norm_num)
    have hder2 := moment_deriv ha' hb' hc' ha hb hc (by norm_num : (5/3:ℝ)≠0)
    rw [show (5/3:ℝ)-1=2/3 by norm_num] at hder2
    have hs2 (y : ℝ) (hy : 0 ≤ y) : y^(2/3:ℝ)=(y^(1/3:ℝ))^2 := by simpa using power_third y hy 2
    rw [hs2 _ ha.le,hs2 _ hc.le,hs2 _ hb.le] at hder2
    change HasDerivAt _ (a^2*a'+c^2*c'-b^2*b') v at hder2
    have hVal : a^2*a'+c^2*c'-b^2*b' = a'*(b-a)*(c-a) := by
      linear_combination -b*c*z0 -(b+c)*z1
    rw [hVal] at hder2
    have hap : 0 < a' := by dsimp [a']; positivity
    refine ⟨_,mul_pos (mul_pos hap (sub_pos.mpr hab')) (sub_pos.mpr (hab'.trans hbc')),?_⟩
    apply hder2.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hv] with t ht using (coordinates hm ht).2.2.2.2.2.symm
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun v hv => (hd v hv).choose_spec.2.continuousAt.continuousWithinAt
  · intro v hv
    rw [isOpen_Ioi.interior_eq] at hv
    obtain ⟨D,hD,hf⟩ := hd v hv
    rwa [hf.deriv]

/-- Uniqueness in the same normalized coordinates as split_exists. -/
theorem split_unique {m v x w y : ℝ} (hm : 3/4 < m) (hv : 0 < v) (hw : 0 < w)
    (hx : v < x) (hy : w < y)
    (mx : ((3/4:ℝ)*v^(4/3:ℝ)+J x)/(1+v)^(4/3:ℝ) = m)
    (my : ((3/4:ℝ)*w^(4/3:ℝ)+J y)/(1+w)^(4/3:ℝ) = m)
    (hs : splitSecond v x = splitSecond w y) : v=w ∧ x=y := by
  have coord (a z : ℝ) (ha : 0 < a) (hz : a < z)
      (h : ((3/4:ℝ)*a^(4/3:ℝ)+J z)/(1+a)^(4/3:ℝ)=m) :
      z=shellAt (requested m a) := by
    obtain ⟨hz',hj⟩ := requested_spec hm ha.le
    apply shell_mean_strict.injOn (ha.trans hz).le (ha.trans hz').le
    rw [hj]; unfold requested
    have hn := (Real.rpow_pos_of_pos (show 0<1+a by linarith) (4/3:ℝ)).ne'
    linarith [(div_eq_iff hn).1 h]
  have h1 := coord _ _ hv hx mx
  have h2 := coord _ _ hw hy my
  rw [h1,h2] at hs
  have h3 := (splitSecond_strict hm).injOn hv hw hs
  exact ⟨h3,by simpa [h3] using h1.trans (h3 ▸ h2).symm⟩

private theorem cube_power (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (a^3)^((n:ℝ)/3) = a^n := by
  rw [power_third _ (pow_nonneg ha 3) n]
  have h : (a^3)^(1/3:ℝ)=a := by
    simpa [one_div] using Real.pow_rpow_inv_natCast ha (by decide : (3:ℕ)≠0)
  rw [h]

private theorem physical_shape {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hn : a^3+c^3-b^3=1) :
    ∃ v x : ℝ, 0<v ∧ v<x ∧
      v/(1+v)=a^3 ∧ x/(1+v)=b^3 ∧ (x+1)/(1+v)=c^3 ∧
      ((3/4:ℝ)*v^(4/3:ℝ)+J x)/(1+v)^(4/3:ℝ) = 3/4*(a^4+c^4-b^4) ∧
      splitSecond v x = 3/5*(a^5+c^5-b^5) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  let d := c^3-b^3
  have hd : 0<d := sub_pos.mpr (pow_lt_pow_left₀ hbc hb.le (by decide))
  let v := a^3/d
  let x := b^3/d
  have hv : 0<v := div_pos (pow_pos ha 3) hd
  have hx : v<x := (div_lt_div_iff_of_pos_right hd).2 (pow_lt_pow_left₀ hab ha.le (by decide))
  have hden : 1+v=1/d := by
    dsimp only [v]; field_simp
    dsimp [d]; linarith
  have va : v/(1+v)=a^3 := by rw [hden]; dsimp [v]; field_simp
  have xb : x/(1+v)=b^3 := by rw [hden]; dsimp [x]; field_simp
  have xc : (x+1)/(1+v)=c^3 := by
    rw [hden]; dsimp [x]; field_simp; dsimp [d]; ring
  have hp (p : ℝ) :
    (v^p+(x+1)^p-x^p)/(1+v)^p = (a^3)^p + (c^3)^p - (b^3)^p := by
    rw [←va,←xb,←xc,Real.div_rpow hv.le (by positivity),
      Real.div_rpow (by linarith : 0≤x+1) (by positivity),Real.div_rpow (hv.trans hx).le (by positivity)]
    ring
  have p4 := hp (4/3:ℝ)
  have p5 := hp (5/3:ℝ)
  have h₄ (z : ℝ) (hz : 0 ≤ z) : (z^3)^(4/3:ℝ)=z^4 := by simpa using cube_power z hz 4
  have h₅ (z : ℝ) (hz : 0 ≤ z) : (z^3)^(5/3:ℝ)=z^5 := by simpa using cube_power z hz 5
  rw [h₄ _ ha.le,h₄ _ hc.le,h₄ _ hb.le] at p4
  rw [h₅ _ ha.le,h₅ _ hc.le,h₅ _ hb.le] at p5
  refine ⟨v,x,hv,hx,va,xb,xc,?_,?_⟩
  · rw [←p4]; unfold J; ring
  · rw [←p5]; unfold splitSecond J₂; ring

theorem filled_radii_unique {a b c d e f m : ℝ} (hm : 3/4 < m)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hd : 0 < d) (hde : d < e) (hef : e < f)
    (hvol : a^3+c^3-b^3 = 1) (hvol' : d^3+f^3-e^3 = 1)
    (hme : 3/4*(a^4+c^4-b^4) = m) (hme' : 3/4*(d^4+f^4-e^4) = m)
    (hsq : a^5+c^5-b^5 = d^5+f^5-e^5) : a = d ∧ b = e ∧ c = f :=  by
  obtain ⟨v,x,hv,hx,va,xb,xc,mx,sx⟩ := physical_shape ha hab hbc hvol
  obtain ⟨w,y,hw,hy,wd,ye,yf,my,sy⟩ := physical_shape hd hde hef hvol'
  obtain ⟨vw,xy⟩ := split_unique hm hv hw hx hy (mx.trans hme) (my.trans hme')
    (sx.trans ((congrArg (fun t : ℝ => (3/5:ℝ)*t) hsq).trans sy.symm))
  subst w; subst y
  exact ⟨(pow_left_inj₀ ha.le hd.le (by decide : (3:ℕ)≠0)).1 (va.symm.trans wd),
    (pow_left_inj₀ (ha.trans hab).le (hd.trans hde).le (by decide : (3:ℕ)≠0)).1 (xb.symm.trans ye),
    (pow_left_inj₀ (ha.trans (hab.trans hbc)).le (hd.trans (hde.trans hef)).le
      (by decide : (3:ℕ)≠0)).1 (xc.symm.trans yf)⟩

end FreeStreaming.ShellGeometry
