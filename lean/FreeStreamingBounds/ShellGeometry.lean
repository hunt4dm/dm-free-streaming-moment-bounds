import Mathlib

open Set MeasureTheory
noncomputable section
namespace FreeStreaming.ShellGeometry

def J (x : ℝ) : ℝ := (3/4)*((x+1)^(4/3:ℝ)-x^(4/3:ℝ))

/-- Zeroth, first and second shell moments are obtained by substituting k=0,1,2. -/
theorem shell_integral (a b : ℝ) (k : ℕ) :
    (∫ r in a..b, 3*r^(k+2)) = 3*(b^(k+3)-a^(k+3))/(k+3:ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

private theorem J_cont : Continuous J := by
  unfold J; fun_prop (disch := norm_num)

theorem shell_mean_strict : StrictMonoOn J (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) J_cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have h₁ := ((hasDerivAt_id x).add_const 1).rpow_const (p := (4/3:ℝ))
    (Or.inl (by dsimp; positivity))
  have h₂ := (hasDerivAt_id x).rpow_const (p := (4/3:ℝ)) (Or.inl hx0.ne')
  have H := ((h₁.sub h₂).const_mul (3/4:ℝ)).deriv
  change deriv (fun y : ℝ => (3/4)*((y+1)^(4/3:ℝ)-y^(4/3:ℝ))) x > 0
  simp only [id_eq, Pi.sub_apply] at H
  rw [H]
  have hlt := Real.rpow_lt_rpow hx0.le (show x < x+1 by linarith)
      (show 0 < (4/3:ℝ)-1 by norm_num)
  linarith

private theorem fourth (x : ℝ) (hx : 0 ≤ x) :
    x^(4/3:ℝ) = (x^(3⁻¹:ℝ))^4 := by
  convert (Real.rpow_mul_natCast hx (3⁻¹:ℝ) 4) using 2; norm_num

theorem shell_radii (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, a < b ∧ b^3-a^3=1 ∧ J (a^3)=(3/4)*(b^4-a^4) ∧ a ≤ J (a^3) := by
  let b := (a^3+1)^(3⁻¹:ℝ)
  have hp : 0 < a^3+1 := by positivity
  have hb : 0 ≤ b := Real.rpow_nonneg hp.le _
  have hb3 : b^3=a^3+1 := Real.rpow_inv_natCast_pow hp.le (by decide : (3:ℕ) ≠ 0)
  have hab : a < b := by
    by_contra! h
    have hpow := pow_le_pow_left₀ hb h 3
    linarith
  have hJ : J (a^3)=(3/4)*(b^4-a^4) := by
    unfold J
    have hr : (a^3)^(3⁻¹:ℝ) = a := Real.pow_rpow_inv_natCast ha (by decide : (3:ℕ)≠0)
    rw [fourth _ hp.le,fourth _ (pow_nonneg ha 3),hr]
  refine ⟨b,hab,by linarith,hJ,?_⟩
  rw [hJ]
  nlinarith [sq_nonneg (b-a),mul_nonneg (sq_nonneg (b-a))
    (show 0 ≤ 3*b^2+2*a*b+a^2 by positivity),
    congrArg (fun k : ℝ => 4*a*k) hb3]

/-- Every normalized mean above the ball mean has precisely one unit-mass shell. -/
theorem unique_shell_mean (m : ℝ) (hm : 3/4 ≤ m) :
    ∃! x : ℝ, 0 ≤ x ∧ J x = m := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨_,_,_,_,hle⟩ := shell_radii m hm0
  have hzero : J 0=3/4 := by norm_num [J,Real.zero_rpow]
  obtain ⟨x,hx,hxm⟩ := intermediate_value_Icc (pow_nonneg hm0 3)
    J_cont.continuousOn (show m ∈ Icc (J 0) (J (m^3)) from ⟨hzero ▸ hm,hle⟩)
  exact ⟨x,⟨hx.1,hxm⟩,fun y hy =>
    shell_mean_strict.injOn hy.1 hx.1 (hy.2.trans hxm.symm)⟩

end FreeStreaming.ShellGeometry
