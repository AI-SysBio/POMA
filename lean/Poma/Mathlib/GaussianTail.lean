import Mathlib

/-!
# Half-line moments of the standard normal

Mathlib has the Gaussian integral over the whole line and the `gaussianReal` measure, but
not the **half-line first moment**, which is what expected-shortfall / expected-improvement
computations need. This file supplies

* `integral_Ioi_mul_exp_neg_half_sq` — `∫_{u>a} u e^{-u²/2} du = e^{-a²/2}`, by exhibiting
  `-e^{-u²/2}` as an antiderivative and using
  `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`;
* `integral_Ioi_stdNormalPdf` — the upper tail equals the lower tail at the reflected
  point, `∫_{u>a} φ = ∫_{t ≤ -a} φ`.

Together they give the Gaussian positive-part identity
`E[(Z)₊] = σ φ(Δ/σ) - Δ Φ(-Δ/σ)` for `Z ~ N(-Δ, σ²)`.
-/

noncomputable section

open MeasureTheory Set Filter Real

namespace Poma

/-- `-e^{-u²/2}` is an antiderivative of `u ↦ u e^{-u²/2}`. -/
theorem hasDerivAt_neg_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) (x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-(2 * x ^ 1) / 2) x :=
    ((hasDerivAt_pow 2 x).neg).div_const 2
  have h2 := h1.exp.neg
  convert h2 using 1
  ring

/-- The integrand `u ↦ u e^{-u²/2}` is integrable. -/
theorem integrable_mul_exp_neg_half_sq :
    Integrable (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) := by
  have heq : (fun u : ℝ => u * Real.exp (-u ^ 2 / 2))
      = fun u : ℝ => u * Real.exp (-((1 : ℝ) / 2) * u ^ 2) := by
    funext u
    rw [show -u ^ 2 / 2 = -((1 : ℝ) / 2) * u ^ 2 by ring]
  rw [heq]
  exact integrable_mul_exp_neg_mul_sq (by norm_num)

/-- The Gaussian kernel `u ↦ e^{-u²/2}` is integrable. -/
theorem integrable_exp_neg_half_sq :
    Integrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) := by
  have heq : (fun u : ℝ => Real.exp (-u ^ 2 / 2))
      = fun u : ℝ => Real.exp (-((1 : ℝ) / 2) * u ^ 2) := by
    funext u
    rw [show -u ^ 2 / 2 = -((1 : ℝ) / 2) * u ^ 2 by ring]
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num)

/-- `e^{-u²/2} → 0` as `u → ∞`. -/
theorem tendsto_exp_neg_half_sq :
    Tendsto (fun u : ℝ => Real.exp (-u ^ 2 / 2)) atTop (nhds 0) := by
  have hsq : Tendsto (fun u : ℝ => u ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by norm_num)).atTop_div_const (by norm_num)
  have hneg : Tendsto (fun u : ℝ => -u ^ 2 / 2) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hsq
    exact h.congr fun u => by simp [Function.comp_apply, neg_div]
  exact Real.tendsto_exp_atBot.comp hneg

/-- **Half-line first moment of the Gaussian kernel**:
`∫_{u > a} u e^{-u²/2} du = e^{-a²/2}`. -/
theorem integral_Ioi_mul_exp_neg_half_sq (a : ℝ) :
    ∫ u in Ioi a, u * Real.exp (-u ^ 2 / 2) = Real.exp (-a ^ 2 / 2) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun u : ℝ => -Real.exp (-u ^ 2 / 2))
    (f' := fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) (a := a) (m := 0)
    (hasDerivAt_neg_exp_neg_half_sq a).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_neg_exp_neg_half_sq x)
    integrable_mul_exp_neg_half_sq.integrableOn
    (by simpa using tendsto_exp_neg_half_sq.neg)
  rw [h]
  ring

/-- **Gaussian tail reflection**: the upper tail at `a` equals the lower tail at `-a`. -/
theorem integral_Ioi_stdNormalPdf (a : ℝ) :
    ∫ u in Ioi a, Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      = ∫ t in Iic (-a), Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rw [← integral_comp_neg_Ioi a
    (fun t : ℝ => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  congr 2
  ring

/-- The standard normal density integrates to `1`. -/
theorem integral_stdNormalPdf_eq_one :
    ∫ x : ℝ, Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) = 1 := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have heq : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      = fun x : ℝ => Real.exp (-x ^ 2 / 2) := by
    funext x
    rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  have h : ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
    rw [← heq, integral_gaussian,
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  rw [integral_div, h, div_self (ne_of_gt hpi)]

/-! ## Affine substitution on a half-line

Mathlib has `integral_comp_mul_left` and `integral_comp_add_right` for integrals over the
whole line, and `integral_comp_neg_Ioi`, but no affine substitution for a half-line
integral. Routing through the indicator function supplies it. -/

/-- **Affine substitution in a half-line integral**: for `s > 0`,
`∫_{y ≥ a} g = s ∫_{u ≥ (a-c)/s} g(su + c)`. -/
theorem setIntegral_Ici_comp_affine (g : ℝ → ℝ) (c s a : ℝ) (hs : 0 < s) :
    ∫ y in Ici a, g y = s * ∫ u in Ici ((a - c) / s), g (s * u + c) := by
  have himg : (fun u => s * u + c) '' Ici ((a - c) / s) = Ici a := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [div_le_iff₀ hs] at hu
      linarith
    · intro hy
      refine ⟨(y - c) / s, div_le_div_of_nonneg_right (by linarith) hs.le, ?_⟩
      field_simp
      ring
  have hderiv : ∀ u ∈ Ici ((a - c) / s),
      HasDerivWithinAt (fun u => s * u + c) s (Ici ((a - c) / s)) u := by
    intro u _
    have h : HasDerivAt (fun u : ℝ => s * u + c) (s * 1) u := by
      simpa using ((hasDerivAt_id u).const_mul s).add_const c
    simpa using h.hasDerivWithinAt
  have hinj : Set.InjOn (fun u => s * u + c) (Ici ((a - c) / s)) := by
    intro p _ q _ h
    simp only at h
    exact mul_left_cancel₀ (ne_of_gt hs) (by linarith : s * p = s * q)
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ici hderiv hinj g
  rw [himg] at h
  rw [h]
  simp only [abs_of_pos hs, smul_eq_mul]
  exact integral_const_mul s _

/-- **A shifted and scaled Gaussian half-line integral is a standard normal CDF value.** -/
theorem integral_Ici_gaussian_shift (c s a : ℝ) (hs : 0 < s) :
    ∫ y in Ici a, Real.exp (-(y - c) ^ 2 / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi))
      = ∫ u in Iic ((c - a) / s), Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  rw [setIntegral_Ici_comp_affine
    (fun y => Real.exp (-(y - c) ^ 2 / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi)))
    c s a hs]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinner : ∀ u : ℝ,
      Real.exp (-(s * u + c - c) ^ 2 / (2 * s ^ 2)) / (s * Real.sqrt (2 * Real.pi))
        = s⁻¹ * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
    intro u
    rw [show s * u + c - c = s * u by ring,
      show -(s * u) ^ 2 / (2 * s ^ 2) = -u ^ 2 / 2 by
        field_simp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ici fun u _ => hinner u,
    integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs), one_mul,
    integral_Ici_eq_integral_Ioi, integral_Ioi_stdNormalPdf,
    show -((a - c) / s) = (c - a) / s by ring]

end Poma
