import Mathlib

/-!
# The scalar inequality behind Pinsker's inequality

Mathlib has `klFun x = x log x + 1 - x`, its convexity, and the data-processing
inequality for `klDiv`, but **not Pinsker's inequality**. The missing ingredient is the
sharp scalar bound

`(t log t - t + 1) * (2t + 4) ≥ 3 (t - 1)²`  for `t ≥ 0`,

equivalently `klFun t ≥ 3(t-1)²/(2t+4)`. Combined with Cauchy–Schwarz against the
reference density (using `∫ p · (2t+4)/3 = 2` when `t = q/p` and both densities
normalize), it yields `∫|q - p| ≤ √(2 KL(q ‖ p))`.

The proof is elementary calculus: the difference `F` has derivative `4 G` where
`G t = (t+1) log t - 2(t-1)`, and `G` is monotone because `G' t = log t + 1/t - 1 ≥ 0`
(Mathlib's `Real.log_le_sub_one_of_pos` applied at `1/t`). Since `G 1 = 0`, `F` decreases
on `(0,1]` and increases on `[1,∞)`, and `F 1 = 0`.

This file is general-purpose Mathlib material.
-/

noncomputable section

open Real Set
open scoped ENNReal

namespace Poma

/-- `1 - 1/t ≤ log t` for `t > 0`: Mathlib's `log_le_sub_one_of_pos` read at `1/t`. -/
theorem one_sub_inv_le_log {t : ℝ} (ht : 0 < t) : 1 - 1 / t ≤ Real.log t := by
  have h := Real.log_le_sub_one_of_pos (x := 1 / t) (by positivity)
  rw [Real.log_div one_ne_zero (ne_of_gt ht), Real.log_one] at h
  linarith

/-- `pinskerG t = (t+1) log t - 2(t-1)`, the derivative (up to the factor `4`) of the
Pinsker difference. -/
def pinskerG (t : ℝ) : ℝ := (t + 1) * Real.log t - 2 * (t - 1)

/-- `pinskerF t = (t log t - t + 1)(2t+4) - 3(t-1)²`, the quantity shown to be
nonnegative. -/
def pinskerF (t : ℝ) : ℝ := (t * Real.log t - t + 1) * (2 * t + 4) - 3 * (t - 1) ^ 2

theorem pinskerG_one : pinskerG 1 = 0 := by simp [pinskerG]

theorem hasDerivAt_pinskerG {t : ℝ} (ht : 0 < t) :
    HasDerivAt pinskerG (Real.log t + 1 / t - 1) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log x)
      (1 * Real.log t + (t + 1) * t⁻¹) t :=
    ((hasDerivAt_id t).add_const 1).mul (Real.hasDerivAt_log (ne_of_gt ht))
  have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1)) (2 * 1) t :=
    ((hasDerivAt_id t).sub_const 1).const_mul 2
  have h := h1.sub h2
  have heq : 1 * Real.log t + (t + 1) * t⁻¹ - 2 * 1 = Real.log t + 1 / t - 1 := by
    field_simp
    ring
  rw [heq] at h
  exact h

theorem pinskerG_monotoneOn : MonotoneOn pinskerG (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht => (hasDerivAt_pinskerG ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hasDerivAt_pinskerG ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_pinskerG ht).deriv]
    have := one_sub_inv_le_log ht
    linarith

theorem hasDerivAt_pinskerF {t : ℝ} (ht : 0 < t) :
    HasDerivAt pinskerF (4 * pinskerG t) t := by
  have hA : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log t) t := by
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))
    have h2 := (h1.sub (hasDerivAt_id t)).add_const 1
    have heq : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
      field_simp
      ring
    rw [heq] at h2
    exact h2
  have hB : HasDerivAt (fun x : ℝ => 2 * x + 4) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
  have hC : HasDerivAt (fun x : ℝ => 3 * (x - 1) ^ 2) (3 * (2 * (t - 1) ^ 1 * 1)) t :=
    (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
  have h := (hA.mul hB).sub hC
  have heq : Real.log t * (2 * t + 4) + (t * Real.log t - t + 1) * 2
      - 3 * (2 * (t - 1) ^ 1 * 1) = 4 * pinskerG t := by
    simp only [pinskerG]
    ring
  rw [heq] at h
  exact h

/-- `pinskerF` is nonnegative on `[0, ∞)`: it decreases on `(0,1]`, increases on
`[1,∞)`, and vanishes at `1`. -/
theorem pinskerF_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pinskerF t := by
  have hF1 : pinskerF 1 = 0 := by norm_num [pinskerF]
  rcases eq_or_lt_of_le ht with h | hpos
  · rw [← h]
    norm_num [pinskerF]
  rcases le_or_gt 1 t with h1 | h1
  · -- `pinskerF` is monotone on `[1, ∞)`.
    have hmono : MonotoneOn pinskerF (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun x hx =>
          (hasDerivAt_pinskerF (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_pinskerF (one_pos.trans hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hasDerivAt_pinskerF (one_pos.trans hx)).deriv]
        have hGle := pinskerG_monotoneOn (mem_Ioi.mpr one_pos)
          (mem_Ioi.mpr (one_pos.trans hx)) hx.le
        rw [pinskerG_one] at hGle
        linarith
    have := hmono (mem_Ici.mpr (le_refl (1:ℝ))) h1 h1
    linarith
  · -- `pinskerF` is antitone on `(0, 1]`.
    have hanti : AntitoneOn pinskerF (Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact fun x hx => (hasDerivAt_pinskerF hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hasDerivAt_pinskerF hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_pinskerF hx.1).deriv]
        have hGle := pinskerG_monotoneOn (mem_Ioi.mpr hx.1)
          (mem_Ioi.mpr one_pos) hx.2.le
        rw [pinskerG_one] at hGle
        linarith
    have := hanti ⟨hpos, h1.le⟩ ⟨one_pos, le_refl 1⟩ h1.le
    linarith

/-- **The scalar Pinsker inequality**: `3(t-1)² ≤ (t log t - t + 1)(2t + 4)` for
`t ≥ 0`. Equivalently `klFun t ≥ 3(t-1)²/(2t+4)`, the pointwise bound that Cauchy–Schwarz
turns into `TV ≤ √(KL/2)`. -/
theorem three_mul_sq_sub_one_le (t : ℝ) (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (t * Real.log t - t + 1) * (2 * t + 4) := by
  have h := pinskerF_nonneg ht
  simp only [pinskerF] at h
  linarith

/-! ## Cauchy–Schwarz for Bochner integrals

Mathlib's Hölder inequality `integral_mul_le_Lp_mul_Lq_of_nonneg` is stated with `rpow`
exponents; the `p = q = 2` case in squared form is what Pinsker's inequality needs. -/

open MeasureTheory

/-- **Cauchy–Schwarz**: `(∫ f g)² ≤ (∫ f²)(∫ g²)` for nonnegative `f, g ∈ L²`. -/
theorem sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff] <;> norm_num
  have hmem : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    rfl
  have hH := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (by rwa [hmem]) (by rwa [hmem])
  -- Replace the `rpow` exponents by natural powers.
  have hrw : ∀ h : Ω → ℝ, (∀ ω, 0 ≤ h ω) →
      ∫ ω, h ω ^ (2 : ℝ) ∂μ = ∫ ω, h ω ^ 2 ∂μ := by
    intro h hh
    refine integral_congr_ae (.of_forall fun ω => ?_)
    show h ω ^ (2 : ℝ) = h ω ^ 2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrw f hf0, hrw g hg0] at hH
  have hA : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hB : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hprod : ((∫ ω, f ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))
      * (∫ ω, g ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2
      = (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
    rw [mul_pow, ← Real.rpow_natCast ((∫ ω, f ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))) 2,
      ← Real.rpow_natCast ((∫ ω, g ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))) 2,
      ← Real.rpow_mul hA, ← Real.rpow_mul hB]
    norm_num
  have hLHS : 0 ≤ ∫ ω, f ω * g ω ∂μ :=
    integral_nonneg fun ω => mul_nonneg (hf0 ω) (hg0 ω)
  calc (∫ ω, f ω * g ω ∂μ) ^ 2
      ≤ ((∫ ω, f ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))
          * (∫ ω, g ω ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by
        exact pow_le_pow_left₀ hLHS hH 2
    _ = (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := hprod

end Poma
