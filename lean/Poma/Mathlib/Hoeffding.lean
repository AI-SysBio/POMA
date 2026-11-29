import Mathlib

/-!
# Hoeffding's inequality for the empirical mean of i.i.d. bounded variables

Mathlib has Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc`) and the one-sided
Hoeffding inequality for sums of independent sub-Gaussian variables
(`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`), but not the form actually used in applications:
a **two-sided deviation bound for the empirical mean** of `n` i.i.d. draws of a
variable confined to `[a, b]`, stated on the product measure `Measure.pi`.

`measureReal_abs_mean_sub_ge_le` supplies it:

`P(|n⁻¹ ∑ⱼ W(uⱼ) - E[W]| ≥ t) ≤ 2 exp(-2nt²/(b-a)²)`.

This is consumed by `Poma.proposal_audit_confidence` and is general-purpose Mathlib
material.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Poma

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Two-sided Hoeffding inequality for the empirical mean.**

If `W` takes values in `[a, b]` with `a < b`, then under the `n`-fold product measure the
empirical mean deviates from `E[W]` by at least `t > 0` with probability at most
`2 exp(-2nt²/(b-a)²)`. -/
theorem measureReal_abs_mean_sub_ge_le (M : Measure Ω) [IsProbabilityMeasure M]
    (W : Ω → ℝ) (a b : ℝ) (n : ℕ) (hn : 0 < n) (hba : a < b)
    (hmeas : Measurable W) (hEnv : ∀ ω, W ω ∈ Set.Icc a b) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => M).real
        {u : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M|}
      ≤ 2 * Real.exp (-(2 * (n : ℝ) * t ^ 2) / (b - a) ^ 2) := by
  classical
  set P : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => M with hP
  set m : ℝ := ∫ ω, W ω ∂M with hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  -- The sub-Gaussian parameter supplied by Hoeffding's lemma.
  set c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2 with hc
  have hcR : (c : ℝ) = ((b - a) / 2) ^ 2 := by
    rw [hc]
    push_cast [coe_nnnorm]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ b - a)]
  have hcsum : ((∑ _j : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * ((b - a) / 2) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    push_cast [hcR]
    simp
  -- The exponent in Mathlib's bound is the one we want.
  have hexp : -((n : ℝ) * t) ^ 2 / (2 * ((∑ _j : Fin n, c : ℝ≥0) : ℝ))
      = -(2 * (n : ℝ) * t ^ 2) / (b - a) ^ 2 := by
    rw [hcsum]
    have hbane : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hba)
    field_simp
  -- Upper tail.
  have hindepU : iIndepFun (fun (j : Fin n) (u : Fin n → Ω) => W (u j) - m) P := by
    rw [hP]
    exact iIndepFun_pi (X := fun _ : Fin n => fun ω => W ω - m)
      (fun _ => (hmeas.sub_const m).aemeasurable)
  have hintP : ∀ j : Fin n, ∫ u, W (u j) ∂P = m := by
    intro j
    rw [hP, hm]
    exact integral_comp_eval (μ := fun _ : Fin n => M) hmeas.aestronglyMeasurable
  have hsubGU : ∀ j : Fin n,
      HasSubgaussianMGF (fun u : Fin n → Ω => W (u j) - m) c P := by
    intro j
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun u : Fin n → Ω => W (u j))
      (a := a) (b := b) (hmeas.comp (measurable_pi_apply j)).aemeasurable
      (.of_forall fun u => hEnv (u j))
    rwa [hintP j] at h
  have hup : P.real {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (W (u j) - m)}
      ≤ Real.exp (-(2 * (n : ℝ) * t ^ 2) / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepU (c := fun _ : Fin n => c)
      (s := Finset.univ) (fun j _ => hsubGU j) (ε := (n : ℝ) * t) (by positivity)
    rwa [hexp] at h
  -- Lower tail: the same bound applied to `-W`.
  have hindepL : iIndepFun (fun (j : Fin n) (u : Fin n → Ω) => m - W (u j)) P := by
    rw [hP]
    exact iIndepFun_pi (X := fun _ : Fin n => fun ω => m - W ω)
      (fun _ => (measurable_const.sub hmeas).aemeasurable)
  have hintPneg : ∀ j : Fin n, ∫ u, -W (u j) ∂P = -m := by
    intro j
    rw [integral_neg, hintP j]
  have hsubGL : ∀ j : Fin n,
      HasSubgaussianMGF (fun u : Fin n → Ω => m - W (u j)) c P := by
    intro j
    have hcneg : ((‖-a - -b‖₊ / 2) ^ 2 : ℝ≥0) = c := by
      rw [hc]
      congr 2
      rw [show -a - -b = b - a by ring]
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun u : Fin n → Ω => -W (u j))
      (a := -b) (b := -a)
      ((hmeas.comp (measurable_pi_apply j)).neg).aemeasurable
      (.of_forall fun u => by
        rcases hEnv (u j) with ⟨h0, h1⟩
        exact ⟨by linarith, by linarith⟩)
    rw [hintPneg j, hcneg] at h
    refine h.congr (.of_forall fun u => ?_)
    ring
  have hlow : P.real {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (m - W (u j))}
      ≤ Real.exp (-(2 * (n : ℝ) * t ^ 2) / (b - a) ^ 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepL (c := fun _ : Fin n => c)
      (s := Finset.univ) (fun j _ => hsubGL j) (ε := (n : ℝ) * t) (by positivity)
    rwa [hexp] at h
  -- A large deviation of the mean forces one of the two tails.
  have hsub : {u : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - m|}
      ⊆ {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (W (u j) - m)}
        ∪ {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (m - W (u j))} := by
    intro u hu
    have hu' : t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - m| := hu
    have hS : ∑ j, (W (u j) - m) = (∑ j, W (u j)) - (n : ℝ) * m := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp
    have hS' : ∑ j, (m - W (u j)) = (n : ℝ) * m - ∑ j, W (u j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      simp
    rcases le_abs.mp hu' with h | h
    · left
      simp only [Set.mem_setOf_eq]
      rw [hS]
      have h2 := mul_le_mul_of_nonneg_left h hnR.le
      rw [mul_sub, mul_inv_cancel_left₀ hnne] at h2
      linarith
    · right
      simp only [Set.mem_setOf_eq]
      rw [hS']
      rw [le_neg] at h
      have h2 := mul_le_mul_of_nonneg_left h hnR.le
      rw [mul_sub, mul_inv_cancel_left₀ hnne] at h2
      linarith
  calc P.real {u : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - m|}
      ≤ P.real ({u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (W (u j) - m)}
          ∪ {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (m - W (u j))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (W (u j) - m)}
          + P.real {u : Fin n → Ω | (n : ℝ) * t ≤ ∑ j, (m - W (u j))} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(2 * (n : ℝ) * t ^ 2) / (b - a) ^ 2) := by linarith

end Poma
