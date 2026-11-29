import Poma.Basic

/-!
# Measurement-coordinate invariance and reference centering

Formalizes:

* `Proposition prop:poma-alpha-pmi` — Jacobian invariance of the centered score, and
  the minimum-variance bidirectional weight `α⋆ = ν_Y²/(ν_X² + ν_Y²)`.
* `Proposition prop:poma-likelihood-ratio` — reference cancellation in candidate ranking.
* `Proposition prop:app-poma-reference-local-cancellation` — reference-local cancellation.
* `Equation eq:app-poma-jacobian-joint` — the change-of-variables density identity.

## A note on what is *not* stated

`prop:poma-likelihood-ratio` also asserts
`Pr(uᴬ ≻ uᴮ ∣ a) = σ((s(a,uᴬ) - s(a,uᴮ))/τ)`.
This is the *definition* of the modelled preference induced by the contrastive score
(the manuscript says as much: "the modelled preference ... not a claim that it recovers
an externally measured preference probability"). Formalizing it would be a tautology,
so it is deliberately omitted. Only the density-ratio cancellation is stated.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Poma

/-! ## Change of variables in measurement space -/

variable {ι : Type*} [Fintype ι]

/-- The density obtained by pushing `q` forward through a per-coordinate
reparameterization with inverse `inv` and inverse-derivative `invDeriv`:
`q̃(z) = q(inv z) · ∏ₖ |invDerivₖ(zₖ)|`. This is `eq:app-poma-jacobian-joint`. -/
def pushDensity (q : (ι → ℝ) → ℝ) (inv invDeriv : ι → ℝ → ℝ) : (ι → ℝ) → ℝ :=
  fun z => q (fun k => inv k (z k)) * ∏ k, |invDeriv k (z k)|

/-- **Jacobian invariance of the centered score** (`prop:poma-alpha-pmi`, part 1).

The Jacobian factor is common to the conditional and the context-free density, so it
cancels in the difference `Δℓ`. Note that `pushDensity` is *not* defined as "subtract a
common term": each density is transported separately, and the cancellation is the
content. -/
theorem log_pushDensity_sub (q₁ q₂ : (ι → ℝ) → ℝ) (inv invDeriv : ι → ℝ → ℝ)
    (z : ι → ℝ)
    (hJ : ∏ k, |invDeriv k (z k)| ≠ 0)
    (h₁ : q₁ (fun k => inv k (z k)) ≠ 0)
    (h₂ : q₂ (fun k => inv k (z k)) ≠ 0) :
    Real.log (pushDensity q₁ inv invDeriv z) - Real.log (pushDensity q₂ inv invDeriv z)
      = Real.log (q₁ fun k => inv k (z k)) - Real.log (q₂ fun k => inv k (z k)) := by
  unfold pushDensity
  rw [Real.log_mul h₁ hJ, Real.log_mul h₂ hJ]
  ring

/-- Corollary: the bidirectional score `s_α` is invariant under reparameterization,
for every mixing weight `α`. -/
theorem sAlpha_reparam_invariant (α : ℝ) (ℓX : ℝ) (q₁ q₂ : (ι → ℝ) → ℝ)
    (inv invDeriv : ι → ℝ → ℝ) (z : ι → ℝ)
    (hJ : ∏ k, |invDeriv k (z k)| ≠ 0)
    (h₁ : q₁ (fun k => inv k (z k)) ≠ 0)
    (h₂ : q₂ (fun k => inv k (z k)) ≠ 0) :
    α * ℓX + (1 - α) *
        (Real.log (pushDensity q₁ inv invDeriv z)
          - Real.log (pushDensity q₂ inv invDeriv z))
      = α * ℓX + (1 - α) *
        (Real.log (q₁ fun k => inv k (z k)) - Real.log (q₂ fun k => inv k (z k))) := by
  rw [log_pushDensity_sub q₁ q₂ inv invDeriv z hJ h₁ h₂]

/-- **The change-of-variables step itself** (`eq:app-poma-jacobian-joint`, one dimension).

This is the measure-theoretic justification that `pushDensity` really is the density of
the transported law; the invariance lemma above consumes it. Stated in one dimension,
where Mathlib's change-of-variables machinery applies most directly.

Proved from Mathlib's one-dimensional change of variables
`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul`: for a measurable set `s`,
`ψ ⁻¹' s = ψ.symm '' s`, so the mass the pushed-forward measure assigns to `s` is
`∫⁻ x in ψ.symm '' s, p` which the change of variables rewrites as
`∫⁻ z in s, |ψ.symm' z| · p (ψ.symm z)` — exactly the claimed density.

Injectivity, which the change of variables needs, is free from `ψ` being an equivalence;
`hd` is therefore not required for this direction and is kept only because the
manuscript's reparameterizations are stated with a nonvanishing Jacobian. -/
theorem map_withDensity_eq_withDensity_push
    (ψ : ℝ ≃ ℝ) (d : ℝ → ℝ) (p : ℝ → ℝ)
    (hmeas : Measurable p) (hp : ∀ x, 0 ≤ p x)
    (hψ : Measurable ψ) (hsymm : ∀ z, HasDerivAt ψ.symm (d z) z)
    (hd : ∀ z, d z ≠ 0) :
    (volume.withDensity fun x => ENNReal.ofReal (p x)).map ψ
      = volume.withDensity fun z => ENNReal.ofReal (p (ψ.symm z) * |d z|) := by
  ext s hs
  have himg : ψ ⁻¹' s = ψ.symm '' s := by
    rw [Equiv.image_eq_preimage_symm, Equiv.symm_symm]
  rw [Measure.map_apply hψ hs, withDensity_apply _ (hψ hs), withDensity_apply _ hs,
    himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun z _ => (hsymm z).hasDerivWithinAt) ψ.symm.injective.injOn]
  refine setLIntegral_congr_fun hs fun z _ => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg (d z)), mul_comm]

/-! ## The minimum-variance bidirectional weight -/

/-- The exact completed-square identity behind `α⋆`. Everything in
`prop:poma-alpha-pmi` part 2 follows from it. -/
theorem variance_combination_completed_square (νX νY : ℝ) (h : 0 < νX ^ 2 + νY ^ 2)
    (α : ℝ) :
    α ^ 2 * νX ^ 2 + (1 - α) ^ 2 * νY ^ 2
      = (νX ^ 2 + νY ^ 2) * (α - νY ^ 2 / (νX ^ 2 + νY ^ 2)) ^ 2
        + νX ^ 2 * νY ^ 2 / (νX ^ 2 + νY ^ 2) := by
  have hne : νX ^ 2 + νY ^ 2 ≠ 0 := ne_of_gt h
  field_simp
  ring

/-- `α⋆ ∈ [0,1]`, so the variance-optimal weight is a genuine convex weight. -/
theorem alphaStar_mem_Icc (νX νY : ℝ) (h : 0 < νX ^ 2 + νY ^ 2) :
    νY ^ 2 / (νX ^ 2 + νY ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (sq_nonneg _) h.le
  · rw [div_le_one h]
    nlinarith [sq_nonneg νX]

/-- **`α⋆ = ν_Y²/(ν_X² + ν_Y²)` is the unique global minimizer** of the combined
variance `α ↦ α² ν_X² + (1-α)² ν_Y²` (`prop:poma-alpha-pmi`, part 2). -/
theorem alphaStar_strict_min (νX νY : ℝ) (h : 0 < νX ^ 2 + νY ^ 2) {α : ℝ}
    (hα : α ≠ νY ^ 2 / (νX ^ 2 + νY ^ 2)) :
    (νY ^ 2 / (νX ^ 2 + νY ^ 2)) ^ 2 * νX ^ 2
        + (1 - νY ^ 2 / (νX ^ 2 + νY ^ 2)) ^ 2 * νY ^ 2
      < α ^ 2 * νX ^ 2 + (1 - α) ^ 2 * νY ^ 2 := by
  rw [variance_combination_completed_square νX νY h α,
      variance_combination_completed_square νX νY h (νY ^ 2 / (νX ^ 2 + νY ^ 2))]
  have hpos : 0 < (α - νY ^ 2 / (νX ^ 2 + νY ^ 2)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hα)
  rw [sub_self]
  nlinarith [mul_pos h hpos]

/-- The variance bookkeeping that makes `α⋆` meaningful: for two *uncorrelated*
estimators the variance of the convex combination is `α² Var I₁ + (1-α)² Var I₂`.
Without this bridge the minimization above would be about an unrelated quadratic.

`MEDIUM`: bilinearity of `covariance` plus `variance_add`-style lemmas. -/
theorem variance_convex_combination {Ω : Type*} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I₁ I₂ : Ω → ℝ)
    (h₁ : MemLp I₁ 2 μ) (h₂ : MemLp I₂ 2 μ)
    (huncorr : covariance I₁ I₂ μ = 0) (α : ℝ) :
    variance (fun ω => α * I₁ ω + (1 - α) * I₂ ω) μ
      = α ^ 2 * variance I₁ μ + (1 - α) ^ 2 * variance I₂ μ := by
  have hX : MemLp (fun ω => α * I₁ ω) 2 μ := h₁.const_mul α
  have hY : MemLp (fun ω => (1 - α) * I₂ ω) 2 μ := h₂.const_mul (1 - α)
  have e : variance (fun ω => α * I₁ ω + (1 - α) * I₂ ω) μ
      = variance (fun ω => α * I₁ ω) μ
        + 2 * covariance (fun ω => α * I₁ ω) (fun ω => (1 - α) * I₂ ω) μ
        + variance (fun ω => (1 - α) * I₂ ω) μ := variance_add hX hY
  rw [e, variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right, huncorr]
  ring

/-! ## Reference cancellation in candidate ranking -/

/-- **`prop:poma-likelihood-ratio`, the density-ratio content.**

With the target profile held fixed, the context-free reference `q₀` cancels when two
candidates are compared, leaving the exact conditional predictive density ratio. -/
theorem likelihood_ratio_reference_cancel (n : ℝ) (qA qB q₀ : ℝ)
    (hA : qA ≠ 0) (hB : qB ≠ 0) (h₀ : q₀ ≠ 0) :
    (1 / n) * Real.log (qA / q₀) - (1 / n) * Real.log (qB / q₀)
      = (1 / n) * Real.log (qA / qB) := by
  rw [Real.log_div hA h₀, Real.log_div hB h₀, Real.log_div hA hB]
  ring

/-- **`prop:app-poma-reference-local-cancellation`.**

NOTE: this is the one statement in the manuscript whose formal content is essentially
definitional — the paper's own proof is a single sentence ("subtracting cancels the
shared reference terms"). It is recorded for completeness and flagged as trivial. -/
theorem reference_local_cancel {ι : Type*} (S : Finset ι) (fA fB f₀ : ι → ℝ)
    (hA : ∀ k ∈ S, fA k ≠ 0) (hB : ∀ k ∈ S, fB k ≠ 0) (h₀ : ∀ k ∈ S, f₀ k ≠ 0) :
    (∑ k ∈ S, Real.log (fA k / f₀ k)) - (∑ k ∈ S, Real.log (fB k / f₀ k))
      = ∑ k ∈ S, (Real.log (fA k) - Real.log (fB k)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk => by
    rw [Real.log_div (hA k hk) (h₀ k hk), Real.log_div (hB k hk) (h₀ k hk)]; ring

end Poma
