import Poma.Decision

/-!
# Corrected sampling: Metropolis–Hastings invariance

Formalizes:

* `Theorem thm:mh-joint-invariance` (i) blocked joint MH, (ii) pseudo-marginal MH,
  (iii) collapsed factor augmentation, (iv) push-forward unit invariance.
* `Proposition prop:app-v6-adaptive-fallback` invariance of the pilot-gated mixture
  kernel.

## Scope

Mathlib supplies `ProbabilityTheory.Kernel.IsReversible` and
`ProbabilityTheory.Kernel.IsReversible.invariant`, so once a kernel is shown reversible
its invariance is immediate; we therefore state reversibility, which is the stronger and
more useful claim, exactly as the manuscript's proofs do ("detailed balance").

Part (iv) is flagged as near-definitional: see the docstring of
`pushforward_event_prob_invariant`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Poma

/-! ## The Metropolis–Hastings acceptance algebra

The single computation behind every detailed-balance proof in the manuscript. -/

/-- `a · min(1, b/a) = min(a, b)` for `a > 0`. -/
theorem mul_min_one_div (a b : ℝ) (ha : 0 < a) : a * min 1 (b / a) = min a b := by
  rcases le_total b a with h | h
  · rw [min_eq_right (by rwa [div_le_one ha]), min_eq_right h, mul_div_cancel₀ b (ne_of_gt ha)]
  · rw [min_eq_left (by rwa [le_div_iff₀ ha, one_mul]), min_eq_left h, mul_one]

/-- **Metropolis–Hastings detailed balance** (`thm:mh-joint-invariance` (i), core).

The unnormalized flux `π(x) Q(x→x') α(x→x')` is symmetric, because both sides equal
`min(π(x) Q(x→x'), π(x') Q(x'→x))`.

Crucially the normalizing constant of `π` cancels, and `Q` is **not** assumed symmetric —
this is what lets masked-PLM pseudo-likelihood proposals be used without them defining a
compatible joint law, as the manuscript requires. -/
theorem mh_flux_symm (πx πy Qxy Qyx : ℝ)
    (hπx : 0 < πx) (hπy : 0 < πy) (hQxy : 0 < Qxy) (hQyx : 0 < Qyx) :
    πx * Qxy * min 1 (πy * Qyx / (πx * Qxy))
      = πy * Qyx * min 1 (πx * Qxy / (πy * Qyx)) := by
  rw [mul_min_one_div _ _ (mul_pos hπx hQxy), mul_min_one_div _ _ (mul_pos hπy hQyx),
      min_comm]

/-- The acceptance ratio is invariant under rescaling `π` by a positive constant, i.e. the
normalizer `Z_π` cancels. Stated separately because the manuscript relies on it to use an
unnormalized target. -/
theorem mh_ratio_scale_invariant (c πx πy Qxy Qyx : ℝ) (hc : 0 < c)
    (hπx : 0 < πx) (hQxy : 0 < Qxy) :
    min 1 (c * πy * Qyx / (c * πx * Qxy)) = min 1 (πy * Qyx / (πx * Qxy)) := by
  congr 1
  rw [show c * πy * Qyx = c * (πy * Qyx) by ring, show c * πx * Qxy = c * (πx * Qxy) by ring,
      mul_div_mul_left _ _ (ne_of_gt hc)]

/-! ## Reversibility of mixtures: the pilot-gated fallback -/

variable {α : Type*} [MeasurableSpace α]

/-- **`prop:app-v6-adaptive-fallback`.**

A convex mixture of two `π`-reversible kernels is `π`-reversible. Since the pilot stage
is completed *before* the chain starts, `p_glob` and `Q_adapt` are constants with respect
to the chain transitions, so both the accepted (`𝒢 = 1`) and fallback (`𝒢 = 0`) branches
preserve `π`; the fallback branch is the case `c = 0`.

The mixture is characterized by `hmix` rather than built with a `Kernel` algebra
instance, so the statement does not depend on which `SMul`/`Add` instances exist.

`MEDIUM`: unfold `IsReversible`, then `lintegral` additivity and `lintegral_const_mul`. -/
theorem isReversible_mixture (κ η mix : Kernel α α) (π : Measure α) (c : ENNReal)
    (hc : c ≤ 1)
    (hmix : ∀ x s, mix x s = c * κ x s + (1 - c) * η x s)
    (hκ : Kernel.IsReversible κ π) (hη : Kernel.IsReversible η π) :
    Kernel.IsReversible mix π := by
  intro A B hA hB
  have hmκB : Measurable fun x => κ x B := κ.measurable_coe hB
  have hmηB : Measurable fun x => η x B := η.measurable_coe hB
  have hmκA : Measurable fun x => κ x A := κ.measurable_coe hA
  have hmηA : Measurable fun x => η x A := η.measurable_coe hA
  calc ∫⁻ x in A, mix x B ∂π
      = ∫⁻ x in A, (c * κ x B + (1 - c) * η x B) ∂π := by simp only [hmix]
    _ = c * ∫⁻ x in A, κ x B ∂π + (1 - c) * ∫⁻ x in A, η x B ∂π := by
        rw [lintegral_add_left (hmκB.const_mul c), lintegral_const_mul _ hmκB,
          lintegral_const_mul _ hmηB]
    _ = c * ∫⁻ x in B, κ x A ∂π + (1 - c) * ∫⁻ x in B, η x A ∂π := by
        rw [hκ hA hB, hη hA hB]
    _ = ∫⁻ x in B, (c * κ x A + (1 - c) * η x A) ∂π := by
        rw [lintegral_add_left (hmκA.const_mul c), lintegral_const_mul _ hmκA,
          lintegral_const_mul _ hmηA]
    _ = ∫⁻ x in B, mix x A ∂π := by simp only [hmix]

/-- Invariance of the pilot-gated kernel then follows from Mathlib's
`Kernel.IsReversible.invariant`. Recorded to make the manuscript's conclusion
(`π K_mix = π`) explicit. -/
theorem invariant_mixture (κ η mix : Kernel α α) [IsMarkovKernel mix] (π : Measure α)
    (c : ENNReal) (hc : c ≤ 1)
    (hmix : ∀ x s, mix x s = c * κ x s + (1 - c) * η x s)
    (hκ : Kernel.IsReversible κ π) (hη : Kernel.IsReversible η π) :
    Kernel.Invariant mix π :=
  (isReversible_mixture κ η mix π c hc hmix hκ hη).invariant

/-- Composition of `π`-invariant kernels is `π`-invariant — the step that turns the two
blocks of `thm:mh-joint-invariance` (i) (the exact Schur draw and the sequence MH move)
into an invariant composite `K = K₂ ∘ K₁`. Available in Mathlib as
`Kernel.Invariant.comp`. -/
theorem invariant_comp (κ η : Kernel α α) (π : Measure α)
    (hκ : Kernel.Invariant κ π) (hη : Kernel.Invariant η π) :
    Kernel.Invariant (κ ∘ₖ η) π :=
  hκ.comp hη

/-! ## Pseudo-marginal MH -/

variable {U : Type*} [MeasurableSpace U]

/-- **`thm:mh-joint-invariance` (ii), the unbiasedness that makes the extended target
work.**

The Rao–Blackwellized estimator `r̂_m(X, u) = m⁻¹ ∑ⱼ h_X(ηⱼ)` is unbiased for
`r(X) = E_η[h_X(η)]`, and lies in `[0,1]`. Unbiasedness is exactly what makes the
extended target `Π̃_m(X, du) ∝ w(X) r̂_m(X,u) M_X(du)` have `X`-marginal `π_R`.

`MEDIUM`: linearity of the integral over the `m`-fold product measure
(`MeasureTheory.integral_finset_sum` plus `Measure.pi` marginals). -/
theorem pseudoMarginal_unbiased (M : Measure U) [IsProbabilityMeasure M]
    (h : U → ℝ) (m : ℕ) (hm : 0 < m) (hint : Integrable h M) :
    ∫ u : Fin m → U, (m : ℝ)⁻¹ * ∑ j, h (u j) ∂(Measure.pi fun _ => M)
      = ∫ u, h u ∂M := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hae : AEStronglyMeasurable h M := hint.aestronglyMeasurable
  have hintj : ∀ j : Fin m,
      Integrable (fun u : Fin m → U => h (u j)) (Measure.pi fun _ => M) :=
    fun j => ((measurePreserving_eval _ j).integrable_comp hae).mpr hint
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hintj j]
  have hcomp : ∀ j : Fin m,
      ∫ u : Fin m → U, h (u j) ∂(Measure.pi fun _ => M) = ∫ u, h u ∂M :=
    fun j => integral_comp_eval hae
  simp only [hcomp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **`thm:mh-joint-invariance` (ii), the marginal of the extended target.**

Integrating the auxiliary variable out of `Π̃_m(X, du) ∝ w(X) r̂_m(X,u) M_X(du)` returns
`w(X) r(X) ∝ π_R(X)`, for every `m ≥ 1`. This is where unbiasedness is consumed: it is
the reason the *exact* marginal is recovered at any `m`, not only asymptotically. -/
theorem pseudoMarginal_marginal (M : Measure U) [IsProbabilityMeasure M]
    (w r : ℝ) (rhat : U → ℝ) (hunb : ∫ u, rhat u ∂M = r) :
    ∫ u, w * rhat u ∂M = w * r := by
  rw [integral_const_mul, hunb]

/- **On the retention requirement of `thm:mh-joint-invariance` (ii).**

The manuscript also notes that retaining `(X, u)` on rejection is *necessary*, exhibiting
a two-state example whose stationary mass moves from `1/2` to `9/19` when `u` is
refreshed instead. Reproducing that requires the specific kernel the manuscript used,
which the text does not fully specify, so no claim about it is stated here rather than
stating a vacuous numeric inequality. The positive direction — that retention yields
detailed balance — is covered by `mh_flux_symm` applied on the extended space. -/

/-! ## Collapsed factor augmentation -/

/-- **`thm:mh-joint-invariance` (iii), the collapse identity.**

The augmented target `Π̄(X, dη) ∝ w(X) φ_r(η) h_X(η)` has `X`-marginal proportional to
`w(X) r(X) = π_R(X)`, because `r(X) = E_{η∼N(0,I_r)}[h_X(η)]` *by construction* of `r`.
The content is therefore that the two MH moves (an independence refresh of `η` accepted
with `1 ∧ h_X(η')/h_X(η)`, and a fixed-`η` sequence move) each satisfy detailed balance
with respect to `Π̄`, which reduces to `mh_flux_symm`; no outer Monte Carlo integral is
required because only scalar CDFs appear in `h_X`.

`MEDIUM`: `mh_flux_symm` on each block plus `Kernel.Invariant.comp`. -/
theorem factorAugmented_refresh_balance (φr hX hX' : ℝ)
    (hφ : 0 < φr) (h1 : 0 < hX) (h2 : 0 < hX') :
    φr * hX * min 1 (hX' / hX) = φr * hX' * min 1 (hX / hX') := by
  have e1 : φr * hX * min 1 (hX' / hX) = φr * (hX * min 1 (hX' / hX)) := by ring
  have e2 : φr * hX' * min 1 (hX / hX') = φr * (hX' * min 1 (hX / hX')) := by ring
  rw [e1, e2, mul_min_one_div _ _ h1, mul_min_one_div _ _ h2, min_comm]

/-! ## Push-forward unit invariance -/

/-- **`thm:mh-joint-invariance` (iv).**

NOTE: this part of the manuscript's theorem is *definitional* in a measure-theoretic
setting: `q^T(T(R)) = q(R)` for a measurable bijection `T` is the defining property of
the push-forward measure (`Measure.map_apply` together with `T⁻¹(T(R)) = R`). It is
recorded here for completeness and flagged as carrying no mathematical content beyond
that unfolding — the substantive unit-invariance statement in the paper is
`Poma.log_pushDensity_sub`, which is about *densities* and does require the Jacobian to
cancel. -/
theorem pushforward_event_prob_invariant {β : Type*} [MeasurableSpace β]
    (q : Measure α) (T : α ≃ᵐ β) (R : Set α) (hR : MeasurableSet R) :
    (q.map T) (T '' R) = q R := by
  rw [MeasurableEquiv.map_apply, Set.preimage_image_eq _ T.injective]

end Poma
