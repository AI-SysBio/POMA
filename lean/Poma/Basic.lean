import Mathlib

/-!
# POMA: shared definitions

Common vocabulary for the formalization of the theorems of
*Probabilistic Output-Space Alignment for Biological Foundation Models*.

Design rules followed throughout this development:

* **No tautologies.** A statement is encoded so that its hypotheses do not already
  contain its conclusion. Where the manuscript's claim is *definitional* (e.g. "the
  modelled preference probability is the logistic of the score difference"), we do
  **not** state it as a theorem; we record the fact in a docstring and formalize only
  the mathematical content (e.g. the cancellation of the reference term).
* **Explicit modelling choices.** Where Mathlib lacks an object the manuscript uses
  (multivariate Student-`t`, Gaussian KL, 1-D Wasserstein), we *define* it by the
  standard closed form and say so, rather than silently assuming the identity we
  want to prove.
* **Faithful scope.** Statements about the fitted model are not stated as statements
  about physical measurements, matching the manuscript's own model-relative caveats.

Difficulty tags in docstrings: `EASY`, `MEDIUM`, `HARD` refer to the effort of
discharging the `sorry` with current Mathlib.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace Poma

/-! ## Covariance of random vectors -/

/-- The covariance matrix of two random vectors `X : Ω → m → ℝ` and `Y : Ω → n → ℝ`,
defined entrywise from Mathlib's scalar `covariance`. -/
def covMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : Type*}
    (X : Ω → m → ℝ) (Y : Ω → n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => covariance (fun ω => X ω i) (fun ω => Y ω j) μ

/-- Two random vectors are *entrywise uncorrelated* when every pair of coordinates has
zero covariance. This is the hypothesis the manuscript writes as "independent
experimental residuals across candidates"; we only need the second-moment consequence. -/
def Uncorrelated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m n : Type*}
    (X : Ω → m → ℝ) (Y : Ω → n → ℝ) : Prop :=
  ∀ i j, covariance (fun ω => X ω i) (fun ω => Y ω j) μ = 0

/-! ## The factor-structured measurement covariance

The manuscript's core observation model is `Σ = D + U Uᵀ` with `D` positive diagonal
and `U` of rank `r` (Eq. `poma-lowrank-mvn`). -/

variable {K r : Type*}

/-- `factorCov D U = D + U Uᵀ`, the low-rank-plus-diagonal measurement covariance. -/
def factorCov [Fintype r] (D : Matrix K K ℝ) (U : Matrix K r ℝ) : Matrix K K ℝ :=
  D + U * Uᵀ

/-- The `r × r` *capacitance* matrix `C_S = I_r + Uᵀ D⁻¹ U` of
Proposition `app-woodbury-schur`. -/
def capacitance [Fintype K] [DecidableEq K] [DecidableEq r]
    (D : Matrix K K ℝ) (U : Matrix K r ℝ) : Matrix r r ℝ :=
  1 + Uᵀ * D⁻¹ * U

/-! ## Gaussian divergence

Mathlib has no Kullback–Leibler divergence between multivariate Gaussians, so we
**define** it by the standard closed form for two Gaussians with equal means. This is
a definition, not a theorem: the content of the results below lies in bounding this
quantity, not in deriving the formula. -/

/-- `gaussianKL S₁ S₂ = ½ (tr (S₂⁻¹ S₁) - n + log (det S₂ / det S₁))`, the KL
divergence from `N(μ, S₁)` to `N(μ, S₂)` (same mean). -/
def gaussianKL [Fintype K] [DecidableEq K] (S₁ S₂ : Matrix K K ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((S₂⁻¹ * S₁).trace - (Fintype.card K : ℝ) + Real.log (S₂.det / S₁.det))

/-! ## One-dimensional Wasserstein distance via CDFs

Proposition `poma-score-cert` concerns laws of a score `r : Ω → [0,1]`. For laws on
`[0,1]` the `W₁` distance equals the `L¹` distance of the CDFs; we take that as the
definition. -/

/-- `W₁` distance between two laws on `[0,1]`, given through their CDFs, as
`∫₀¹ |F t - G t| dt`. -/
def W1cdf (F G : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..1, |F t - G t|

/-! ## Total variation, in the manuscript's normalization

CAUTION: Mathlib's `MeasureTheory.tvDist` is the *unnormalized* total variation
`sup_partitions ∑ᵢ |μ Aᵢ - ν Aᵢ|`, which for two probability measures ranges over `[0,2]`
(e.g. `tvDist δ₀ δ₁ = 2`). The manuscript's `‖·‖_TV` is the probabilists'
`sup_A |μ A - ν A| ∈ [0,1]` convention — visible from bounds such as
`‖·‖_TV ≤ min{1, …}` and `‖Q Kᵗ - P‖_TV ≤ ε`.

We therefore use the halved quantity throughout, so the formal statements match the
manuscript rather than being off by a factor of two. -/

/-- Total variation distance in the manuscript's `[0,1]` normalization:
half of Mathlib's `tvDist`. -/
def tv {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : ℝ := tvDist μ ν / 2

/-- In the `[0,1]` normalization, total variation between probability measures is at
most `1`. This is what supplies the `min{1, …}` clipping in the manuscript's bounds. -/
theorem tv_le_one {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tv μ ν ≤ 1 := by
  have h : tvDist μ ν ≤ μ.real Set.univ + ν.real Set.univ := tvDist_le_add
  have h1 : μ.real Set.univ = 1 := by simp [Measure.real]
  have h2 : ν.real Set.univ = 1 := by simp [Measure.real]
  rw [h1, h2] at h
  rw [tv]
  linarith

theorem tv_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) : 0 ≤ tv μ ν := by
  have h : 0 ≤ tvDist μ ν := by rw [tvDist]; exact ENNReal.toReal_nonneg
  rw [tv]
  linarith

/-! ## `L¹ ≤ L²` for probability measures

`E|Y| ≤ √(E[Y²])`. Proved from the pointwise AM–GM bound
`|Y| ≤ (Y² + λ²)/(2λ)` evaluated at `λ = √(E[Y²])`, which avoids Mathlib's
`eLpNorm` exponent-comparison plumbing entirely. Consumed by
`Poma.posPart_integral_bound` and `Poma.tv_le_chiSquare`. -/
theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω => (Y ω) ^ 2) μ) :
    ∫ ω, |Y ω| ∂μ ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := by
  have hS0 : 0 ≤ ∫ ω, (Y ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hz | hpos
  · have hae : (fun ω => (Y ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hY2).mp hz.symm
    have hae' : (fun ω => |Y ω|) =ᵐ[μ] 0 := by
      filter_upwards [hae] with ω hω
      have hY0 : Y ω = 0 := by
        have h2 : (Y ω) ^ 2 = 0 := hω
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      simp [hY0]
    rw [integral_congr_ae hae', ← hz]
    simp
  · have hlam : 0 < Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := Real.sqrt_pos.mpr hpos
    have hsq : (Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ)) ^ 2 = ∫ ω, (Y ω) ^ 2 ∂μ :=
      Real.sq_sqrt hS0
    have hptwise : ∀ ω, |Y ω|
        ≤ ((Y ω) ^ 2 + ∫ ω, (Y ω) ^ 2 ∂μ)
            / (2 * Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ)) := by
      intro ω
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|Y ω| - Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ)), sq_abs (Y ω), hsq]
    calc ∫ ω, |Y ω| ∂μ
        ≤ ∫ ω, ((Y ω) ^ 2 + ∫ ω, (Y ω) ^ 2 ∂μ)
            / (2 * Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ)) ∂μ := by
          refine integral_mono hY.abs ?_ fun ω => hptwise ω
          exact (hY2.add (integrable_const _)).div_const _
      _ = ((∫ ω, (Y ω) ^ 2 ∂μ) + ∫ ω, (Y ω) ^ 2 ∂μ)
            / (2 * Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ)) := by
          rw [integral_div, integral_add hY2 (integrable_const _), integral_const]
          simp
      _ = Real.sqrt (∫ ω, (Y ω) ^ 2 ∂μ) := by
          rw [eq_comm, eq_div_iff (by positivity)]
          nlinarith [hsq]

/-- `MemLp` is closed under finite sums. Mathlib has `lpNorm_sum_le` but no
`memLp_finset_sum`, so we derive it by induction. Needed to apply `covariance_self`
to a linear readout. -/
theorem memLp_two_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memLp_const (0 : ℝ)
  | @insert a s ha ih =>
      have h1 : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
      have h2 : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω => ∑ i ∈ insert a s, f i ω)
          = f a + fun ω => ∑ i ∈ s, f i ω := by
        funext ω
        simp [Finset.sum_insert ha]
      rw [heq]
      exact h1.add h2

end Poma
