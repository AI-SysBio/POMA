import Poma.Woodbury
import Poma.Mathlib.Pinsker
import Poma.Mathlib.PsdTrace

/-!
# Shared Bayesian posterior: closure, propagation, truncation

Formalizes:

* `Theorem thm:joint-candidate-assay-closure` (i) cross-candidate block covariance and
  Gaussian closure, (ii) sequential update shift, (iii) spectral-truncation KL bound.
* `Proposition thm:mutation-and-info-gain` (i) shared-posterior mutation scaling,
  (ii) Woodbury assay information gain.
* `Proposition prop:app-adaptive-mixed-tv` observed-path identity and conditional TV bound.

## Scope

Part (i) of `thm:joint-candidate-assay-closure` is a second-moment statement, so it is
stated with Mathlib's `covariance` and needs only *uncorrelatedness*, which is weaker
than the manuscript's "independent residuals" — the stronger hypothesis is not required
and so is not assumed.

For `prop:app-adaptive-mixed-tv` we use a self-contained density-level KL divergence
(`klDensity`) rather than Mathlib's measure-level `klDiv`, so that the tilt identity and
Pinsker step are stated against the same object.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace Poma

/-! ## Gaussian closure of the predictive covariance -/

variable {K p r r' : Type*} [Fintype K] [DecidableEq K] [Fintype p] [DecidableEq p]
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']

/-- Horizontal concatenation `[U, V]` of two loading matrices, the `Ũ` of
`thm:joint-candidate-assay-closure` (i). -/
def hcat (U : Matrix K r ℝ) (V : Matrix K r' ℝ) : Matrix K (r ⊕ r') ℝ :=
  Matrix.of fun k => Sum.elim (U k) (V k)

/-- **Gaussian closure is preserved by appending a factor block**:
`Ũ Ũᵀ = U Uᵀ + V Vᵀ` for `Ũ = [U, V]`. -/
theorem hcat_mul_transpose (U : Matrix K r ℝ) (V : Matrix K r' ℝ) :
    hcat U V * (hcat U V)ᵀ = U * Uᵀ + V * Vᵀ := by
  ext i j
  simp [hcat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Fintype.sum_sum_type, Function.swap]

/-- The epistemic block is itself a factor block: `Φ (L_W L_Wᵀ) Φᵀ = (Φ L_W)(Φ L_W)ᵀ`.
Together with `hcat_mul_transpose` this gives
`Σ_pred = D + Ũ Ũᵀ`, `Ũ = [U, Φ L_W]`, so `prop:app-woodbury-schur` applies verbatim. -/
theorem factored_posterior_cov (Φ : Matrix K p ℝ) (LW : Matrix p r' ℝ) :
    Φ * (LW * LWᵀ) * Φᵀ = (Φ * LW) * (Φ * LW)ᵀ := by
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (Φ * LW)]

/-- **`thm:joint-candidate-assay-closure` (i), cross-candidate block covariance.**

For `Z_i = Φ(X_i) w + ε_i` with a *shared* weight vector `w` and residuals uncorrelated
with `w` and across candidates,
`Cov(Z_i, Z_j) = Φ(X_i) Σ_W Φ(X_j)ᵀ + 1_{i=j} Σ_ale(X_i)`.

`MEDIUM`: bilinearity of `covariance` (`covariance_add_left/right`, `covariance_sum_*`)
applied coordinatewise.

NOTE: only the off-diagonal vanishing of covariance is assumed, not independence. -/
theorem crossCandidate_covMatrix {Ω ι : Type*} [MeasureSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → p → ℝ) (ε : ι → Ω → K → ℝ) (Φ : ι → Matrix K p ℝ)
    (hw : ∀ a, MemLp (fun ω => w ω a) 2 μ)
    (hε : ∀ i a, MemLp (fun ω => ε i ω a) 2 μ)
    (hwε : ∀ i, Uncorrelated μ w (ε i))
    (hεw : ∀ i, Uncorrelated μ (ε i) w)
    (hεε : ∀ i j, i ≠ j → Uncorrelated μ (ε i) (ε j))
    (i j : ι) :
    covMatrix μ (fun ω => Φ i *ᵥ w ω + ε i ω) (fun ω => Φ j *ᵥ w ω + ε j ω)
      = Φ i * covMatrix μ w w * (Φ j)ᵀ
        + (if i = j then covMatrix μ (ε i) (ε j) else 0) := by
  have hAmem : ∀ (m : ι) (x : K), MemLp (fun ω => ∑ a, Φ m x a * w ω a) 2 μ :=
    fun m x => memLp_two_finset_sum _ fun a _ => (hw a).const_mul _
  have hfun : ∀ (m : ι) (x : K), (fun ω => (Φ m *ᵥ w ω + ε m ω) x)
      = (fun ω => ∑ a, Φ m x a * w ω a) + (fun ω => ε m ω x) := by
    intro m x; funext ω; simp [Matrix.mulVec, dotProduct]
  -- the shared-weight term reproduces the matrix product
  have hAA : ∀ k l : K,
      covariance (fun ω => ∑ a, Φ i k a * w ω a)
          (fun ω => ∑ b, Φ j l b * w ω b) μ
        = (Φ i * covMatrix μ w w * (Φ j)ᵀ) k l := by
    intro k l
    rw [covariance_fun_sum_fun_sum (fun a => (hw a).const_mul _)
      (fun b => (hw b).const_mul _)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, covMatrix, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  -- the cross terms vanish by uncorrelatedness
  have hAB : ∀ (m n : ι) (x y : K),
      covariance (fun ω => ∑ a, Φ m x a * w ω a) (fun ω => ε n ω y) μ = 0 := by
    intro m n x y
    rw [covariance_fun_sum_left (fun a => (hw a).const_mul _) (hε n y)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [covariance_const_mul_left, hwε n a y, mul_zero]
  have hBA : ∀ (m n : ι) (x y : K),
      covariance (fun ω => ε m ω x) (fun ω => ∑ b, Φ n y b * w ω b) μ = 0 := by
    intro m n x y
    rw [covariance_fun_sum_right (fun b => (hw b).const_mul _) (hε m x)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [covariance_const_mul_right, hεw m x b, mul_zero]
  ext k l
  simp only [covMatrix, Matrix.of_apply, Matrix.add_apply]
  rw [hfun i k, hfun j l,
    covariance_add_left (hAmem i k) (hε i k) ((hAmem j l).add (hε j l)),
    covariance_add_right (hAmem i k) (hAmem j l) (hε j l),
    covariance_add_right (hε i k) (hAmem j l) (hε j l),
    hAA k l, hAB i j k l, hBA i j k l]
  by_cases hij : i = j
  · subst hij
    simp [covMatrix]
  · have h0 : covariance (fun ω => ε i ω k) (fun ω => ε j ω l) μ = 0 :=
      hεε i j hij k l
    simp [hij, h0, covMatrix]

/-- **`thm:joint-candidate-assay-closure` (ii), the sequential update shift.**

Observing `z_{n+1,S}` shifts the predictive mean of assay `a` of *any* candidate `X_j` by
`φ_{j,a}ᵀ Σ_W Φ_{n+1,S}ᵀ Σ_{pred,S}⁻¹ (z_{n+1,S} - μ̂_{n+1,S})`. This is Gaussian
conditioning applied to the cross-covariance `Φ(X_j) Σ_W Φ_{n+1,S}ᵀ` of part (i).

What is formalized here is the *algebraic* content of that shift: the mean correction
written against the parameter covariance equals the same correction written against the
cross-covariance `Φ_S Σ_W φ_{j,a}` of part (i). The identity requires `Σ_W` to be
symmetric — true of any covariance, and a genuine hypothesis, since without it the two
expressions differ by `φᵀ(Σ_W - Σ_Wᵀ)Φ_Sᵀ w`. The distributional step (that the Gaussian
posterior *has* this mean) is Gaussian conditioning, which Mathlib lacks; see the note
after `Poma.schur_mean_factorCov`. -/
theorem sequential_update_shift {S : Type*} [Fintype S] [DecidableEq S]
    (SigW : Matrix p p ℝ) (φja : p → ℝ) (ΦS : Matrix S p ℝ)
    (SigPredS : Matrix S S ℝ) (d : S → ℝ) (hsymm : SigW.IsSymm) :
    φja ⬝ᵥ (SigW *ᵥ (ΦSᵀ *ᵥ (SigPredS⁻¹ *ᵥ d)))
      = (ΦS *ᵥ (SigW *ᵥ φja)) ⬝ᵥ (SigPredS⁻¹ *ᵥ d) := by
  have hkey : φja ᵥ* SigW = SigW *ᵥ φja := by
    conv_rhs => rw [← Matrix.vecMul_transpose, hsymm.eq]
  have hv : (φja ᵥ* SigW) ᵥ* ΦSᵀ = ΦS *ᵥ (SigW *ᵥ φja) := by
    rw [Matrix.vecMul_transpose, hkey]
  calc φja ⬝ᵥ (SigW *ᵥ (ΦSᵀ *ᵥ (SigPredS⁻¹ *ᵥ d)))
      = (φja ᵥ* SigW) ⬝ᵥ (ΦSᵀ *ᵥ (SigPredS⁻¹ *ᵥ d)) := Matrix.dotProduct_mulVec _ _ _
    _ = ((φja ᵥ* SigW) ᵥ* ΦSᵀ) ⬝ᵥ (SigPredS⁻¹ *ᵥ d) := Matrix.dotProduct_mulVec _ _ _
    _ = (ΦS *ᵥ (SigW *ᵥ φja)) ⬝ᵥ (SigPredS⁻¹ *ᵥ d) := by rw [hv]

/-- **`thm:joint-candidate-assay-closure` (iii), spectral-truncation KL bound.**

Truncating `Σ_W` to its top-`r'` eigenpairs costs at most
`‖Φ_S‖_F² / (2 σ_min(D_S)) · tr(Σ_W - Σ_{W,r'})`
in KL divergence; the trace of the residual is the discarded eigenvalue tail
`∑_{ℓ>r'} λ_ℓ(Σ_W)`.

Here `σ_min(D_S)` is supplied as a quadratic-form lower bound (`hDS`) and `‖Φ_S‖_F²` as
`tr(Φ_Sᵀ Φ_S)`, avoiding any eigenvalue-extraction API.

Proved with the primitives of `Poma/Mathlib/PsdTrace.lean`. Writing `Σ₀`, `Σ₁` for the
truncated and full predictive covariances and `M = Φ_S Δ Φ_Sᵀ ⪰ 0` for their difference:

* the trace term is *non-positive*: `tr(Σ₁⁻¹Σ₀) - n = -tr(Σ₁⁻¹M) ≤ 0`, by self-duality of
  the PSD cone (`trace_mul_nonneg`);
* the log-determinant term obeys `log(det Σ₁/det Σ₀) ≤ tr(Σ₀⁻¹M)`, by applying
  `log_det_le_trace_sub` to the congruence `Y = Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}`, whose determinant
  is the ratio and whose trace is `n + tr(Σ₀⁻¹M)`;
* `tr(Σ₀⁻¹M) ≤ tr(M)/σ_min` and `tr(M) = tr(Φ_SᵀΦ_S Δ) ≤ tr(Φ_SᵀΦ_S) tr(Δ)`, both from
  `trace_mul_le_of_quadForm_le`, which replaces von Neumann's trace inequality: it is
  weaker in general but exact for the two quadratic-form bounds needed here
  (`quadForm_inv_le` and the Frobenius bound `quadForm_transpose_mul_le`).

Three hypotheses are added relative to the first encoding, all automatic in context and
all genuinely required: `D_S` symmetric (it is diagonal in the manuscript), `Σ_{W,r'} ⪰ 0`
(it is a truncated covariance — without it `Σ₀` need not be positive definite and the KL
is undefined), and `σ_min ≥ 0` already present. -/
theorem truncation_kl_bound {S : Type*} [Fintype S] [DecidableEq S]
    (DS : Matrix S S ℝ) (ΦS : Matrix S p ℝ) (SigW SigWr : Matrix p p ℝ)
    (σmin : ℝ) (hσ : 0 < σmin)
    (hDSsymm : DS.IsHermitian)
    (hDS : ∀ v : S → ℝ, σmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (DS *ᵥ v))
    (hWr : SigWr.PosSemidef)
    (hΔ : (SigW - SigWr).PosSemidef) :
    gaussianKL (DS + ΦS * SigWr * ΦSᵀ) (DS + ΦS * SigW * ΦSᵀ)
      ≤ (ΦSᵀ * ΦS).trace / (2 * σmin) * (SigW - SigWr).trace := by
  classical
  have hcT : ΦSᴴ = ΦSᵀ := Matrix.conjTranspose_eq_transpose_of_trivial ΦS
  set Δ : Matrix p p ℝ := SigW - SigWr with hΔdef
  set M : Matrix S S ℝ := ΦS * Δ * ΦSᵀ with hMdef
  set R0 : Matrix S S ℝ := DS + ΦS * SigWr * ΦSᵀ with hR0def
  set R1 : Matrix S S ℝ := DS + ΦS * SigW * ΦSᵀ with hR1def
  -- Positive semidefiniteness of the pieces.
  have hWpsd : SigW.PosSemidef := by
    have h : SigW = SigWr + Δ := by rw [hΔdef]; abel
    rw [h]; exact hWr.add hΔ
  have hMpsd : M.PosSemidef := by
    rw [hMdef, ← hcT]; exact hΔ.mul_mul_conjTranspose_same ΦS
  have hMrpsd : (ΦS * SigWr * ΦSᵀ).PosSemidef := by
    rw [← hcT]; exact hWr.mul_mul_conjTranspose_same ΦS
  have hMwpsd : (ΦS * SigW * ΦSᵀ).PosSemidef := by
    rw [← hcT]; exact hWpsd.mul_mul_conjTranspose_same ΦS
  have hR1eq : R1 = R0 + M := by
    rw [hR1def, hR0def, hMdef, hΔdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hR0eq : R0 = R1 - M := by rw [hR1eq]; abel
  -- Quadratic-form lower bounds, hence positive definiteness.
  have hquad : ∀ N : Matrix S S ℝ, N.PosSemidef →
      ∀ v : S → ℝ, σmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((DS + N) *ᵥ v) := by
    intro N hN v
    have h1 := hDS v
    have h2 : 0 ≤ v ⬝ᵥ (N *ᵥ v) := by simpa using hN.dotProduct_mulVec_nonneg v
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  have hR0quad : ∀ v : S → ℝ, σmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R0 *ᵥ v) := by
    rw [hR0def]; exact hquad _ hMrpsd
  have hR1quad : ∀ v : S → ℝ, σmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (R1 *ᵥ v) := by
    rw [hR1def]; exact hquad _ hMwpsd
  have hR0symm : R0.IsHermitian := by rw [hR0def]; exact hDSsymm.add hMrpsd.1
  have hR1symm : R1.IsHermitian := by rw [hR1def]; exact hDSsymm.add hMwpsd.1
  have hposdef : ∀ N : Matrix S S ℝ, N.IsHermitian →
      (∀ v : S → ℝ, σmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v)) → N.PosDef := by
    intro N hNs hNq
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hNs ?_
    intro x hx
    have hxx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (dotProduct_self_nonneg x) fun h =>
        hx (dotProduct_self_eq_zero.mp h.symm)
    have h := hNq x
    have : 0 < x ⬝ᵥ (N *ᵥ x) := lt_of_lt_of_le (by positivity) h
    simpa using this
  have hR0pd : R0.PosDef := hposdef R0 hR0symm hR0quad
  have hR1pd : R1.PosDef := hposdef R1 hR1symm hR1quad
  have hR0det : 0 < R0.det := hR0pd.det_pos
  have hR1det : 0 < R1.det := hR1pd.det_pos
  have hR0unit : IsUnit R0.det := isUnit_iff_ne_zero.mpr (ne_of_gt hR0det)
  have hR1unit : IsUnit R1.det := isUnit_iff_ne_zero.mpr (ne_of_gt hR1det)
  -- (A) The trace term is non-positive.
  have hR1inv : (R1⁻¹).PosSemidef :=
    inv_posSemidef_of_quadForm R1 σmin hR1symm hR1unit hR1quad hσ.le
  have hA : (R1⁻¹ * R0).trace = (Fintype.card S : ℝ) - (R1⁻¹ * M).trace := by
    have h : R1⁻¹ * R0 = 1 - R1⁻¹ * M := by
      rw [hR0eq, Matrix.mul_sub, Matrix.nonsing_inv_mul R1 hR1unit]
    rw [h, Matrix.trace_sub, Matrix.trace_one]
  have hAnn : 0 ≤ (R1⁻¹ * M).trace := trace_mul_nonneg hR1inv hMpsd
  -- (B) The log-determinant term, through the congruence `Y = Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}`.
  have hR0inv : (R0⁻¹).PosSemidef :=
    inv_posSemidef_of_quadForm R0 σmin hR0symm hR0unit hR0quad hσ.le
  set T : Matrix S S ℝ := psdSqrt R0⁻¹ with hTdef
  have hTt : Tᵀ = T := by rw [hTdef]; exact psdSqrt_transpose hR0inv
  have hTT : T * T = R0⁻¹ := by rw [hTdef]; exact psdSqrt_mul_self hR0inv
  have hdetT : T.det * T.det = (R0.det)⁻¹ := by
    have h : (T * T).det = T.det * T.det := Matrix.det_mul T T
    rw [hTT, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h
    exact h.symm
  have hTunit : IsUnit T.det := by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h, mul_zero] at hdetT
    exact (inv_ne_zero (ne_of_gt hR0det)) hdetT.symm
  have hTmove : ∀ x w : S → ℝ, x ⬝ᵥ (T *ᵥ w) = (T *ᵥ x) ⬝ᵥ w := by
    intro x w
    rw [Matrix.dotProduct_mulVec]
    congr 1
    rw [← Matrix.vecMul_transpose, hTt]
  set Y : Matrix S S ℝ := T * R1 * T with hYdef
  have hR1T : R1ᵀ = R1 := Matrix.isHermitian_iff_isSymm.mp hR1symm
  have hYsymm : Y.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hYdef,
      Matrix.transpose_mul, Matrix.transpose_mul, hTt, hR1T, Matrix.mul_assoc]
  have hYquad : ∀ x : S → ℝ, x ⬝ᵥ (Y *ᵥ x) = (T *ᵥ x) ⬝ᵥ (R1 *ᵥ (T *ᵥ x)) := by
    intro x
    rw [hYdef, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hTmove]
  have hYpd : Y.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hYsymm ?_
    intro x hx
    have hTx : T *ᵥ x ≠ 0 := by
      intro h
      refine hx ?_
      have h2 := congrArg (fun v => T⁻¹ *ᵥ v) h
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hTunit,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    have hxx : 0 < (T *ᵥ x) ⬝ᵥ (T *ᵥ x) :=
      lt_of_le_of_ne (dotProduct_self_nonneg _) fun h =>
        hTx (dotProduct_self_eq_zero.mp h.symm)
    have h := hR1quad (T *ᵥ x)
    have hpos : 0 < (T *ᵥ x) ⬝ᵥ (R1 *ᵥ (T *ᵥ x)) :=
      lt_of_lt_of_le (by positivity) h
    rw [← hYquad x] at hpos
    simpa using hpos
  have hYdet : Y.det = R1.det / R0.det := by
    rw [hYdef, Matrix.det_mul, Matrix.det_mul]
    calc T.det * R1.det * T.det = R1.det * (T.det * T.det) := by ring
      _ = R1.det * (R0.det)⁻¹ := by rw [hdetT]
      _ = R1.det / R0.det := (div_eq_mul_inv _ _).symm
  have hYtrace : Y.trace = (Fintype.card S : ℝ) + (R0⁻¹ * M).trace := by
    have h1 : Y.trace = (R0⁻¹ * R1).trace := by
      rw [hYdef, Matrix.trace_mul_comm (T * R1) T, ← Matrix.mul_assoc, hTT]
    have h2 : R0⁻¹ * R1 = 1 + R0⁻¹ * M := by
      rw [hR1eq, Matrix.mul_add, Matrix.nonsing_inv_mul R0 hR0unit]
    rw [h1, h2, Matrix.trace_add, Matrix.trace_one]
  have hB : Real.log (R1.det / R0.det) ≤ (R0⁻¹ * M).trace := by
    have h := log_det_le_trace_sub Y hYpd
    rw [hYdet, hYtrace] at h
    linarith
  -- (C) and (D): the two quadratic-form bounds.
  have hC : (R0⁻¹ * M).trace ≤ M.trace / σmin := by
    have hq : ∀ x : S → ℝ, x ⬝ᵥ (R0⁻¹ *ᵥ x) ≤ σmin⁻¹ * (x ⬝ᵥ x) := by
      intro x
      rw [← div_eq_inv_mul]
      exact quadForm_inv_le R0 σmin hσ hR0unit hR0quad x
    have h := trace_mul_le_of_quadForm_le R0⁻¹ σmin⁻¹ hq hMpsd
    rwa [← div_eq_inv_mul] at h
  have hMtrace : M.trace = ((ΦSᵀ * ΦS) * Δ).trace := by
    rw [hMdef, Matrix.trace_mul_comm (ΦS * Δ) ΦSᵀ, Matrix.mul_assoc]
  have hD : M.trace ≤ (ΦSᵀ * ΦS).trace * Δ.trace := by
    rw [hMtrace]
    exact trace_mul_le_of_quadForm_le (ΦSᵀ * ΦS) ((ΦSᵀ * ΦS).trace)
      (quadForm_transpose_mul_le ΦS) hΔ
  -- Assemble.
  have hdiv : M.trace / σmin ≤ (ΦSᵀ * ΦS).trace * Δ.trace / σmin :=
    div_le_div_of_nonneg_right hD hσ.le
  rw [gaussianKL, hA]
  have hfinal : (ΦSᵀ * ΦS).trace / (2 * σmin) * Δ.trace
      = (1 / 2 : ℝ) * ((ΦSᵀ * ΦS).trace * Δ.trace / σmin) := by
    field_simp
  rw [hfinal]
  have hkey : Real.log (R1.det / R0.det) ≤ (ΦSᵀ * ΦS).trace * Δ.trace / σmin := by
    linarith
  linarith

/-! ## Shared-posterior mutation scaling -/

/-- The epistemic variance of a linear readout is the quadratic form of the weight
posterior covariance. This is the identity that makes the mutation bound meaningful.

`MEDIUM`: `covariance_sum_left`/`covariance_sum_right` expansion of
`variance (fun ω => ∑ a, c a * w ω a)`. -/
theorem variance_linear_readout {Ω : Type*} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → p → ℝ) (c : p → ℝ)
    (hw : ∀ a, MemLp (fun ω => w ω a) 2 μ) :
    variance (fun ω => c ⬝ᵥ w ω) μ = c ⬝ᵥ (covMatrix μ w w *ᵥ c) := by
  have hmem : ∀ a, MemLp (fun ω => c a * w ω a) 2 μ := fun a => (hw a).const_mul _
  have hsumLp : MemLp (fun ω => ∑ a, c a * w ω a) 2 μ :=
    memLp_two_finset_sum _ fun a _ => hmem a
  have hdot : (fun ω => c ⬝ᵥ w ω) = fun ω => ∑ a, c a * w ω a := rfl
  rw [hdot, ← covariance_self hsumLp.aestronglyMeasurable.aemeasurable,
    covariance_fun_sum_fun_sum hmem hmem]
  have hcov : ∀ a b, covariance (fun ω => c a * w ω a) (fun ω => c b * w ω b) μ
      = c a * (c b * covariance (fun ω => w ω a) (fun ω => w ω b) μ) := by
    intro a b
    rw [covariance_const_mul_left, covariance_const_mul_right]
  simp only [hcov, dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **`thm:mutation-and-info-gain` (i).**

With a *shared* weight draw, the differential epistemic variance of two candidates is
`‖(φ(X₁) - φ(X₂))ᵀ L_W‖²`, which the operator norm and a local Lipschitz bound control by
`‖Σ_W‖_op L² d(X₁,X₂)²`. The shared draw is what makes this `O(d²)` rather than the sum
of two marginal variances. -/
theorem epistemic_var_diff_le (LW : Matrix p r' ℝ) (φ₁ φ₂ : p → ℝ)
    (opNorm L d : ℝ)
    (hop : ∀ v : p → ℝ, (LWᵀ *ᵥ v) ⬝ᵥ (LWᵀ *ᵥ v) ≤ opNorm * (v ⬝ᵥ v))
    (hLip : (φ₁ - φ₂) ⬝ᵥ (φ₁ - φ₂) ≤ L ^ 2 * d ^ 2)
    (hopNonneg : 0 ≤ opNorm) :
    (LWᵀ *ᵥ (φ₁ - φ₂)) ⬝ᵥ (LWᵀ *ᵥ (φ₁ - φ₂)) ≤ opNorm * (L ^ 2 * d ^ 2) :=
  le_trans (hop (φ₁ - φ₂)) (by nlinarith [hLip])

/-- **`thm:mutation-and-info-gain` (ii), Woodbury assay information gain.**

The Gaussian mutual information between disjoint assay blocks collapses to three
`r̃ × r̃` log-determinants: the `log det D` terms cancel because `D_{A∪B}` is block
diagonal, and `M_{A∪B} = M_A + M_B`. The cost is therefore independent of `|A|`.

`MEDIUM-HARD`: `det_factorCov` on each block plus `Matrix.det_fromBlocks` bookkeeping on
the union. -/
theorem gaussian_mi_det_identity {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (DA : Matrix A A ℝ) (DB : Matrix B B ℝ) (UA : Matrix A r ℝ) (UB : Matrix B r ℝ)
    (hDA : IsUnit DA.det) (hDB : IsUnit DB.det)
    (hCA : (capacitance DA UA).det ≠ 0) (hCB : (capacitance DB UB).det ≠ 0) :
    Real.log (factorCov DA UA).det + Real.log (factorCov DB UB).det
        - (Real.log DA.det + Real.log DB.det)
      = Real.log (capacitance DA UA).det + Real.log (capacitance DB UB).det := by
  rw [det_factorCov DA UA hDA, det_factorCov DB UB hDB,
      Real.log_mul hDA.ne_zero hCA, Real.log_mul hDB.ne_zero hCB]
  ring

/-- The union-block step of `thm:mutation-and-info-gain` (ii):
`M_{A∪B} = M_A + M_B` when `D` is block diagonal, so the third log-determinant is
`det (I + M_A + M_B)`.

`MEDIUM-HARD`. -/
theorem capacitance_union_add {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (DA : Matrix A A ℝ) (DB : Matrix B B ℝ) (UA : Matrix A r ℝ) (UB : Matrix B r ℝ)
    (hDA : IsUnit DA.det) (hDB : IsUnit DB.det) :
    capacitance (Matrix.fromBlocks DA 0 0 DB) (Matrix.of fun i => Sum.elim (UA ·) (UB ·) i)
      = capacitance DA UA + capacitance DB UB - 1 := by
  have hinv : (Matrix.fromBlocks DA 0 0 DB)⁻¹
      = Matrix.fromBlocks DA⁻¹ 0 0 DB⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ hDA, Matrix.mul_nonsing_inv _ hDB]
  have hkey : (Matrix.of fun i => Sum.elim (UA ·) (UB ·) i)ᵀ
        * Matrix.fromBlocks DA⁻¹ 0 0 DB⁻¹
        * (Matrix.of fun i => Sum.elim (UA ·) (UB ·) i)
      = UAᵀ * DA⁻¹ * UA + UBᵀ * DB⁻¹ * UB := by
    ext x y
    simp [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type,
      Matrix.transpose_apply, Function.swap, Finset.mul_sum, Finset.sum_mul]
  simp only [capacitance, hinv, hkey]
  abel

/-! ## Observed-path posterior identity and its TV consequence -/

variable {W : Type*} [MeasurableSpace W]

/-- KL divergence between two densities with respect to a common reference measure. -/
def klDensity (ν : Measure W) (q pdf : W → ℝ) : ℝ :=
  ∫ w, q w * Real.log (q w / pdf w) ∂ν

/-- **`prop:app-adaptive-mixed-tv` (i), the observed-path identity.**

The adaptive-policy factors `∏ₜ πₜ(xₜ ∣ 𝒟ₜ₋₁)` do not depend on the parameter, so they
are a constant in `w` and cancel on normalization. This is why an adaptively collected
trajectory has the same posterior as a fixed design. -/
theorem normalize_const_mul (ν : Measure W) (f : W → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hInt : ∫ v, f v ∂ν ≠ 0) (w : W) :
    (c * f w) / (∫ v, c * f v ∂ν) = f w / (∫ v, f v ∂ν) := by
  rw [integral_const_mul]
  field_simp

/-- **`prop:app-adaptive-mixed-tv` (ii), the exact reverse-KL identity.**

If `p = Z⁻¹ q e^Δ` with `Z = E_q[e^Δ]`, then
`KL(q ‖ p) = log E_q[e^Δ] - E_q[Δ]`,
which is `≥ 0` with equality iff `Δ` is `q`-a.e. constant (exact Gaussianity).

`MEDIUM`: `Real.log_div`, `Real.log_exp` and linearity of the integral. -/
theorem klDensity_tilt_identity (ν : Measure W) (q Δ : W → ℝ) (Z : ℝ)
    (hq : ∀ w, 0 < q w) (hZ : Z = ∫ w, q w * Real.exp (Δ w) ∂ν) (hZpos : 0 < Z)
    (hq1 : ∫ w, q w ∂ν = 1)
    (hintΔ : Integrable (fun w => q w * Δ w) ν) (hintq : Integrable q ν) :
    klDensity ν q (fun w => q w * Real.exp (Δ w) / Z)
      = Real.log Z - ∫ w, q w * Δ w ∂ν := by
  unfold klDensity
  calc ∫ w, q w * Real.log (q w / (q w * Real.exp (Δ w) / Z)) ∂ν
      = ∫ w, (Real.log Z * q w - q w * Δ w) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        show q w * Real.log (q w / (q w * Real.exp (Δ w) / Z))
            = Real.log Z * q w - q w * Δ w
        have hqw : q w ≠ 0 := ne_of_gt (hq w)
        have hew : Real.exp (Δ w) ≠ 0 := Real.exp_ne_zero _
        have h1 : q w / (q w * Real.exp (Δ w) / Z) = Z / Real.exp (Δ w) := by
          field_simp
        rw [h1, Real.log_div (ne_of_gt hZpos) hew, Real.log_exp]
        ring
    _ = Real.log Z * (∫ w, q w ∂ν) - ∫ w, q w * Δ w ∂ν := by
        rw [integral_sub (hintq.const_mul _) hintΔ, integral_const_mul]
    _ = Real.log Z - ∫ w, q w * Δ w ∂ν := by rw [hq1]; ring

/-- **`prop:app-adaptive-mixed-tv` (iii), first half**: the variational bound.

Every decision event is a `[0,1]`-valued test function, so the difference of its
probabilities under the Laplace and exact posteriors is at most their total variation
distance.

Proved by the *centering trick*: writing `r = dμ/dν`, the difference of integrals is
`∫ f (r - 1) dν`, and since `∫ (r - 1) dν = 0` we may replace `f` by the centered
`f - ½`, which is bounded by `½` in absolute value. That halving is exactly what turns
Mathlib's unnormalized `tvDist` into the manuscript's `‖·‖_TV ∈ [0,1]`; stating the
bound with `tvDist` on the right would be a factor of two weaker than the truth.

Absolute continuity `μ ≪ ν` is assumed; in the manuscript's use (Laplace vs exact
posterior, both with everywhere-positive densities) it holds. -/
theorem bounded_integral_diff_le_tv (μ ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (f : W → ℝ) (hmeas : Measurable f) (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ w, f w ∂μ) - (∫ w, f w ∂ν)| ≤ tv μ ν := by
  set r : W → ℝ := fun w => (μ.rnDeriv ν w).toReal with hrdef
  have hrmeas : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hrint : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ w, r w ∂ν = 1 := by
    rw [hrdef, Measure.integral_toReal_rnDeriv hμν]
    simp [Measure.real]
  -- `f` is bounded and measurable, hence integrable against either probability measure.
  have hbd : ∀ w, ‖f w‖ ≤ 1 := by
    intro w
    rcases hf w with ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hfν : Integrable f ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall hbd)
  have hC : Integrable (fun w => r w - 1) ν := hrint.sub (integrable_const 1)
  have hC0 : ∫ w, (r w - 1) ∂ν = 0 := by
    rw [integral_sub hrint (integrable_const 1), hr1]
    simp
  have hA : Integrable (fun w => f w * r w) ν :=
    hrint.bdd_mul hmeas.aestronglyMeasurable (.of_forall hbd)
  -- The centered integrand, bounded by `½ |r - 1|`.
  have hhalf : ∀ w, |f w - 1 / 2| ≤ 1 / 2 := by
    intro w
    rcases hf w with ⟨h0, h1⟩
    rw [abs_le]
    constructor <;> linarith
  have hg : Integrable (fun w => (f w - 1 / 2) * (r w - 1)) ν :=
    hC.bdd_mul (hmeas.sub_const _).aestronglyMeasurable
      (.of_forall fun w => by simpa [Real.norm_eq_abs] using hhalf w)
  have hmul : ∫ w, f w * r w ∂ν = ∫ w, f w ∂μ := by
    rw [← MeasureTheory.integral_toReal_rnDeriv_mul hμν (f := f)]
    exact integral_congr_ae (.of_forall fun w => mul_comm _ _)
  -- Centering: the `½` contributes nothing because `∫ (r - 1) dν = 0`.
  have key : ∫ w, (f w - 1 / 2) * (r w - 1) ∂ν
      = (∫ w, f w ∂μ) - ∫ w, f w ∂ν := by
    calc ∫ w, (f w - 1 / 2) * (r w - 1) ∂ν
        = ∫ w, ((f w * r w - f w) - 1 / 2 * (r w - 1)) ∂ν :=
          integral_congr_ae (.of_forall fun w => by ring)
      _ = (∫ w, (f w * r w - f w) ∂ν) - ∫ w, 1 / 2 * (r w - 1) ∂ν :=
          integral_sub (hA.sub hfν) (hC.const_mul _)
      _ = ((∫ w, f w * r w ∂ν) - ∫ w, f w ∂ν) - 1 / 2 * ∫ w, (r w - 1) ∂ν := by
          rw [integral_sub hA hfν, integral_const_mul]
      _ = (∫ w, f w ∂μ) - ∫ w, f w ∂ν := by rw [hmul, hC0]; ring
  rw [← key]
  calc |∫ w, (f w - 1 / 2) * (r w - 1) ∂ν|
      ≤ ∫ w, |(f w - 1 / 2) * (r w - 1)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ w, 1 / 2 * |r w - 1| ∂ν := by
        refine integral_mono hg.abs (hC.abs.const_mul _) fun w => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hhalf w) (abs_nonneg _)
    _ = 1 / 2 * ∫ w, |r w - 1| ∂ν := integral_const_mul _ _
    _ = tv μ ν := by
        rw [tv, tvDist_eq_integral_abs_rnDeriv_of_ac hμν]
        rw [show (fun x => |1 - (μ.rnDeriv ν x).toReal|) = fun x => |r x - 1| from
          funext fun x => by rw [hrdef, abs_sub_comm]]
        ring

/-- **`prop:app-adaptive-mixed-tv` (iii), second half**: Pinsker's inequality in density
form, `∫|q - p| ≤ √(2 KL(q ‖ p))`, i.e. `TV ≤ √(KL/2)`.

Pinsker's inequality is **not** in Mathlib. It is built here from two pieces constructed
in `Poma/Mathlib/Pinsker.lean`:

* `Poma.three_mul_sq_sub_one_le` — the sharp scalar bound
  `3(t-1)² ≤ (t log t - t + 1)(2t+4)`, proved by elementary calculus;
* `Poma.sq_integral_mul_le` — Cauchy–Schwarz in squared form.

Writing `|q - p| = F · G` with `F² = 3(q-p)²/(2q+4p)` and `G² = (2q+4p)/3`, the scalar
bound gives `∫F² ≤ KL` while normalization gives `∫G² = 2` exactly, so
`(∫|q-p|)² ≤ 2 KL`.

The integrability hypotheses are the minimal ones: both densities and the KL integrand
must be integrable (the `F²` integrability is *derived*, by domination). -/
theorem pinsker_density (ν : Measure W) (q pdf : W → ℝ)
    (hq : ∀ w, 0 < q w) (hp : ∀ w, 0 < pdf w)
    (hqm : Measurable q) (hpm : Measurable pdf)
    (hqI : ∫ w, q w ∂ν = 1) (hpI : ∫ w, pdf w ∂ν = 1)
    (hqint : Integrable q ν) (hpint : Integrable pdf ν)
    (hklint : Integrable (fun w => q w * Real.log (q w / pdf w)) ν) :
    ∫ w, |q w - pdf w| ∂ν ≤ Real.sqrt (2 * klDensity ν q pdf) := by
  set F : W → ℝ := fun w => Real.sqrt (3 * (q w - pdf w) ^ 2 / (2 * q w + 4 * pdf w))
    with hFdef
  set G : W → ℝ := fun w => Real.sqrt ((2 * q w + 4 * pdf w) / 3) with hGdef
  set U : W → ℝ := fun w => q w * Real.log (q w / pdf w) - q w + pdf w with hUdef
  have hden : ∀ w, 0 < 2 * q w + 4 * pdf w := fun w => by
    have := hq w; have := hp w; linarith
  have hdne : ∀ w, 2 * q w + 4 * pdf w ≠ 0 := fun w => ne_of_gt (hden w)
  have hdne' : ∀ w, q w * 2 + pdf w * 4 ≠ 0 := fun w => by
    have := hden w; intro h; linarith
  have hFarg : ∀ w, 0 ≤ 3 * (q w - pdf w) ^ 2 / (2 * q w + 4 * pdf w) := fun w =>
    div_nonneg (by positivity) (hden w).le
  have hGarg : ∀ w, 0 ≤ (2 * q w + 4 * pdf w) / 3 := fun w =>
    div_nonneg (hden w).le (by norm_num)
  have hF0 : ∀ w, 0 ≤ F w := fun w => Real.sqrt_nonneg _
  have hG0 : ∀ w, 0 ≤ G w := fun w => Real.sqrt_nonneg _
  -- `F · G = |q - p|` pointwise.
  have hFG : ∀ w, F w * G w = |q w - pdf w| := by
    intro w
    rw [hFdef, hGdef, ← Real.sqrt_mul (hFarg w)]
    rw [show 3 * (q w - pdf w) ^ 2 / (2 * q w + 4 * pdf w)
        * ((2 * q w + 4 * pdf w) / 3) = (q w - pdf w) ^ 2 by
      field_simp [hdne w, hdne' w]]
    exact Real.sqrt_sq_eq_abs _
  have hFsq : ∀ w, F w ^ 2 = 3 * (q w - pdf w) ^ 2 / (2 * q w + 4 * pdf w) := fun w =>
    Real.sq_sqrt (hFarg w)
  have hGsq : ∀ w, G w ^ 2 = (2 * q w + 4 * pdf w) / 3 := fun w =>
    Real.sq_sqrt (hGarg w)
  -- The scalar Pinsker bound, transported to the densities.
  have hdom : ∀ w, F w ^ 2 ≤ U w := by
    intro w
    have hpne : pdf w ≠ 0 := ne_of_gt (hp w)
    have hscal := three_mul_sq_sub_one_le (q w / pdf w)
      (div_nonneg (hq w).le (hp w).le)
    have h := mul_le_mul_of_nonneg_right hscal (mul_pos (hp w) (hp w)).le
    have e1 : 3 * (q w / pdf w - 1) ^ 2 * (pdf w * pdf w)
        = 3 * (q w - pdf w) ^ 2 := by field_simp
    have e2 : (q w / pdf w * Real.log (q w / pdf w) - q w / pdf w + 1)
          * (2 * (q w / pdf w) + 4) * (pdf w * pdf w)
        = (q w * Real.log (q w / pdf w) - q w + pdf w)
          * (2 * q w + 4 * pdf w) := by field_simp
    rw [e1, e2] at h
    rw [hFsq w, div_le_iff₀ (hden w), hUdef]
    exact h
  -- Integrability bookkeeping.
  have hklq : Integrable (fun w => q w * Real.log (q w / pdf w) - q w) ν :=
    hklint.sub hqint
  have hUint : Integrable U ν := by
    rw [hUdef]
    exact hklq.add hpint
  have hFmeas : AEStronglyMeasurable F ν := by
    rw [hFdef]
    exact (Real.continuous_sqrt.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable G ν := by
    rw [hGdef]
    exact (Real.continuous_sqrt.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hFsqint : Integrable (fun w => F w ^ 2) ν := by
    refine Integrable.mono' hUint (hFmeas.pow 2) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom w
  have hGsqint : Integrable (fun w => G w ^ 2) ν := by
    have hb : Integrable (fun w => (2 * q w + 4 * pdf w) / 3) ν :=
      ((hqint.const_mul 2).add (hpint.const_mul 4)).div_const 3
    exact hb.congr (.of_forall fun w => (hGsq w).symm)
  have hFmem : MemLp F 2 ν := (memLp_two_iff_integrable_sq hFmeas).mpr hFsqint
  have hGmem : MemLp G 2 ν := (memLp_two_iff_integrable_sq hGmeas).mpr hGsqint
  -- `∫ G² = 2` exactly, by normalization of both densities.
  have hGtot : ∫ w, G w ^ 2 ∂ν = 2 := by
    rw [integral_congr_ae (.of_forall hGsq), integral_div,
      integral_add (hqint.const_mul 2) (hpint.const_mul 4),
      integral_const_mul, integral_const_mul, hqI, hpI]
    norm_num
  -- `∫ U = KL`, since the `-q + p` part cancels.
  have hUtot : ∫ w, U w ∂ν = klDensity ν q pdf := by
    have e : ∫ w, U w ∂ν
        = ∫ w, ((q w * Real.log (q w / pdf w) - q w) + pdf w) ∂ν :=
      integral_congr_ae (.of_forall fun w => by rw [hUdef])
    rw [e, integral_add hklq hpint, integral_sub hklint hqint, hqI, hpI, klDensity]
    ring
  have hFtot : ∫ w, F w ^ 2 ∂ν ≤ klDensity ν q pdf := by
    rw [← hUtot]
    exact integral_mono hFsqint hUint hdom
  -- Cauchy–Schwarz.
  have hCS := sq_integral_mul_le ν F G hF0 hG0 hFmem hGmem
  rw [integral_congr_ae (.of_forall hFG), hGtot] at hCS
  have hnonneg : 0 ≤ ∫ w, |q w - pdf w| ∂ν := integral_nonneg fun w => abs_nonneg _
  have hkl0 : 0 ≤ klDensity ν q pdf :=
    le_trans (integral_nonneg fun w => sq_nonneg _) hFtot
  rw [Real.le_sqrt hnonneg (by linarith)]
  nlinarith [hCS, hFtot]

end Poma
