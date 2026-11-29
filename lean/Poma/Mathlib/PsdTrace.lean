import Mathlib

/-!
# Trace inequalities for positive semidefinite matrices

Mathlib has `Matrix.PosSemidef`, `Matrix.PosSemidef.trace_nonneg`, the matrix square root
through the continuous functional calculus (`CFC.sqrt`), and the eigenvalue API for
Hermitian matrices — but none of the *trace inequalities* that Gaussian log-determinant
estimates need. This file supplies them, over `ℝ`:

* `quadForm_inv_le` — if `A`'s quadratic form dominates `σ‖·‖²` then `A⁻¹`'s is dominated
  by `σ⁻¹‖·‖²`. Proved by Cauchy–Schwarz, with no spectral theory.
* `quadForm_transpose_mul_le` — `‖Ax‖² ≤ tr(AᵀA) ‖x‖²`, the Frobenius bound.
* `trace_mul_le_of_quadForm_le` — `tr(AM) ≤ c · tr M` for positive semidefinite `M` when
  `A`'s quadratic form is dominated by `c‖·‖²`. This is the substitute for von Neumann's
  trace inequality: it is weaker in general but is exactly what log-determinant bounds use,
  and it avoids singular values entirely.
* `trace_mul_nonneg` — `0 ≤ tr(AM)` for positive semidefinite `A, M` (self-duality of the
  PSD cone).
* `log_det_le_trace_sub` — `log det X ≤ tr X - n` for positive definite `X`, from
  `log λ ≤ λ - 1` applied to the eigenvalues.
-/

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Poma

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## Cauchy–Schwarz for the dot product -/

theorem sq_dotProduct_le (x y : n → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem dotProduct_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-! ## Quadratic-form bounds -/

/-- **The quadratic form of an inverse is controlled by the reciprocal bound.**

If `σ ‖v‖² ≤ vᵀAv` for all `v` with `σ > 0`, then `xᵀA⁻¹x ≤ ‖x‖²/σ`. Proved by
Cauchy–Schwarz on `⟨x, A⁻¹x⟩`; no spectral theory and no symmetry of `A` is needed. -/
theorem quadForm_inv_le (A : Matrix n n ℝ) (σ : ℝ) (hσ : 0 < σ) (hdet : IsUnit A.det)
    (hA : ∀ v : n → ℝ, σ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (x : n → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ (x ⬝ᵥ x) / σ := by
  set y : n → ℝ := A⁻¹ *ᵥ x with hy
  have hAy : A *ᵥ y = x := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hq : σ * (y ⬝ᵥ y) ≤ x ⬝ᵥ y := by
    have h := hA y
    rw [hAy, dotProduct_comm y x] at h
    exact h
  have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := sq_dotProduct_le x y
  have hQ : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg y
  have hP : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
  rcases le_or_gt (x ⬝ᵥ y) 0 with hS | hS
  · exact le_trans hS (by positivity)
  · rw [le_div_iff₀ hσ]
    nlinarith [hcs, hq, hQ, hP, hS]

/-- **Frobenius bound on a Gram quadratic form**: `‖Ax‖² ≤ tr(AᵀA) ‖x‖²`. -/
theorem quadForm_transpose_mul_le (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) ≤ (Aᵀ * A).trace * (x ⬝ᵥ x) := by
  have hlhs : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i, (∑ j, A i j * x j) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, Matrix.mulVec, sq]
  have htr : (Aᵀ * A).trace = ∑ i, ∑ j, A j i ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have hrow : ∀ i, (∑ j, A i j * x j) ^ 2 ≤ (∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
    intro i
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
    simpa [dotProduct, sq] using this
  calc x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i, (∑ j, A i j * x j) ^ 2 := hlhs
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * (x ⬝ᵥ x) := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by rw [Finset.sum_mul]
    _ = (Aᵀ * A).trace * (x ⬝ᵥ x) := by
        rw [htr]
        congr 1
        exact Finset.sum_comm

/-- The inverse of a Hermitian matrix whose quadratic form dominates `σ‖·‖²` (`σ > 0`) is
positive semidefinite. Proved from the identity `xᵀA⁻¹x = yᵀAy` at `y = A⁻¹x`. -/
theorem inv_posSemidef_of_quadForm (A : Matrix n n ℝ) (σ : ℝ)
    (hsymm : A.IsHermitian) (hdet : IsUnit A.det)
    (hA : ∀ v : n → ℝ, σ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (hσ : 0 ≤ σ) :
    (A⁻¹).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm.inv ?_
  intro x
  have hAy : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hkey : x ⬝ᵥ (A⁻¹ *ᵥ x) = (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) := by
    rw [hAy, dotProduct_comm]
  have h := hA (A⁻¹ *ᵥ x)
  have h0 : 0 ≤ σ * ((A⁻¹ *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x)) :=
    mul_nonneg hσ (dotProduct_self_nonneg _)
  have : (0 : ℝ) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by rw [hkey]; linarith
  simpa using this

/-! ## Trace inequalities through the matrix square root -/

section Sqrt

variable {M : Matrix n n ℝ}

/-- The square root of a positive semidefinite real matrix is symmetric. -/
theorem sqrt_transpose (hM : M.PosSemidef) : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  have h : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have := h.1
  rwa [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm] at this

theorem sqrt_mul_self (hM : M.PosSemidef) : CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.nonneg

/-- The diagonal entries of `B A B` are quadratic forms of `A` at the columns of `B`,
when `B` is symmetric. -/
theorem diag_mul_mul (A B : Matrix n n ℝ) (hB : Bᵀ = B) (i : n) :
    (B * A * B) i i = (fun j => B j i) ⬝ᵥ (A *ᵥ fun j => B j i) := by
  have hBsymm : ∀ p q, B p q = B q p := by
    intro p q
    have h : Bᵀ p q = B p q := by rw [hB]
    rw [← h, Matrix.transpose_apply]
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hBsymm i a]
  ring

/-- **`tr(AM) ≤ c · tr M`** for positive semidefinite `M`, when `A`'s quadratic form is
dominated by `c‖·‖²`. The substitute for von Neumann's trace inequality. -/
theorem trace_mul_le_of_quadForm_le (A : Matrix n n ℝ) (c : ℝ)
    (hA : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) (hM : M.PosSemidef) :
    (A * M).trace ≤ c * M.trace := by
  set B : Matrix n n ℝ := CFC.sqrt M with hBdef
  have hBt : Bᵀ = B := sqrt_transpose hM
  have hBB : B * B = M := sqrt_mul_self hM
  have hBsymm : ∀ p q, B p q = B q p := by
    intro p q
    have h : Bᵀ p q = B p q := by rw [hBt]
    rw [← h, Matrix.transpose_apply]
  have hrw : (A * M).trace = (B * A * B).trace := by
    rw [← hBB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hcol : ∀ i, ((fun j => B j i) ⬝ᵥ fun j => B j i) = M i i := by
    intro i
    rw [← hBB]
    simp only [Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hBsymm i j]
  calc (A * M).trace = (B * A * B).trace := hrw
    _ = ∑ i, (fun j => B j i) ⬝ᵥ (A *ᵥ fun j => B j i) := by
        rw [Matrix.trace]
        exact Finset.sum_congr rfl fun i _ => diag_mul_mul A B hBt i
    _ ≤ ∑ i, c * ((fun j => B j i) ⬝ᵥ fun j => B j i) :=
        Finset.sum_le_sum fun i _ => hA _
    _ = c * ∑ i, M i i := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hcol i
    _ = c * M.trace := by rw [Matrix.trace]; rfl

/-- **Self-duality of the PSD cone**: `0 ≤ tr(AM)` for positive semidefinite `A` and `M`. -/
theorem trace_mul_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (A * M).trace := by
  set B : Matrix n n ℝ := CFC.sqrt M with hBdef
  have hBt : Bᵀ = B := sqrt_transpose hM
  have hBB : B * B = M := sqrt_mul_self hM
  have hBh : Bᴴ = B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hBt]
  have hrw : (A * M).trace = (Bᴴ * A * B).trace := by
    rw [hBh, ← hBB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hrw]
  exact (hA.conjTranspose_mul_mul_same B).trace_nonneg

/-- The positive semidefinite square root, wrapped so that callers need not open the
matrix order scope. -/
def psdSqrt (A : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt A

theorem psdSqrt_transpose (hM : M.PosSemidef) : (psdSqrt M)ᵀ = psdSqrt M :=
  sqrt_transpose hM

theorem psdSqrt_mul_self (hM : M.PosSemidef) : psdSqrt M * psdSqrt M = M :=
  sqrt_mul_self hM

end Sqrt

/-! ## The log-determinant bound -/

/-- **`log det X ≤ tr X - n`** for positive definite `X`, from `log λ ≤ λ - 1` on the
eigenvalues. This is the concavity estimate behind every Gaussian log-determinant bound. -/
theorem log_det_le_trace_sub (X : Matrix n n ℝ) (hX : X.PosDef) :
    Real.log X.det ≤ X.trace - (Fintype.card n : ℝ) := by
  have hherm : X.IsHermitian := hX.1
  have hpos : ∀ i, 0 < hherm.eigenvalues i := fun i => hX.eigenvalues_pos i
  have hdet : X.det = ∏ i, hherm.eigenvalues i := by
    simpa using hherm.det_eq_prod_eigenvalues
  have htr : X.trace = ∑ i, hherm.eigenvalues i := by
    simpa using hherm.trace_eq_sum_eigenvalues
  rw [hdet, htr, Real.log_prod (fun i _ => ne_of_gt (hpos i))]
  have hstep : ∀ i ∈ Finset.univ,
      Real.log (hherm.eigenvalues i) ≤ hherm.eigenvalues i - 1 := fun i _ =>
    Real.log_le_sub_one_of_pos (hpos i)
  calc ∑ i, Real.log (hherm.eigenvalues i)
      ≤ ∑ i, (hherm.eigenvalues i - 1) := Finset.sum_le_sum hstep
    _ = (∑ i, hherm.eigenvalues i) - (Fintype.card n : ℝ) := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.card_univ]

end Poma
