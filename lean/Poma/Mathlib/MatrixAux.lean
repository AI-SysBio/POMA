import Mathlib

/-!
# Matrix machinery missing from Mathlib

Supporting lemmas for the POMA formalization that are general-purpose enough to be
Mathlib material. Currently:

* `trace_inv_diagonal_mul` — `tr((diagonal d)⁻¹ * S) = card` when `d` matches the diagonal
  of `S`. This is the computation behind `thm:correlation-acquisition` (i): a
  marginal-matched diagonal comparison makes the trace term of the Gaussian KL collapse,
  leaving only the log-determinant (the multivariate total correlation).
-/

noncomputable section

open Matrix

namespace Poma

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The inverse of a diagonal matrix with nonvanishing entries. -/
theorem inv_diagonal_of_ne_zero (d : K → ℝ) (hne : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have : (fun i => d i * (d i)⁻¹) = fun _ : K => (1 : ℝ) :=
    funext fun i => mul_inv_cancel₀ (hne i)
  rw [this, Matrix.diagonal_one]

/-- **The trace term of a marginal-matched Gaussian KL collapses.**

If `d` agrees with the diagonal of `S` and never vanishes, then
`tr((diagonal d)⁻¹ * S) = card K`. -/
theorem trace_inv_diagonal_mul (S : Matrix K K ℝ) (d : K → ℝ)
    (hd : ∀ i, d i = S i i) (hne : ∀ i, d i ≠ 0) :
    ((Matrix.diagonal d)⁻¹ * S).trace = (Fintype.card K : ℝ) := by
  rw [inv_diagonal_of_ne_zero d hne, Matrix.trace]
  have hone : ∀ i : K,
      ((Matrix.diagonal fun i => (d i)⁻¹) * S).diag i = 1 := by
    intro i
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← hd i]
    exact inv_mul_cancel₀ (hne i)
  rw [Finset.sum_congr rfl fun i _ => hone i]
  simp

end Poma
