import Mathlib

/-!
# Block inverses and the Schur decomposition of a quadratic form

Mathlib's `Matrix.invOf_fromBlocks₂₂_eq` gives the block inverse of
`fromBlocks A B C D`, but only through `Invertible` instances and `⅟`, and it says nothing
about quadratic forms. The two results here fill both gaps for the symmetric case, which
is the one that occurs in Gaussian conditioning:

* `inv_fromBlocks_symm` — the block inverse in `⁻¹` form, from `IsUnit` hypotheses only
  (proved by verifying a right inverse block by block, so no `Invertible` plumbing).
* `quadForm_fromBlocks_schur` — **the Schur decomposition of a quadratic form**,

  `(x, y)ᵀ M⁻¹ (x, y) = yᵀ S⁻¹ y + (x - Q S⁻¹ y)ᵀ T⁻¹ (x - Q S⁻¹ y)`,

  for `M = [[P, Q], [Qᵀ, S]]` and `T = P - Q S⁻¹ Qᵀ`. This is the identity that splits a
  joint Mahalanobis distance into a marginal part and a conditional part, and hence the
  algebraic content of Gaussian (and Student-`t`) conditioning.

Both are general-purpose Mathlib material.
-/

noncomputable section

open Matrix

namespace Poma

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Block inverse of a symmetric block matrix, in `⁻¹` form.**

`[[P, Q], [Qᵀ, S]]⁻¹` in terms of `S⁻¹` and the inverse of the Schur complement
`T = P - Q S⁻¹ Qᵀ`. Proved by exhibiting a right inverse, so only `IsUnit` of the two
determinants is needed — no `Invertible` instances. -/
theorem inv_fromBlocks_symm (P : Matrix m m ℝ) (Q : Matrix m n ℝ) (S : Matrix n n ℝ)
    (hS : IsUnit S.det) (hT : IsUnit (P - Q * S⁻¹ * Qᵀ).det) :
    (Matrix.fromBlocks P Q Qᵀ S)⁻¹ =
      Matrix.fromBlocks ((P - Q * S⁻¹ * Qᵀ)⁻¹)
        (-((P - Q * S⁻¹ * Qᵀ)⁻¹ * Q * S⁻¹))
        (-(S⁻¹ * Qᵀ * (P - Q * S⁻¹ * Qᵀ)⁻¹))
        (S⁻¹ + S⁻¹ * Qᵀ * (P - Q * S⁻¹ * Qᵀ)⁻¹ * Q * S⁻¹) := by
  set T : Matrix m m ℝ := P - Q * S⁻¹ * Qᵀ with hTdef
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  -- Block `(1,1)`: `P T⁻¹ - Q S⁻¹ Qᵀ T⁻¹ = T T⁻¹ = 1`.
  have h11 : P * T⁻¹ + Q * -(S⁻¹ * Qᵀ * T⁻¹) = 1 := by
    have e : P * T⁻¹ + Q * -(S⁻¹ * Qᵀ * T⁻¹) = T * T⁻¹ := by
      rw [hTdef]
      simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rw [e, hTT]
  -- Block `(1,2)`: `-(T T⁻¹) Q S⁻¹ + Q S⁻¹ = 0`.
  have h12 : P * -(T⁻¹ * Q * S⁻¹) + Q * (S⁻¹ + S⁻¹ * Qᵀ * T⁻¹ * Q * S⁻¹) = 0 := by
    have e : P * -(T⁻¹ * Q * S⁻¹) + Q * (S⁻¹ + S⁻¹ * Qᵀ * T⁻¹ * Q * S⁻¹)
        = -(T * T⁻¹ * (Q * S⁻¹)) + Q * S⁻¹ := by
      rw [hTdef]
      simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
        Matrix.mul_assoc]
      abel
    rw [e, hTT, Matrix.one_mul, neg_add_cancel]
  -- Block `(2,1)`: `Qᵀ T⁻¹ - (S S⁻¹) Qᵀ T⁻¹ = 0`.
  have h21 : Qᵀ * T⁻¹ + S * -(S⁻¹ * Qᵀ * T⁻¹) = 0 := by
    have e : Qᵀ * T⁻¹ + S * -(S⁻¹ * Qᵀ * T⁻¹) = Qᵀ * T⁻¹ - S * S⁻¹ * (Qᵀ * T⁻¹) := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rw [e, hSS, Matrix.one_mul, sub_self]
  -- Block `(2,2)`: `-Qᵀ T⁻¹ Q S⁻¹ + S S⁻¹ + Qᵀ T⁻¹ Q S⁻¹ = 1`.
  have h22 : Qᵀ * -(T⁻¹ * Q * S⁻¹) + S * (S⁻¹ + S⁻¹ * Qᵀ * T⁻¹ * Q * S⁻¹) = 1 := by
    have e : Qᵀ * -(T⁻¹ * Q * S⁻¹) + S * (S⁻¹ + S⁻¹ * Qᵀ * T⁻¹ * Q * S⁻¹)
        = S * S⁻¹ + (-(Qᵀ * (T⁻¹ * (Q * S⁻¹)))
            + S * S⁻¹ * (Qᵀ * (T⁻¹ * (Q * S⁻¹)))) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [e, hSS, Matrix.one_mul, neg_add_cancel, add_zero]
  rw [h11, h12, h21, h22]

/-- Moving a transpose across a dot product through a symmetric matrix. -/
private theorem dot_symm_transpose (Si : Matrix n n ℝ) (hSi : Si.IsSymm)
    (Q : Matrix m n ℝ) (y : n → ℝ) (v : m → ℝ) :
    y ⬝ᵥ (Si *ᵥ (Qᵀ *ᵥ v)) = (Q *ᵥ (Si *ᵥ y)) ⬝ᵥ v := by
  rw [hSi.dotProduct_mulVec_comm, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **Schur decomposition of a quadratic form.**

For a symmetric block matrix `M = [[P, Q], [Qᵀ, S]]` with `S` and the Schur complement
`T = P - Q S⁻¹ Qᵀ` nonsingular, and with `S` and `T` symmetric,

`(x, y)ᵀ M⁻¹ (x, y) = yᵀ S⁻¹ y + (x - Q S⁻¹ y)ᵀ T⁻¹ (x - Q S⁻¹ y)`.

In Gaussian terms: the joint Mahalanobis distance is the marginal distance of the
conditioning block plus the conditional distance of the remaining block about its
conditional mean `Q S⁻¹ y`. -/
theorem quadForm_fromBlocks_schur (P : Matrix m m ℝ) (Q : Matrix m n ℝ) (S : Matrix n n ℝ)
    (hS : IsUnit S.det) (hSsymm : S.IsSymm)
    (hT : IsUnit (P - Q * S⁻¹ * Qᵀ).det) (hTsymm : (P - Q * S⁻¹ * Qᵀ).IsSymm)
    (x : m → ℝ) (y : n → ℝ) :
    Sum.elim x y ⬝ᵥ ((Matrix.fromBlocks P Q Qᵀ S)⁻¹ *ᵥ Sum.elim x y)
      = y ⬝ᵥ (S⁻¹ *ᵥ y)
        + (x - Q *ᵥ (S⁻¹ *ᵥ y)) ⬝ᵥ
            ((P - Q * S⁻¹ * Qᵀ)⁻¹ *ᵥ (x - Q *ᵥ (S⁻¹ *ᵥ y))) := by
  have hSisymm : (S⁻¹).IsSymm := hSsymm.inv
  rw [inv_fromBlocks_symm P Q S hS hT, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
    Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add, Matrix.neg_mulVec,
    dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, dotProduct_sub,
    sub_dotProduct]
  -- The two cross terms move across the transpose using symmetry of `S⁻¹`.
  rw [dot_symm_transpose S⁻¹ hSisymm Q y ((P - Q * S⁻¹ * Qᵀ)⁻¹ *ᵥ x),
    dot_symm_transpose S⁻¹ hSisymm Q y
      ((P - Q * S⁻¹ * Qᵀ)⁻¹ *ᵥ (Q *ᵥ (S⁻¹ *ᵥ y)))]
  ring

end Poma
