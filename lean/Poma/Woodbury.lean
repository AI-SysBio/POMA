import Poma.Basic
import Poma.Mathlib.BlockQuadForm

/-!
# Structured measurement distributions: Woodbury marginalization and Schur conditioning

Formalizes:

* `Proposition prop:app-woodbury-schur` — exact sparse marginalization (determinant and
  quadratic form via the `r × r` capacitance matrix) and Schur conditioning.
* `Proposition prop:app-mvt-schur` — multivariate Student-`t` marginalization and the
  *surprise-adaptive* conditional scale factor `(ν + δ_B²)/(ν + |B|)`.

## Scope

Mathlib has no multivariate Gaussian *conditioning* theory and no multivariate
Student-`t`. We therefore split each proposition into
(a) the **matrix algebra**, which is the computational content and is stated exactly, and
(b) the **distributional step**, stated separately so that the modelling assumption is
visible rather than hidden.

For (b) the manuscript's conditional mean/covariance are exactly the Schur complement
of the factor covariance; `schurComplement_factorCov` and `schur_mean_factorCov` below
state that agreement, which is the checkable mathematical claim.
-/

noncomputable section

open Matrix

namespace Poma

variable {K r : Type*} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r]

/-! ## Determinant: the Weinstein–Aronszajn / Sylvester route -/

/-- **`prop:app-woodbury-schur` (1), determinant part.**
`det (D + U Uᵀ) = det D · det C` with `C = I_r + Uᵀ D⁻¹ U`, reducing an `|S| × |S|`
determinant to an `r × r` one. -/
theorem det_factorCov (D : Matrix K K ℝ) (U : Matrix K r ℝ) (hD : IsUnit D.det) :
    (factorCov D U).det = D.det * (capacitance D U).det := by
  have key : D * (D⁻¹ * U * Uᵀ) = U * Uᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, Matrix.one_mul]
  have hfac : factorCov D U = D * (1 + D⁻¹ * U * Uᵀ) := by
    rw [Matrix.mul_add, Matrix.mul_one, key, factorCov]
  rw [hfac, Matrix.det_mul]
  congr 1
  rw [capacitance, Matrix.mul_assoc Uᵀ D⁻¹ U]
  exact Matrix.det_one_add_mul_comm (D⁻¹ * U) Uᵀ

/-! ## Inverse: the Woodbury identity -/

/-- **`prop:app-woodbury-schur` (1), inverse part.**
`(D + U Uᵀ)⁻¹ = D⁻¹ - D⁻¹ U C⁻¹ Uᵀ D⁻¹`. The quadratic form
`‖d_S‖² - w_Sᵀ C_S⁻¹ w_S` of the manuscript is the immediate consequence recorded in
`quadForm_factorCov`. -/
theorem inv_factorCov (D : Matrix K K ℝ) (U : Matrix K r ℝ)
    (hD : IsUnit D) (hC : IsUnit (capacitance D U)) :
    (factorCov D U)⁻¹
      = D⁻¹ - D⁻¹ * U * (capacitance D U)⁻¹ * Uᵀ * D⁻¹ := by
  have hcap : (1 : Matrix r r ℝ)⁻¹ + Uᵀ * D⁻¹ * U = capacitance D U := by
    rw [inv_one, capacitance]
  have hAC : IsUnit ((1 : Matrix r r ℝ)⁻¹ + Uᵀ * D⁻¹ * U) := by rw [hcap]; exact hC
  have key := Matrix.add_mul_mul_inv_eq_sub D U 1 Uᵀ hD isUnit_one hAC
  rw [Matrix.mul_one] at key
  rw [factorCov, key, hcap]

/-- **`prop:app-woodbury-schur` (1), quadratic-form part**, in the manuscript's notation:
with `d = D⁻¹ (z - μ)` and `w = Uᵀ D⁻¹ (z - μ)`,
`(z-μ)ᵀ Σ⁻¹ (z-μ) = (z-μ) ⬝ d - w ⬝ (C⁻¹ w)`.

NOTE: this part — unlike the determinant and inverse parts — genuinely requires `D` to be
**symmetric**, since the two `D⁻¹` factors must be transposed into each other. The
manuscript's `D = diag(σ₁²,…,σ_K²)` satisfies this; the hypothesis is stated explicitly
rather than left implicit. -/
theorem quadForm_factorCov (D : Matrix K K ℝ) (U : Matrix K r ℝ)
    (hD : IsUnit D) (hC : IsUnit (capacitance D U)) (hsymm : D.IsSymm) (x : K → ℝ) :
    x ⬝ᵥ ((factorCov D U)⁻¹ *ᵥ x)
      = x ⬝ᵥ (D⁻¹ *ᵥ x)
        - (Uᵀ *ᵥ (D⁻¹ *ᵥ x)) ⬝ᵥ ((capacitance D U)⁻¹ *ᵥ (Uᵀ *ᵥ (D⁻¹ *ᵥ x))) := by
  have hDinv : (D⁻¹)ᵀ = D⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm.eq]
  have keyD : ∀ y : K → ℝ, x ⬝ᵥ (D⁻¹ *ᵥ y) = (D⁻¹ *ᵥ x) ⬝ᵥ y := fun y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDinv]
  have keyU : ∀ (y : K → ℝ) (w : r → ℝ), y ⬝ᵥ (U *ᵥ w) = (Uᵀ *ᵥ y) ⬝ᵥ w := fun y w => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hds : ∀ a b : K → ℝ, x ⬝ᵥ (a - b) = x ⬝ᵥ a - x ⬝ᵥ b := fun a b => by simp
  rw [inv_factorCov D U hD hC, Matrix.sub_mulVec, hds]
  congr 1
  have hsplit : (D⁻¹ * U * (capacitance D U)⁻¹ * Uᵀ * D⁻¹) *ᵥ x
      = D⁻¹ *ᵥ (U *ᵥ ((capacitance D U)⁻¹ *ᵥ (Uᵀ *ᵥ (D⁻¹ *ᵥ x)))) := by
    simp [← Matrix.mulVec_mulVec]
  rw [hsplit, keyD, keyU]

/-- The algebraic heart of Schur conditioning under the factor model:
with `C = I + M` invertible, `I - M + M C⁻¹ M = C⁻¹`.

Proof: from `C C⁻¹ = I` and `C⁻¹ C = I` one gets `M C⁻¹ = I - C⁻¹` and `C⁻¹ M = I - C⁻¹`;
substituting the first then the second collapses the expression. -/
theorem capacitance_inv_identity (M : Matrix r r ℝ)
    (hU : IsUnit (1 + M : Matrix r r ℝ)) :
    1 - M + M * (1 + M)⁻¹ * M = (1 + M)⁻¹ := by
  have hd : IsUnit ((1 + M : Matrix r r ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  have e2 : (1 + M : Matrix r r ℝ)⁻¹ + M * (1 + M)⁻¹ = 1 := by
    have h := Matrix.mul_nonsing_inv (1 + M : Matrix r r ℝ) hd
    rw [Matrix.add_mul, Matrix.one_mul] at h
    exact h
  have e1 : (1 + M : Matrix r r ℝ)⁻¹ + (1 + M)⁻¹ * M = 1 := by
    have h := Matrix.nonsing_inv_mul (1 + M : Matrix r r ℝ) hd
    rw [Matrix.mul_add, Matrix.mul_one] at h
    exact h
  have e3 : M * (1 + M : Matrix r r ℝ)⁻¹ = 1 - (1 + M)⁻¹ := by
    rw [eq_sub_iff_add_eq, add_comm]; exact e2
  have e4 : (1 + M : Matrix r r ℝ)⁻¹ * M = 1 - (1 + M)⁻¹ := by
    rw [eq_sub_iff_add_eq, add_comm]; exact e1
  calc (1 : Matrix r r ℝ) - M + M * (1 + M)⁻¹ * M
      = 1 - M + (M * (1 + M)⁻¹) * M := by rw [Matrix.mul_assoc]
    _ = 1 - M + (1 - (1 + M)⁻¹) * M := by rw [e3]
    _ = 1 - M + (M - (1 + M)⁻¹ * M) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = 1 - M + (M - (1 - (1 + M)⁻¹)) := by rw [e4]
    _ = (1 + M)⁻¹ := by abel

/-- `I - M C⁻¹ = C⁻¹` for `C = I + M`, the companion of `capacitance_inv_identity`
used for the conditional *mean*. -/
theorem one_add_inv_sub_mul (M : Matrix r r ℝ)
    (hU : IsUnit (1 + M : Matrix r r ℝ)) :
    (1 : Matrix r r ℝ) - M * (1 + M)⁻¹ = (1 + M)⁻¹ := by
  have hd : IsUnit ((1 + M : Matrix r r ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hU
  have e2 : (1 + M : Matrix r r ℝ)⁻¹ + M * (1 + M)⁻¹ = 1 := by
    have h := Matrix.mul_nonsing_inv (1 + M : Matrix r r ℝ) hd
    rw [Matrix.add_mul, Matrix.one_mul] at h
    exact h
  rw [sub_eq_iff_eq_add]; exact e2.symm

/-! ## Schur conditioning under the factor model

Under `z = μ + U η + ε` with `ε` independent across coordinates, the cross-block
covariance is `Σ_AB = U_A U_Bᵀ`. The manuscript's conditional covariance
`D_A + U_A C_B⁻¹ U_Aᵀ` is then *exactly* the Schur complement, and its conditional mean
`μ_A + U_A m_B` is exactly `μ_A + Σ_AB Σ_BB⁻¹ (z_B - μ_B)`. These two identities are the
checkable content of `prop:app-woodbury-schur` (2). -/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Conditional covariance = Schur complement** (`eq:app-schur-posterior`, covariance).

`MEDIUM`: expand `(D_B + U_B U_Bᵀ)⁻¹` by `inv_factorCov` and simplify; the capacitance
appears from `I_r - U_Bᵀ D_B⁻¹ U_B C_B⁻¹ = C_B⁻¹`. -/
theorem schurComplement_factorCov
    (DA : Matrix A A ℝ) (DB : Matrix B B ℝ)
    (UA : Matrix A r ℝ) (UB : Matrix B r ℝ)
    (hDB : IsUnit DB) (hCB : IsUnit (capacitance DB UB)) :
    factorCov DA UA - (UA * UBᵀ) * (factorCov DB UB)⁻¹ * (UB * UAᵀ)
      = DA + UA * (capacitance DB UB)⁻¹ * UAᵀ := by
  have key := capacitance_inv_identity (UBᵀ * DB⁻¹ * UB) hCB
  rw [inv_factorCov DB UB hDB hCB, factorCov]
  have expand : DA + UA * UAᵀ
      - (UA * UBᵀ)
          * (DB⁻¹ - DB⁻¹ * UB * (capacitance DB UB)⁻¹ * UBᵀ * DB⁻¹) * (UB * UAᵀ)
      = DA + UA * (1 - UBᵀ * DB⁻¹ * UB
          + UBᵀ * DB⁻¹ * UB * (capacitance DB UB)⁻¹ * (UBᵀ * DB⁻¹ * UB)) * UAᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [expand]
  simp only [capacitance]
  rw [key]

/-- **Conditional mean = Schur mean** (`eq:app-schur-posterior`, mean).

The latent-factor posterior mean `m_B = C_B⁻¹ U_Bᵀ D_B⁻¹ (z_B - μ_B)` reproduces the
Gaussian conditional mean shift, i.e. `U_A m_B = Σ_AB Σ_BB⁻¹ (z_B - μ_B)`. -/
theorem schur_mean_factorCov
    (DB : Matrix B B ℝ) (UA : Matrix A r ℝ) (UB : Matrix B r ℝ)
    (hDB : IsUnit DB) (hCB : IsUnit (capacitance DB UB)) (d : B → ℝ) :
    UA *ᵥ ((capacitance DB UB)⁻¹ *ᵥ (UBᵀ *ᵥ (DB⁻¹ *ᵥ d)))
      = (UA * UBᵀ) *ᵥ ((factorCov DB UB)⁻¹ *ᵥ d) := by
  rw [inv_factorCov DB UB hDB hCB]
  simp only [capacitance] at hCB ⊢
  have hX := one_add_inv_sub_mul (UBᵀ * DB⁻¹ * UB) hCB
  have step : (UA * UBᵀ)
        * (DB⁻¹ - DB⁻¹ * UB * (1 + UBᵀ * DB⁻¹ * UB)⁻¹ * UBᵀ * DB⁻¹)
      = UA * (1 - UBᵀ * DB⁻¹ * UB * (1 + UBᵀ * DB⁻¹ * UB)⁻¹) * (UBᵀ * DB⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
  calc UA *ᵥ ((1 + UBᵀ * DB⁻¹ * UB)⁻¹ *ᵥ (UBᵀ *ᵥ (DB⁻¹ *ᵥ d)))
      = (UA * (1 + UBᵀ * DB⁻¹ * UB)⁻¹ * (UBᵀ * DB⁻¹)) *ᵥ d := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ((UA * UBᵀ)
          * (DB⁻¹ - DB⁻¹ * UB * (1 + UBᵀ * DB⁻¹ * UB)⁻¹ * UBᵀ * DB⁻¹)) *ᵥ d := by
        rw [step, hX]
    _ = (UA * UBᵀ)
          *ᵥ ((DB⁻¹ - DB⁻¹ * UB * (1 + UBᵀ * DB⁻¹ * UB)⁻¹ * UBᵀ * DB⁻¹) *ᵥ d) := by
        rw [Matrix.mulVec_mulVec]

/- The remaining step of `prop:app-woodbury-schur` (2) — that a Gaussian vector with
covariance `factorCov` *has* the conditional law whose mean and covariance the two
lemmas above identify — is the standard Gaussian conditioning theorem. Mathlib has no
multivariate Gaussian conditional-distribution API (`condDistrib` plus a Gaussian
disintegration would be needed), so it is not stated here rather than being stated
vacuously. The two lemmas above are the full content specific to the factor model. -/

/-! ## Multivariate Student-`t`: the surprise-adaptive scale

The Student-`t` head is the Gamma scale mixture
`z = μ + τ^(-1/2) (U η + ε)`, `τ ~ Gamma(ν/2, ν/2)`.
Marginalization reuses the Gaussian determinant and quadratic-form lemmas above applied
to the *scale* matrix. The genuinely new content is the conditional scale inflation
`(ν + δ_B²)/(ν + |B|)`, which comes from Gamma–Gamma conjugacy. -/

/-- **Gamma scale conjugacy**, the algebraic core of `prop:app-mvt-schur` (2).

Multiplying a `Gamma(ν/2, ν/2)` density by the `τ`-dependent part of a `|B|`-dimensional
Gaussian likelihood with Mahalanobis surprise `δ²` yields an unnormalized
`Gamma((ν + |B|)/2, (ν + δ²)/2)` density. The shape gains `|B|/2` and the rate gains
`δ²/2`; the posterior scale factor `(ν + δ²)/(ν + |B|)` is the ratio of rate to shape. -/
theorem gamma_scale_conjugacy (ν δsq nB : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (τ ^ (ν / 2 - 1) * Real.exp (-(ν / 2) * τ))
        * (τ ^ (nB / 2) * Real.exp (-(δsq / 2) * τ))
      = τ ^ ((ν + nB) / 2 - 1) * Real.exp (-((ν + δsq) / 2) * τ) := by
  have h1 : τ ^ (ν / 2 - 1) * τ ^ (nB / 2) = τ ^ ((ν + nB) / 2 - 1) := by
    rw [← Real.rpow_add hτ]
    congr 1
    ring
  have h2 : Real.exp (-(ν / 2) * τ) * Real.exp (-(δsq / 2) * τ)
      = Real.exp (-((ν + δsq) / 2) * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (τ ^ (ν / 2 - 1) * Real.exp (-(ν / 2) * τ))
          * (τ ^ (nB / 2) * Real.exp (-(δsq / 2) * τ))
      = (τ ^ (ν / 2 - 1) * τ ^ (nB / 2))
          * (Real.exp (-(ν / 2) * τ) * Real.exp (-(δsq / 2) * τ)) := by ring
    _ = τ ^ ((ν + nB) / 2 - 1) * Real.exp (-((ν + δsq) / 2) * τ) := by rw [h1, h2]

/-- **The Mahalanobis factorization that produces the surprise-adaptive scale**
(`prop:app-mvt-schur` (2), algebraic core).

Writing `δ_{A∪B}² = δ_B² + δ_{A|B}²` for the Gaussian Schur decomposition of the
quadratic form (`mahalanobis_schur_additive` below), the Student-`t` kernel factors as
`(1 + δ_{A∪B}²/ν) = (1 + δ_B²/ν) · (1 + δ_{A|B}²/(ν + δ_B²))`.

Dividing the joint density by the `B`-marginal therefore leaves a Student-`t` kernel in
which the conditional Mahalanobis form is divided by `ν + δ_B²` instead of `ν`. Combined
with the degrees of freedom rising to `ν + |B|`, this is exactly the scale factor
`(ν + δ_B²)/(ν + |B|)` of `eq:app-mvt-schur`: unlike the Gaussian case, the conditional
scale depends on the *realized* screening residual, not only on which assays were
measured. -/
theorem mvt_mahalanobis_factorization (ν δB2 δAgB2 : ℝ) (hν : 0 < ν) (hδ : 0 ≤ δB2) :
    1 + (δB2 + δAgB2) / ν = (1 + δB2 / ν) * (1 + δAgB2 / (ν + δB2)) := by
  have hν' : ν ≠ 0 := ne_of_gt hν
  have hsum : ν + δB2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Gaussian Schur decomposition of the Mahalanobis form,
`δ_{A∪B}² = δ_B² + δ_{A|B}²`, which `mvt_mahalanobis_factorization` consumes.

Proved from `Poma.quadForm_fromBlocks_schur` (the general symmetric block-quadratic-form
decomposition built in `Poma/Mathlib/BlockQuadForm.lean`) combined with
`schurComplement_factorCov`, which identifies the abstract Schur complement
`Σ_AA - Σ_AB Σ_BB⁻¹ Σ_BA` with the factor-model form `D_A + U_A C_B⁻¹ U_Aᵀ`.

The symmetry hypotheses on `D_A` and `D_B` are genuine requirements of the identity (they
hold in the manuscript, where both are diagonal); the nonsingularity of `Σ_BB` and of the
Schur complement replaces the earlier blanket assumption that the joint determinant is
nonzero, which it implies. -/
theorem mahalanobis_schur_additive
    (DA : Matrix A A ℝ) (DB : Matrix B B ℝ) (UA : Matrix A r ℝ) (UB : Matrix B r ℝ)
    (hDB : IsUnit DB) (hCB : IsUnit (capacitance DB UB))
    (hDAsymm : DA.IsSymm) (hDBsymm : DB.IsSymm)
    (hSB : IsUnit (factorCov DB UB).det)
    (hschur : IsUnit (DA + UA * (capacitance DB UB)⁻¹ * UAᵀ).det)
    (zA : A → ℝ) (zB : B → ℝ) :
    Sum.elim zA zB ⬝ᵥ
        ((Matrix.fromBlocks (factorCov DA UA) (UA * UBᵀ) ((UA * UBᵀ)ᵀ)
            (factorCov DB UB))⁻¹ *ᵥ Sum.elim zA zB)
      = zB ⬝ᵥ ((factorCov DB UB)⁻¹ *ᵥ zB)
        + (zA - (UA * UBᵀ) *ᵥ ((factorCov DB UB)⁻¹ *ᵥ zB)) ⬝ᵥ
            ((DA + UA * (capacitance DB UB)⁻¹ * UAᵀ)⁻¹ *ᵥ
              (zA - (UA * UBᵀ) *ᵥ ((factorCov DB UB)⁻¹ *ᵥ zB))) := by
  -- The abstract Schur complement is the factor-model one.
  have hschurEq :
      factorCov DA UA - (UA * UBᵀ) * (factorCov DB UB)⁻¹ * ((UA * UBᵀ)ᵀ)
        = DA + UA * (capacitance DB UB)⁻¹ * UAᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact schurComplement_factorCov DA DB UA UB hDB hCB
  have hSsymm : (factorCov DB UB).IsSymm := by
    show (factorCov DB UB)ᵀ = factorCov DB UB
    rw [factorCov, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hDBsymm.eq]
  have hCsymm : (capacitance DB UB).IsSymm := by
    show (capacitance DB UB)ᵀ = capacitance DB UB
    rw [capacitance, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hDBsymm.inv.eq,
      ← Matrix.mul_assoc]
  have hTsymm : (DA + UA * (capacitance DB UB)⁻¹ * UAᵀ).IsSymm := by
    show (DA + UA * (capacitance DB UB)⁻¹ * UAᵀ)ᵀ
      = DA + UA * (capacitance DB UB)⁻¹ * UAᵀ
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCsymm.inv.eq, hDAsymm.eq, ← Matrix.mul_assoc]
  have h := quadForm_fromBlocks_schur (factorCov DA UA) (UA * UBᵀ) (factorCov DB UB)
    hSB hSsymm (by rw [hschurEq]; exact hschur) (by rw [hschurEq]; exact hTsymm) zA zB
  rw [hschurEq] at h
  exact h

end Poma
