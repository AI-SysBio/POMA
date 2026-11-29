# Lean 4 / Mathlib formalization of the POMA theorems

Formalization of every formal statement in `manuscript/main.tex`
(*Probabilistic Output-Space Alignment for Biological Foundation Models*):
**6 theorems and 12 propositions**, decomposed into 89 Lean theorems, together with 41
supporting theorems that fill gaps in Mathlib.

```
lake exe cache get   # if needed
lake build
```

Builds clean on Lean `v4.37.0-rc1` + Mathlib (master).

**All 130 theorems are proved. There are no `sorry`s**, no `axiom`s, no `native_decide`,
and no `True`-valued or `x = x` placeholders. `AxiomCheck.lean` re-verifies this:

```
lake env lean AxiomCheck.lean
```

Every statement depends only on `propext`, `Classical.choice` and `Quot.sound` — Lean's
three standard axioms — and in particular **not** on `sorryAx`.

Two theorems carry a hypothesis that Plackett's identity would not require; this is
stated explicitly in their docstrings and in [Scope of the two bivariate
statements](#scope-of-the-two-bivariate-statements) below, rather than hidden.

| File | Contents | Thms |
|---|---|---|
| `Poma/Basic.lean` | `covMatrix`, `factorCov`, `capacitance`, `gaussianKL`, `W1cdf`, `tv` | 4 |
| `Poma/Jacobian.lean` | `prop:poma-alpha-pmi`, `prop:poma-likelihood-ratio`, `prop:app-poma-reference-local-cancellation` | 9 |
| `Poma/Woodbury.lean` | `prop:app-woodbury-schur`, `prop:app-mvt-schur` | 10 |
| `Poma/BayesClosure.lean` | `thm:joint-candidate-assay-closure`, `thm:mutation-and-info-gain`, `prop:app-adaptive-mixed-tv` | 13 |
| `Poma/Decision.lean` | `thm:correlation-acquisition`, `thm:v1-decision-voi`, `thm:finite-sample-regret`, `prop:app-v47-decision-local` | 27 |
| `Poma/Sampling.lean` | `thm:mh-joint-invariance`, `prop:app-v6-adaptive-fallback` | 10 |
| `Poma/Certificates.lean` | `prop:app-v43-landmark-epistasis`, `prop:poma-score-cert`, `thm:poma-postselect-cert`, `prop:poma-adaptive-tilt` | 16 |

## Machinery built because Mathlib lacks it

General-purpose results, kept in `Poma/Mathlib/` so each can serve several manuscript
theorems (and be upstreamed).

| File | Contents | Thms |
|---|---|---|
| `Poma/Mathlib/Pinsker.lean` | the sharp scalar bound `3(t-1)² ≤ (t log t - t + 1)(2t+4)` behind **Pinsker's inequality**, by elementary calculus, plus Cauchy–Schwarz `(∫fg)² ≤ (∫f²)(∫g²)` | 8 |
| `Poma/Mathlib/ProductTV.lean` | `lintegral_pi_prod`, `pi_withDensity`, the **affinity form of total variation** `1 - ‖μ-ν‖_TV = ∫ min(1, dμ/dν) dν`, and `tv_pi_le` | 5 |
| `Poma/Mathlib/PsdTrace.lean` | PSD trace inequalities: `trace_mul_nonneg` (self-duality of the PSD cone), `log_det_le_trace_sub`, `trace_mul_le_of_quadForm_le`, `quadForm_inv_le`, `quadForm_transpose_mul_le` | 13 |
| `Poma/Mathlib/GaussianTail.lean` | half-line moments of the standard normal, `∫φ = 1`, affine substitution on a half-line, and `∫_{y≥a} 𝒩(c,s²) = Φ((c-a)/s)` | 9 |
| `Poma/Mathlib/BlockQuadForm.lean` | block inverse in `⁻¹` form from `IsUnit` hypotheses only, and the **Schur decomposition of a quadratic form** | 3 |
| `Poma/Mathlib/Hoeffding.lean` | **two-sided Hoeffding inequality for the empirical mean** of i.i.d. `[a,b]`-valued variables, on `Measure.pi` | 1 |
| `Poma/Mathlib/MatrixAux.lean` | collapse of the trace term of a marginal-matched Gaussian KL | 2 |

The three that cost the most, and what they replace:

* **Pinsker's inequality.** Mathlib has `klFun`, its convexity and the KL data-processing
  inequality, but not Pinsker. The missing ingredient is the scalar bound above; its proof
  is elementary calculus (`F' = 4G` where `G t = (t+1) log t - 2(t-1)`, and `G' = log t +
  1/t - 1 ≥ 0` from `Real.log_le_sub_one_of_pos` at `1/t`), after which Cauchy–Schwarz
  against the reference density gives `∫|q-p| ≤ √(2 KL)`.
* **Total variation of product measures.** `tv_pi_le` gets
  `‖⊗ⁿμ - ⊗ⁿν‖_TV ≤ 1 - (1 - ‖μ-ν‖_TV)ⁿ` with **no coupling construction**: the affinity
  is supermultiplicative because `∏ᵢ min(1,rᵢ) ≤ min(1, ∏ᵢ rᵢ)` pointwise, and the density
  of an i.i.d. product is the product of the densities. Subadditivity of total variation
  would only give the weaker `n‖μ-ν‖_TV`.
* **Von Neumann's trace inequality** is *not* formalized; `trace_mul_le_of_quadForm_le`
  (`tr(AM) ≤ c · tr M` for PSD `M` when `A`'s quadratic form is dominated by `c‖·‖²`)
  stands in for it. It is weaker in general but exact for the two bounds the
  log-determinant estimate needs, and it avoids singular values entirely.

## Encoding rules

1. **No tautologies.** Hypotheses never contain the conclusion. Where the manuscript's
   claim is definitional, it is *not* stated as a theorem (see the audit below).
2. **Explicit modelling choices.** Objects Mathlib lacks (Gaussian KL, 1-D `W₁`,
   multivariate Student-`t`) are *defined* by their standard closed form and labelled as
   definitions, so no identity is assumed that should be proved.
3. **Faithful scope.** Model-relative claims stay model-relative. `ε_model` in
   `thm:finite-sample-regret` is a hypothesis, never bounded by the fitted posterior,
   exactly as the manuscript insists.
4. **Weakest sufficient hypotheses.** e.g. `crossCandidate_covMatrix` assumes only
   *uncorrelatedness*, not the manuscript's "independent residuals".

## Tautology audit

Five of the manuscript's claims have no mathematical content beyond unfolding a
definition. They are handled explicitly rather than dressed up as theorems.

| Claim | Finding |
|---|---|
| `prop:poma-likelihood-ratio`: `Pr(uᴬ≻uᴮ) = σ(Δs/τ)` | **Definitional** — this *defines* the modelled preference. **Omitted**; only the density-ratio cancellation (`likelihood_ratio_reference_cancel`) is stated. |
| `prop:app-poma-reference-local-cancellation` | **Trivial** — a one-line `ring` after `Real.log_div`. Encoded and flagged. |
| `thm:mh-joint-invariance` (iv) push-forward invariance | **Definitional** — it is `Measure.map_apply` plus `T⁻¹(T R) = R`. Encoded and flagged; the substantive unit-invariance result is `log_pushDensity_sub` (densities, where the Jacobian must actually cancel). |
| `thm:v1-decision-voi` (i) replica identity | **Definitional relative to the replica construction** (tower property). **Omitted** with a note; the load-bearing content is `brier_reduction_eq_variance`. |
| `prop:app-v43-landmark-epistasis` (ii) remainder | The quadratic model is exact on singles/doubles **by construction** (`quadratic_exact_on_double`, proved by `ring`). The triviality *is* the content: it is why `H⁽³⁺⁾` is unidentified from doubles. |

Two further reductions: the Student-`t` *marginal* (`prop:app-mvt-schur` (1)) reduces
entirely to the Gaussian `det_factorCov` / `quadForm_factorCov` and is not independent
content; and `mvt_conditional_scale_inflation` as written was unprovable-as-stated without
a Student-`t` definition, so it is replaced by `mvt_mahalanobis_factorization`, the exact
identity `1 + (δ_B² + δ_{A|B}²)/ν = (1 + δ_B²/ν)(1 + δ_{A|B}²/(ν + δ_B²))` that *produces*
the `(ν + δ_B²)/(ν + |B|)` scale factor. It is proved.

## Fidelity corrections found while proving

Proving the statements, rather than merely stating them, exposed seven places where the
first encoding was wrong, weaker than the truth, or mis-classified:

1. **`quadForm_factorCov` needs `D.IsSymm`.** The paper's `D = diag(σ²)` satisfies it; the
   first encoding omitted the hypothesis.
2. **`landmark_interaction` needs `J.IsSymm`.** The manuscript *does* say "symmetric
   nonsingular `J`"; the encoding had dropped it.
3. **`sequential_update_shift` needs `Σ_W.IsSymm`.** Without it the two expressions differ
   by `φᵀ(Σ_W - Σ_Wᵀ)Φ_Sᵀw`. It was also mis-classified as needing Gaussian conditioning;
   it is pure transpose algebra.
4. **`truncation_kl_bound` needs `D_S` symmetric and `Σ_{W,r'} ⪰ 0`.** Without the latter
   `Σ₀` need not be positive definite and the KL divergence is undefined.
5. **`adaptive_tilt_mixing` needs `C ≥ 0`** (automatic: `C` bounds `∫ Rᵞ`); without it the
   `rpow` in the hypothesis has a negative base. It too was mis-classified: the statement
   is pure real analysis, the MCMC coupling inequality being the hypothesis shape.
6. **`capped_coupling_tv` needs `P_C ≪ P`** (automatic: the capped law is `P` restricted
   and renormalized).
7. **Mathlib's `tvDist` is unnormalized** (range `[0,2]`, e.g. `tvDist δ₀ δ₁ = 2`) while
   the manuscript uses the probabilists' `[0,1]` convention. The first statements were off
   by a factor of two; everything now routes through `Poma.tv = tvDist / 2`. As a result
   `bounded_integral_diff_le_tv` is stated — and proved — a factor of two *sharper* than
   it first was.

## Scope of the two bivariate statements

`phi2_strictMonoOn_rho` and `phi2_tendsto_neg_one` are proved under `m ≤ 0`. That is the
regime `thm:correlation-acquisition` (ii) uses — the manuscript's reversal requires
`m_B < m_A < 0`, and the limit `max(0, 2Φ(m)-1)` is `0` exactly there — but it is a
restriction relative to Plackett's identity, which holds for every `m`. The reason is
structural and worth recording:

after the reduction `phi2_eq_integral`,
`Φ₂(m,m;ρ) = ∫_{x ≥ -m} φ(x) Φ((m + ρx)/√(1-ρ²)) dx`,
the `ρ`-derivative of the inner argument is `(x + ρm)/(1-ρ²)^{3/2}`. For `m ≤ 0` the
numerator satisfies `x + ρm > -m + ρm = m(ρ-1) ≥ 0` throughout the domain of integration,
so the integrand is **pointwise** strictly increasing and no differentiation under the
integral sign is needed. For `m > 0` that numerator changes sign inside the domain, and
the general case must go through `Φ₂(m,m;ρ) = 2Φ(m) - 1 + Φ₂(-m,-m;ρ)`, whose proof needs
`∫ φ(x) Φ(a+bx) dx = Φ(a/√(1+b²))` — the law of a linear combination of independent
Gaussians. That identity is not formalized here.

`phi2_eq_integral` is what made both statements accessible at all: it replaces a
two-dimensional parametric integral with a one-dimensional one, so Mathlib's ordinary
tools (strict monotonicity from a positive derivative, dominated convergence) suffice and
no bivariate normal theory is required.

## Consistency checks performed

All verified to agree with the manuscript as stated:

* `gaussianKL` with matched diagonals gives `-½ log det R` (`gaussianKL_matched_diagonal`),
  so Pinsker yields exactly the manuscript's `√(-¼ log det R)` (`feasibility_diff_le`).
* `thm:v1-decision-voi` (ii): `E[(X-g)₊] = ½(E|X-g| - g) ≤ ½(√(g²+s²) - g)` for mean-zero
  `X` with `E[X²] = s²` — the stated bound is correct.
* `prop:app-v43-landmark-epistasis` (iii): at the stated radius
  `h_n = √(log(4/α)/(2n))` Hoeffding's exponent is exactly `-log(4/α)`, so the two-sided
  bound is `α/2`, leaving precisely the factor of two the manuscript spends on the union
  bound over `W` and `W²`.
* `thm:poma-postselect-cert`: the Chernoff term is proved at the explicit tilt
  `t = -log 2`, giving `exp(-K p_L(1-log 2)/2) ≤ exp(-K p_L/8)`. The stated constant `1/8`
  is correct and not tight. Hoeffding's inequality would only give `exp(-K p_L²/2)`.
* `prop:poma-adaptive-tilt`: with `b ≥ (2C/ε)^{1/(γ-1)}` and `t ≥ b log(2/ε)/(1-ε/2)`,
  the tail term is `≤ ε/2` and the geometric term is `≤ ε/2`; the split is exact. The
  stated constants are consistent.
* Mathlib's `add_mul_mul_inv_eq_sub` instantiated at `C = 1` reproduces the manuscript's
  Woodbury form exactly — `inv_factorCov` confirms the encoding.

## What is deliberately not stated

The distributional half of `prop:app-woodbury-schur` (2) — that a Gaussian vector with
covariance `factorCov` *has* the conditional law whose mean and covariance
`schur_mean_factorCov` and `schurComplement_factorCov` identify — is **not stated**, rather
than stated vacuously: Mathlib has no multivariate Gaussian disintegration (`condDistrib`
plus a Gaussian conditional). Its algebraic content *is* proved, as
`mahalanobis_schur_additive`, via `quadForm_fromBlocks_schur`.

## Other reusable pieces

Beyond `Poma/Mathlib/`:

* `Poma.integral_abs_le_sqrt_integral_sq` — `E|Y| ≤ √(E[Y²])` for probability measures,
  via the pointwise AM–GM bound `|Y| ≤ (Y²+λ²)/(2λ)` at `λ = √(E[Y²])`. Avoids Mathlib's
  `eLpNorm` exponent-comparison plumbing entirely.
* `Poma.memLp_two_finset_sum` — `MemLp` is closed under finite sums (absent from Mathlib).
* `Poma.capacitance_inv_identity` — `I - M + M C⁻¹ M = C⁻¹` for `C = I + M`.
* `Poma.sup'_sub_le_sum_posPart`, `Poma.max_sup'_le_sum_posPart` — the `Finset.sup'`
  domination lemmas behind the VOI and decision-local regret bounds.
* `Poma.Phi_zero`, `Poma.Phi_le_one`, `Poma.tendsto_Phi_atBot` — the standard normal CDF
  facts, built from the reflection identity and dominated convergence.

## Recurring Lean pitfalls

Recorded because each cost real time and none is obvious from the error message:

1. **`integral_add`/`integral_sub` do not rewrite through beta-reduction.** When the
   integrand is written as an expression rather than an applied function, the pattern
   `f a + g a` fails to match and the tactic reports only "did not find occurrence". The
   fix is either to ascribe the integrability hypothesis with an explicit lambda type, or
   to go through Mathlib's variance API. The same applies after `set x := …`: use
   `simp only [hxdef]` or an explicit `show`, not `rw [hxdef]`. `set` also will not fold
   occurrences created *later* by a rewrite.
2. **`Function.swap` blocks `simp` on transposes of `Sum.elim` matrices.** Transposing a
   matrix built by `Matrix.of fun i => Sum.elim …` leaves a `Function.swap` that `simp`
   will not unfold unless `Function.swap` is passed explicitly in the simp set.
3. **`noncomm_ring` fails on rectangular matrices** — they do not form a ring. Use
   `simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
   Matrix.mul_assoc]` followed by `abel`.
4. **Dot notation on `Integrable` silently falls through to `And`.** `Integrable` unfolds
   to a conjunction, so a misspelled `h.foo` reports "the environment does not contain
   `And.foo`" rather than naming `Integrable`.
5. **`positivity` does not look at hypotheses.** A denominator positive only because of a
   hypothesis needs an explicit `div_nonneg …` term, and `field_simp` needs the
   nonvanishing fact in the *normalized* shape (`q*2 + p*4 ≠ 0`, not `2*q + 4*p ≠ 0`).
6. **`ℝ≥0` and `ℝ≥0∞` need `open scoped NNReal` / `open scoped ENNReal`.** Without them
   `ℝ≥0` parses as `ℝ ≥ 0` and the error is an unrelated "failed to synthesize `LE Type`".
7. **`linear_combination` is the right tool for "polynomial identity modulo `S² = …`".**
   Several square-root computations reduce to a polynomial identity in the square root
   treated as an opaque variable; abstracting it into a variable with a hypothesis
   `S ^ 2 = …` and finishing with `linear_combination c * h` is far more robust than
   hoping `field_simp; ring` closes the goal.
8. **`rw [← h]` rewrites both sides.** When `h : a = b` and the goal mentions `a` on both
   sides, use `conv_lhs`/`conv_rhs`, or route through an auxiliary `have`.
9. **`Measure.pi_eq` is directional.** It concludes `Measure.pi μ = μ'`; applying it with a
   spurious `.symm` sends the elaborator into a `whnf` heartbeat timeout rather than
   reporting a mismatch.

## What Mathlib supplied

The backbone that made the rest work: `Matrix.det_one_add_mul_comm` (Weinstein–Aronszajn),
`Matrix.add_mul_mul_inv_eq_sub` (Woodbury), `Matrix.invOf_fromBlocks₂₂_eq`, `CFC.sqrt` and
the Hermitian eigenvalue API, `ProbabilityTheory.covariance` with full bilinearity,
`Kernel.IsReversible` / `Kernel.Invariant`, `MeasureTheory.tvDist` with
`tvDist_eq_integral_abs_rnDeriv_of_ac`, `HasSubgaussianMGF` with Hoeffding's lemma and the
one-sided sum inequality, `measure_le_le_exp_mul_mgf` and `iIndepFun.mgf_sum` (Chernoff),
`klFun` with its convexity, `measurePreserving_piFinSuccAbove` and `lintegral_prod_mul`,
`integral_fintype_prod_eq_pow`, `lintegral_image_eq_lintegral_abs_deriv_mul` and
`integral_image_eq_integral_abs_deriv_smul` (1-D change of variables),
`integral_Ioi_of_hasDerivAt_of_tendsto`, `tendsto_integral_filter_of_dominated_convergence`,
and `gaussianReal` with its affine transformation lemmas.
