import Poma.BayesClosure
import Poma.Mathlib.GaussianTail
import Poma.Mathlib.MatrixAux

/-!
# Decision-aware acquisition

Formalizes:

* `Theorem thm:correlation-acquisition` (i) the `√(-¼ log det R)` coupling bound,
  (ii) the ranking-reversal construction.
* `Theorem thm:v1-decision-voi` (i) the replica/Brier identity, (ii) the VOI upper bound.
* `Proposition thm:finite-sample-regret` the decomposed regret envelope.
* `Proposition prop:app-v47-decision-local` the decision-local regret certificate.

## Scope

`thm:correlation-acquisition` (ii) needs the bivariate normal orthant probability `Φ₂`
and Plackett's identity. Mathlib has neither, so `Φ₂` is **defined** here as the
orthant integral and the two analytic facts the manuscript uses (strict monotonicity in
`ρ`, and the limit at `ρ ↓ -1`) are isolated as separate hypotheses/lemmas. The reversal
itself is then an intermediate-value argument, which is where the manuscript's own proof
places the content.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace Poma

/-! ## Correlation-sensitive feasibility -/

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **`thm:correlation-acquisition` (i), the divergence computation.**

When the diagonal comparison matches the marginals, `tr(Σ_diag⁻¹ Σ) = K` and the Gaussian
KL collapses to the multivariate total correlation `-½ log det R`.

`MEDIUM`: requires `tr(Σ_diag⁻¹ Σ) = K` from matched diagonals and
`det R = det Σ / det Σ_diag`. -/
theorem gaussianKL_matched_diagonal (Sig Sigd R : Matrix K K ℝ)
    (hdiag : ∀ i, Sigd i i = Sig i i)
    (hoff : ∀ i j, i ≠ j → Sigd i j = 0)
    (hR : R = Sigd⁻¹ * Sig)
    (hSigd : IsUnit Sigd.det) (hSig : IsUnit Sig.det) :
    gaussianKL Sig Sigd = -(1 / 2 : ℝ) * Real.log R.det := by
  have hd : Sigd = Matrix.diagonal fun i => Sig i i := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hdiag]
    · rw [Matrix.diagonal_apply_ne _ h, hoff i j h]
  have hne : ∀ i, Sig i i ≠ 0 := by
    intro i hi
    refine hSigd.ne_zero ?_
    rw [hd, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have htr : (Sigd⁻¹ * Sig).trace = (Fintype.card K : ℝ) := by
    rw [hd]
    exact trace_inv_diagonal_mul Sig _ (fun i => rfl) hne
  have hdetR : R.det = Sig.det / Sigd.det := by
    rw [hR, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      div_eq_inv_mul]
  simp only [gaussianKL]
  rw [htr, hdetR, Real.log_div hSigd.ne_zero hSig.ne_zero,
    Real.log_div hSig.ne_zero hSigd.ne_zero]
  ring

/-- **`thm:correlation-acquisition` (i).**

Coupled and marginal-matched-diagonal feasibility differ by at most
`√(-¼ log det R)`. Obtained from `gaussianKL_matched_diagonal` and Pinsker.

`HARD`: depends on Pinsker (`Poma.pinsker_density`), which Mathlib lacks. -/
theorem feasibility_diff_le (Sig Sigd R : Matrix K K ℝ) (pR pind : ℝ)
    (hKL : gaussianKL Sig Sigd = -(1 / 2 : ℝ) * Real.log R.det)
    (hTV : |pR - pind| ≤ Real.sqrt (gaussianKL Sig Sigd / 2)) :
    |pR - pind| ≤ Real.sqrt (-(1 / 4 : ℝ) * Real.log R.det) := by
  rw [hKL] at hTV
  refine hTV.trans (le_of_eq ?_)
  congr 1
  ring

/-! ### Ranking reversal

`Φ₂ m₁ m₂ ρ` is the standard bivariate normal upper-orthant probability
`Pr(W₁ ≥ -m₁, W₂ ≥ -m₂)` with correlation `ρ`. -/

/-- The standard bivariate normal density with correlation `ρ`. -/
def bvnPdf (ρ : ℝ) (x y : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
    / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))

/-- The bivariate normal upper-orthant probability `Pr(W₁ ≥ -m₁, W₂ ≥ -m₂)`. -/
def Phi2 (m₁ m₂ ρ : ℝ) : ℝ :=
  ∫ x in Set.Ici (-m₁), ∫ y in Set.Ici (-m₂), bvnPdf ρ x y

/-- The standard normal CDF. -/
def Phi (x : ℝ) : ℝ := ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- **The bivariate orthant probability as a one-dimensional integral.**

Completing the square in `y` factors the bivariate density as
`φ(x) · 𝒩(ρx, 1-ρ²)(y)`, so the inner integral is a standard normal CDF value:

`Φ₂(m₁,m₂;ρ) = ∫_{x ≥ -m₁} φ(x) Φ((m₂ + ρx)/√(1-ρ²)) dx`.

Everything below about `Φ₂` is derived from this reduction, which is what makes the
bivariate statements accessible without any bivariate normal theory. -/
theorem phi2_eq_integral (m₁ m₂ ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Phi2 m₁ m₂ ρ = ∫ x in Set.Ici (-m₁),
      (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        * Phi ((m₂ + ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by
  obtain ⟨hρ1, hρ2⟩ := hρ
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs2
  have hsne : Real.sqrt (1 - ρ ^ 2) ≠ 0 := ne_of_gt hs
  have hssq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hs2.le
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpine : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt hpi
  have hpisq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  -- Completing the square factors the density.
  have hfac : ∀ x y : ℝ, bvnPdf ρ x y
      = (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        * (Real.exp (-(y - ρ * x) ^ 2 / (2 * Real.sqrt (1 - ρ ^ 2) ^ 2))
            / (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * Real.pi))) := by
    intro x y
    have hnum : -x ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 - (y - ρ * x) ^ 2
        = -(x ^ 2 - 2 * ρ * x * y + y ^ 2) := by rw [hssq]; ring
    have hA : -x ^ 2 / 2 + -(y - ρ * x) ^ 2 / (2 * Real.sqrt (1 - ρ ^ 2) ^ 2)
        = -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
      rw [← hnum, hssq]
      field_simp
      ring
    rw [bvnPdf, div_mul_div_comm, ← Real.exp_add, hA]
    congr 1
    rw [show Real.sqrt (2 * Real.pi)
          * (Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * Real.pi))
        = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)
          * Real.sqrt (1 - ρ ^ 2) by ring, hpisq]
  -- The inner integral is a standard normal CDF value.
  have hinner : ∀ x : ℝ, (∫ y in Set.Ici (-m₂), bvnPdf ρ x y)
      = (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        * Phi ((m₂ + ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by
    intro x
    rw [setIntegral_congr_fun measurableSet_Ici fun y _ => hfac x y, integral_const_mul,
      integral_Ici_gaussian_shift (ρ * x) (Real.sqrt (1 - ρ ^ 2)) (-m₂) hs, Phi,
      show m₂ + ρ * x = ρ * x - -m₂ by ring]
  rw [Phi2, setIntegral_congr_fun measurableSet_Ici fun x _ => hinner x]

/-- The standard normal density is positive. -/
theorem stdNormalPdf_pos (t : ℝ) :
    0 < Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  have h2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- The standard normal density is integrable. -/
theorem integrable_stdNormalPdf :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ) / 2) (by norm_num)
  have he : (fun t : ℝ => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) / 2) * t ^ 2) := by
    funext t
    rw [show -((1 : ℝ) / 2) * t ^ 2 = -t ^ 2 / 2 by ring]
    ring
  rw [he]
  exact h.const_mul _

/-- The support of the standard normal density is everything. -/
theorem support_stdNormalPdf :
    (Function.support fun t : ℝ => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true, Function.mem_support]
  exact ne_of_gt (stdNormalPdf_pos t)

/-- The standard normal CDF is positive. -/
theorem Phi_pos (x : ℝ) : 0 < Phi x := by
  rw [Phi, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => (stdNormalPdf_pos t).le)
    integrable_stdNormalPdf.integrableOn, support_stdNormalPdf, Set.univ_inter]
  simp [Real.volume_Iic]

/-- The standard normal CDF is strictly increasing. -/
theorem Phi_strictMono : StrictMono Phi := by
  intro x y hxy
  have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := by
    rw [Set.disjoint_left]
    intro a ha hb
    exact absurd hb.1 (not_lt.mpr ha)
  have hsplit : Set.Iic y = Set.Iic x ∪ Set.Ioc x y :=
    (Set.Iic_union_Ioc_eq_Iic hxy.le).symm
  have hpos : 0 < ∫ t in Set.Ioc x y,
      Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => (stdNormalPdf_pos t).le)
      integrable_stdNormalPdf.integrableOn, support_stdNormalPdf, Set.univ_inter,
      Real.volume_Ioc]
    simp [hxy]
  rw [Phi, Phi, hsplit, setIntegral_union hdisj measurableSet_Ioc
    integrable_stdNormalPdf.integrableOn integrable_stdNormalPdf.integrableOn]
  linarith

/-- `Φ(0) = 1/2`: the standard normal density is even and integrates to `1`. -/
theorem Phi_zero : Phi 0 = 1 / 2 := by
  have hsplit : (∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      + (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = ∫ u : ℝ, Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
    intervalIntegral.integral_Iic_add_Ioi integrable_stdNormalPdf.integrableOn
      integrable_stdNormalPdf.integrableOn
  rw [integral_Ioi_stdNormalPdf 0, neg_zero, integral_stdNormalPdf_eq_one] at hsplit
  rw [Phi]
  linarith

/-- **`Φ(t) → 0` as `t → -∞`**, by dominated convergence on the indicator
representation `Φ(t) = ∫ 1_{u ≤ t} φ(u) du`. -/
theorem tendsto_Phi_atBot : Filter.Tendsto Phi Filter.atBot (nhds 0) := by
  have hφmeas : Measurable fun u : ℝ =>
      Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by fun_prop
  have hbound : ∀ t : ℝ, ∀ u : ℝ,
      ‖Set.indicator (Set.Iic t)
        (fun u : ℝ => Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) u‖
        ≤ Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    intro t u
    by_cases h : u ∈ Set.Iic t
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs,
        abs_of_nonneg (stdNormalPdf_pos u).le]
    · rw [Set.indicator_of_notMem h, norm_zero]
      exact (stdNormalPdf_pos u).le
  have hlim : ∀ u : ℝ, Filter.Tendsto (fun t : ℝ =>
      Set.indicator (Set.Iic t)
        (fun u : ℝ => Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) u)
      Filter.atBot (nhds 0) := by
    intro u
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_lt_atBot u] with t ht
    exact (Set.indicator_of_notMem (by simp only [Set.mem_Iic]; linarith) _).symm
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := Filter.atBot)
    (F := fun (t : ℝ) (u : ℝ) => Set.indicator (Set.Iic t)
      (fun u : ℝ => Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) u)
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun u : ℝ => Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))
    (.of_forall fun _ => (hφmeas.indicator measurableSet_Iic).aestronglyMeasurable)
    (.of_forall fun t => .of_forall (hbound t))
    integrable_stdNormalPdf
    (.of_forall hlim)
  simp only [integral_zero] at h
  refine h.congr fun t => ?_
  rw [integral_indicator measurableSet_Iic, Phi]

/-- The standard normal CDF is at most `1`. -/
theorem Phi_le_one (t : ℝ) : Phi t ≤ 1 := by
  rw [Phi]
  calc ∫ u in Set.Iic t, Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      ≤ ∫ u : ℝ, Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi) :=
        setIntegral_le_integral integrable_stdNormalPdf
          (.of_forall fun u => (stdNormalPdf_pos u).le)
    _ = 1 := integral_stdNormalPdf_eq_one

/-- The algebraic simplification behind `hasDerivAt_shiftRatio`, stated with the square
root abstracted into a variable `S` with `S² = 1 - ρ²`. -/
private theorem shiftRatio_deriv_algebra (m x ρ S : ℝ) (hS : S ≠ 0)
    (hssq : S ^ 2 = 1 - ρ ^ 2) :
    (x * S - (m + ρ * x) * (1 / (2 * S) * -(2 * ρ ^ 1))) / S ^ 2
      = (x + ρ * m) / S ^ 3 := by
  field_simp
  linear_combination x * hssq

/-- The derivative of the inner argument `ρ ↦ (m + ρx)/√(1-ρ²)`, which is
`(x + ρm)/(1-ρ²)^{3/2}`. -/
theorem hasDerivAt_shiftRatio (m x : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun r => (m + r * x) / Real.sqrt (1 - r ^ 2))
      ((x + ρ * m) / Real.sqrt (1 - ρ ^ 2) ^ 3) ρ := by
  obtain ⟨h1, h2⟩ := hρ
  have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs2
  have hsne : Real.sqrt (1 - ρ ^ 2) ≠ 0 := ne_of_gt hs
  have hssq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hs2.le
  have hc : HasDerivAt (fun r : ℝ => m + r * x) x ρ := by
    simpa using ((hasDerivAt_id ρ).mul_const x).const_add m
  have hu : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * ρ ^ 1)) ρ :=
    (hasDerivAt_pow 2 ρ).const_sub 1
  have hd : HasDerivAt (fun r : ℝ => Real.sqrt (1 - r ^ 2))
      (1 / (2 * Real.sqrt (1 - ρ ^ 2)) * -(2 * ρ ^ 1)) ρ :=
    (Real.hasDerivAt_sqrt (ne_of_gt hs2)).comp ρ hu
  have h := hc.div hd hsne
  rw [shiftRatio_deriv_algebra m x ρ _ hsne hssq] at h
  exact h

/-- **`ρ ↦ (m + ρx)/√(1-ρ²)` is strictly increasing on `(-1,1)`** whenever `m ≤ 0` and
`x > -m`, because its derivative `(x + ρm)/(1-ρ²)^{3/2}` has numerator
`x + ρm > -m + ρm = m(ρ-1) ≥ 0`.

This is the pointwise mechanism behind monotonicity of the orthant probability in `ρ`, and
it is the reason the reversal in `thm:correlation-acquisition` (ii) is confined to
candidates below their thresholds: for `m > 0` the numerator changes sign on the domain of
integration and no pointwise argument is available. -/
theorem strictMonoOn_shiftRatio {m x : ℝ} (hm : m ≤ 0) (hx : -m < x) :
    StrictMonoOn (fun r => (m + r * x) / Real.sqrt (1 - r ^ 2)) (Set.Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun ρ hρ => (hasDerivAt_shiftRatio m x hρ).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioo] at hρ
    rw [(hasDerivAt_shiftRatio m x hρ).deriv]
    obtain ⟨h1, h2⟩ := hρ
    have hs2 : 0 < 1 - ρ ^ 2 := by nlinarith
    have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr hs2
    have hnum : 0 < x + ρ * m := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hm) (sub_nonneg.mpr h2.le)]
    exact div_pos hnum (pow_pos hs 3)

/-- **Plackett's identity**: `∂Φ₂(m,m;ρ)/∂ρ = (2π√(1-ρ²))⁻¹ exp(-m²/(1+ρ)) > 0`,
hence `ρ ↦ Φ₂(m,m;ρ)` is strictly increasing on `(-1,1)`.

Plackett's identity holds for every `m`, but proving it means differentiating a
two-dimensional parametric integral and then evaluating the result in closed form. For
`m ≤ 0` — the only regime in which the reversal of `ranking_reversal` can occur, and the
one the manuscript's proof uses — **no calculus under the integral is needed**: after the
reduction `phi2_eq_integral` the integrand is *pointwise* strictly increasing in `ρ` over
the whole domain of integration, since the derivative of `(m + ρx)/√(1-ρ²)` has numerator
`x + ρm > -m + ρm = m(ρ-1) ≥ 0` there (`strictMonoOn_shiftRatio`).

For `m > 0` that numerator changes sign inside the domain and no pointwise argument is
available. The general case reduces to this one via
`Φ₂(m,m;ρ) = 2Φ(m) - 1 + Φ₂(-m,-m;ρ)`, whose proof needs
`∫ φ(x) Φ(a + bx) dx = Φ(a/√(1+b²))`, i.e. the law of a linear combination of independent
Gaussians. That reduction is *not* formalized here, so the hypothesis `m ≤ 0` is a genuine
restriction relative to Plackett — recorded rather than hidden. -/
theorem phi2_strictMonoOn_rho {m : ℝ} (hm : m ≤ 0) :
    StrictMonoOn (fun ρ => Phi2 m m ρ) (Set.Ioo (-1 : ℝ) 1) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  have hPhimeas : Measurable Phi := Phi_strictMono.monotone.measurable
  have hgmeas : ∀ ρ : ℝ, Measurable fun x : ℝ =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2)) := by
    intro ρ
    exact (by fun_prop : Measurable fun x : ℝ =>
        Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)).mul
      (hPhimeas.comp (by fun_prop))
  have hgint : ∀ ρ : ℝ, IntegrableOn (fun x : ℝ =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2))) (Set.Ioi (-m)) := by
    intro ρ
    refine Integrable.mono' integrable_stdNormalPdf.integrableOn
      (hgmeas ρ).aestronglyMeasurable (.of_forall fun x => ?_)
    have h0 : 0 ≤ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2)) :=
      mul_nonneg (stdNormalPdf_pos x).le (Phi_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (stdNormalPdf_pos x).le (Phi_le_one _)
  -- Pointwise strict monotonicity on the domain of integration.
  have hstrict : ∀ x ∈ Set.Ioi (-m),
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₁ * x) / Real.sqrt (1 - ρ₁ ^ 2))
        < Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₂ * x) / Real.sqrt (1 - ρ₂ ^ 2)) := by
    intro x hx
    exact mul_lt_mul_of_pos_left
      (Phi_strictMono (strictMonoOn_shiftRatio hm hx h₁ h₂ hlt)) (stdNormalPdf_pos x)
  show Phi2 m m ρ₁ < Phi2 m m ρ₂
  rw [phi2_eq_integral m m ρ₁ h₁, phi2_eq_integral m m ρ₂ h₂,
    integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (-m))] fun x =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₂ * x) / Real.sqrt (1 - ρ₂ ^ 2))
        - Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₁ * x) / Real.sqrt (1 - ρ₁ ^ 2)) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact .of_forall fun x hx => le_of_lt (sub_pos.mpr (hstrict x hx))
  have hsupp : 0 < (volume.restrict (Set.Ioi (-m))) (Function.support fun x =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₂ * x) / Real.sqrt (1 - ρ₂ ^ 2))
        - Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
          * Phi ((m + ρ₁ * x) / Real.sqrt (1 - ρ₁ ^ 2))) := by
    have hsub : Set.Ioi (-m) ⊆ Function.support fun x =>
        Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
            * Phi ((m + ρ₂ * x) / Real.sqrt (1 - ρ₂ ^ 2))
          - Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
            * Phi ((m + ρ₁ * x) / Real.sqrt (1 - ρ₁ ^ 2)) :=
      fun x hx => sub_ne_zero.mpr (ne_of_gt (hstrict x hx))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply_self, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hpos := (integral_pos_iff_support_of_nonneg_ae hnn ((hgint ρ₂).sub (hgint ρ₁))).mpr hsupp
  rw [integral_sub (hgint ρ₂) (hgint ρ₁)] at hpos
  linarith

/-- The degenerate limit `Φ₂(m,m;ρ) → max(0, 2Φ(m) - 1)` as `ρ ↓ -1`, which vanishes
exactly when `m < 0` (since then `Φ(m) < 1/2`). This is what makes the reversal possible
only for candidates below their thresholds.

For `m ≤ 0` the limit is `0`, and it is reached by dominated convergence on the reduction
`phi2_eq_integral`: on the domain of integration `x > -m` the numerator `m + ρx` tends to
`m - x < 0` while `√(1-ρ²) ↓ 0`, so the inner CDF argument tends to `-∞` and
`Φ → 0` (`tendsto_Phi_atBot`), with `φ` as the dominating function. Restricting to `m ≤ 0`
also makes `max 0 (2Φ(m) - 1) = 0`, since `Φ(m) ≤ Φ(0) = 1/2`.

For `m > 0` the limit `2Φ(m) - 1` is positive and the same argument does not apply: the
pointwise limit of the integrand is then `φ(x)·1{x < m}` rather than `0`, and identifying
`∫_{-m}^{m} φ` with `2Φ(m) - 1` needs the reflection identity `Φ(-m) = 1 - Φ(m)`. As with
`phi2_strictMonoOn_rho`, the hypothesis is recorded rather than hidden. -/
theorem phi2_tendsto_neg_one {m : ℝ} (hm : m ≤ 0) :
    Filter.Tendsto (fun ρ => Phi2 m m ρ) (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhds (max 0 (2 * Phi m - 1))) := by
  have hPhim : Phi m ≤ 1 / 2 := by
    rw [← Phi_zero]
    exact Phi_strictMono.monotone hm
  rw [max_eq_left (by linarith : 2 * Phi m - 1 ≤ 0)]
  have hPhimeas : Measurable Phi := Phi_strictMono.monotone.measurable
  have hFmeas : ∀ ρ : ℝ, AEStronglyMeasurable (fun x : ℝ =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2)))
      (volume.restrict (Set.Ioi (-m))) := by
    intro ρ
    exact (((by fun_prop : Measurable fun x : ℝ =>
        Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)).mul
      (hPhimeas.comp (by fun_prop)))).aestronglyMeasurable
  have hFbound : ∀ ρ : ℝ, ∀ x : ℝ,
      ‖Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2))‖
        ≤ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
    intro ρ x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (stdNormalPdf_pos x).le (Phi_pos _).le)]
    exact mul_le_of_le_one_right (stdNormalPdf_pos x).le (Phi_le_one _)
  -- `√(1-ρ²) ↓ 0` through positive values.
  have hden : Filter.Tendsto (fun ρ : ℝ => Real.sqrt (1 - ρ ^ 2))
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun ρ : ℝ => Real.sqrt (1 - ρ ^ 2) := by fun_prop
      have h : Filter.Tendsto (fun ρ : ℝ => Real.sqrt (1 - ρ ^ 2))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1)))
          (nhds (Real.sqrt (1 - (-1 : ℝ) ^ 2))) :=
        (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [self_mem_nhdsWithin,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 1))] with ρ h1 h2
      have h1' : (-1 : ℝ) < ρ := h1
      exact Real.sqrt_pos.mpr (by nlinarith)
  -- On `x > -m` the inner argument tends to `-∞`, so the integrand tends to `0`.
  have hFlim : ∀ x ∈ Set.Ioi (-m), Filter.Tendsto (fun ρ : ℝ =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhds 0) := by
    intro x hx
    have hxm : -m < x := hx
    have hL : m + (-1 : ℝ) * x < 0 := by linarith
    have hnum : Filter.Tendsto (fun ρ : ℝ => m + ρ * x)
        (nhdsWithin (-1) (Set.Ioi (-1))) (nhds (m + (-1 : ℝ) * x)) := by
      have hc : Continuous fun ρ : ℝ => m + ρ * x := by fun_prop
      exact (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
    have hinv : Filter.Tendsto (fun ρ : ℝ => (Real.sqrt (1 - ρ ^ 2))⁻¹)
        (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hratio : Filter.Tendsto
        (fun ρ : ℝ => (m + ρ * x) / Real.sqrt (1 - ρ ^ 2))
        (nhdsWithin (-1) (Set.Ioi (-1))) Filter.atBot := by
      have h := Filter.Tendsto.neg_mul_atTop hL hnum hinv
      simpa [div_eq_mul_inv] using h
    have hPhi := tendsto_Phi_atBot.comp hratio
    simpa using hPhi.const_mul (Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (-m)))
    (l := nhdsWithin (-1 : ℝ) (Set.Ioi (-1)))
    (F := fun (ρ : ℝ) (x : ℝ) =>
      Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
        * Phi ((m + ρ * x) / Real.sqrt (1 - ρ ^ 2)))
    (f := fun _ : ℝ => (0 : ℝ))
    (bound := fun x : ℝ => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi))
    (.of_forall hFmeas) (.of_forall fun ρ => .of_forall (hFbound ρ))
    integrable_stdNormalPdf.integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hFlim))
  simp only [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds (by norm_num : (-1 : ℝ) < 1))] with ρ h1 h2
  rw [phi2_eq_integral m m ρ ⟨h1, h2⟩, integral_Ici_eq_integral_Ioi]

/-- **`thm:correlation-acquisition` (ii), the reversal.**

Diagonal acquisition ranks `A` above `B` whenever `m_B < m_A < 0`, *for every* pair of
correlations, because `p_ind = Φ(m)²` does not see `ρ`. But coupled feasibility is
continuous and strictly increasing in `ρ` and tends to `0` as `ρ ↓ -1`, so there is a
threshold `ρ_crit < ρ_B` below which the true ordering is reversed.

This is stated as a consequence of the two analytic facts above, matching the structure
of the manuscript's proof (strict monotonicity + IVT).

`MEDIUM` once `phi2_strictMonoOn_rho` and `phi2_tendsto_neg_one` are available. -/
theorem ranking_reversal (mA mB ρB : ℝ)
    (hmA : mA < 0) (hmBA : mB < mA) (hρB : ρB ∈ Set.Ioo (-1 : ℝ) 1)
    (hpB : 0 < Phi2 mB mB ρB)
    (hlim : Filter.Tendsto (fun ρ => Phi2 mA mA ρ)
      (nhdsWithin (-1) (Set.Ioi (-1))) (nhds 0)) :
    (Phi mB ^ 2 < Phi mA ^ 2) ∧
      ∃ ρcrit ∈ Set.Ioo (-1 : ℝ) ρB,
        ∀ ρA ∈ Set.Ioo (-1 : ℝ) ρcrit, Phi2 mA mA ρA < Phi2 mB mB ρB := by
  refine ⟨?_, ?_⟩
  · exact pow_lt_pow_left₀ (Phi_strictMono hmBA) (Phi_pos mB).le two_ne_zero
  · have hev : ∀ᶠ ρ in nhdsWithin (-1 : ℝ) (Set.Ioi (-1)),
        Phi2 mA mA ρ < Phi2 mB mB ρB :=
      Filter.Tendsto.eventually_lt_const hpB hlim
    rw [Filter.eventually_iff] at hev
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hu' : (-1 : ℝ) < u := hu
    have hcu : (-1 : ℝ) < min u ρB := lt_min hu' hρB.1
    have hcB : min u ρB ≤ ρB := min_le_right _ _
    have hcU : min u ρB ≤ u := min_le_left _ _
    refine ⟨(-1 + min u ρB) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    intro ρA hρA
    exact hsub ⟨hρA.1, by have := hρA.2; linarith⟩

/-! ## Decision-specific value of information

This is the most self-contained of the decision results: part (ii) is elementary once
the positive-part identity `t₊ = (|t| + t)/2` and Cauchy–Schwarz are in place. -/

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

/-- **`thm:v1-decision-voi` (i), the Brier identity.**

The expected Brier-risk reduction from observing `Y_a` equals `Var(p_i(Y_a))`, which is
bounded by `p_i(1 - p_i)`: pre-assay risk is `p_i(1-p_i)` and expected post-assay risk is
`p_i - E[p_i(Y_a)²]`.

`MEDIUM`: `variance_eq_sub` plus `p ∈ [0,1]` for the bound. -/
theorem brier_reduction_eq_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pY : Ω → ℝ) (pbar : ℝ)
    (hmean : ∫ ω, pY ω ∂μ = pbar) (hrange : ∀ ω, pY ω ∈ Set.Icc (0 : ℝ) 1)
    (hint : MemLp pY 2 μ) :
    (pbar * (1 - pbar)) - (pbar - ∫ ω, (pY ω) ^ 2 ∂μ) = variance pY μ
      ∧ variance pY μ ≤ pbar * (1 - pbar) := by
  have hsq : ∫ ω, (pY ω) ^ 2 ∂μ = μ[pY ^ 2] := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Pi.pow_apply]
  have hv : variance pY μ = (∫ ω, (pY ω) ^ 2 ∂μ) - pbar ^ 2 := by
    rw [variance_eq_sub hint, hsq, hmean]
  -- `p² ≤ p` pointwise on `[0,1]`, hence `∫ p² ≤ pbar`
  have hle : ∫ ω, (pY ω) ^ 2 ∂μ ≤ pbar := by
    rw [← hmean]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      (hint.integrable (by norm_num))
      (Filter.Eventually.of_forall fun ω => ?_)
    obtain ⟨h0, h1⟩ := hrange ω
    nlinarith
  refine ⟨by rw [hv]; ring, ?_⟩
  rw [hv]
  nlinarith [hle]

/- **On the replica identity of `thm:v1-decision-voi` (i).**

The manuscript also records
`Pr(Z⁽¹⁾ ∈ R, Z⁽²⁾ ∈ R) = E[p(Y_a)²]` for two conditionally independent replicas sharing
a fresh `Y_a⋆`. Once the replica pair is *constructed* as a conditionally independent
product given `Y_a⋆`, this is the tower property applied to that construction, i.e. it
is definitional relative to the construction rather than a separate mathematical fact.
It is therefore deliberately **not** stated as a theorem here; the content that does the
work downstream is `brier_reduction_eq_variance` together with the covariance entries
`B_ij`, which enter `voi_bounds` through `s i`. -/

/-- The pointwise step of `thm:v1-decision-voi` (ii):
`max(0, maxᵢ aᵢ) ≤ ∑ᵢ (aᵢ)₊`. -/
theorem max_sup'_le_sum_posPart (T : Finset ι) (hT : T.Nonempty) (a : ι → ℝ) :
    max 0 (T.sup' hT a) ≤ ∑ i ∈ T, max (a i) 0 := by
  rcases le_or_gt (T.sup' hT a) 0 with h | h
  · refine le_trans (le_of_eq (max_eq_left h)) ?_
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · rw [max_eq_right h.le]
    obtain ⟨j, hj, hje⟩ := T.exists_mem_eq_sup' hT a
    rw [hje]
    refine le_trans (le_max_left (a j) 0) ?_
    exact Finset.single_le_sum (fun i _ => le_max_right (a i) 0) hj

/-- **`thm:v1-decision-voi` (ii), the per-rival bound.**

For a mean-zero `X` with `E[X²] = s²` and a gap `g ≥ 0`,
`E[(X - g)₊] = ½(E|X - g| - g) ≤ ½(√(g² + s²) - g)`.

The first step is the identity `t₊ = (|t| + t)/2`; the second is Cauchy–Schwarz
`E|X-g| ≤ √(E[(X-g)²]) = √(g² + s²)`.

`MEDIUM`: both steps are available in Mathlib (`abs_add_self`-style rewriting and
`inner_mul_le_norm_mul_norm` / `integral_abs_le_sqrt_integral_sq`). -/
theorem posPart_integral_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (g s : ℝ) (hg : 0 ≤ g)
    (hX : MemLp X 2 μ)
    (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, (X ω) ^ 2 ∂μ = s ^ 2) :
    ∫ ω, max (X ω - g) 0 ∂μ ≤ (Real.sqrt (g ^ 2 + s ^ 2) - g) / 2 := by
  have hXint : Integrable X μ := hX.integrable (by norm_num)
  have hYLp : MemLp (fun ω => X ω - g) 2 μ := hX.sub (memLp_const g)
  have hYint : Integrable (fun ω => X ω - g) μ := hXint.sub (integrable_const g)
  have hY2 : Integrable (fun ω => (X ω - g) ^ 2) μ := hYLp.integrable_sq
  have hX2 : Integrable (fun ω => (X ω) ^ 2) μ := hX.integrable_sq
  -- second moment of the shifted variable, via shift-invariance of the variance
  have hXsq : μ[X ^ 2] = ∫ ω, (X ω) ^ 2 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Pi.pow_apply]
  have hvarX : variance X μ = s ^ 2 := by
    rw [variance_eq_sub hX, hXsq, hsq, hmean]; ring
  have hmeanY : ∫ ω, (X ω - g) ∂μ = -g := by
    rw [integral_sub hXint (integrable_const g), hmean, integral_const]
    simp
  have hvarY : variance (fun ω => X ω - g) μ = s ^ 2 := by
    rw [variance_sub_const hX.aestronglyMeasurable g]; exact hvarX
  have hYsq : μ[(fun ω => X ω - g) ^ 2] = ∫ ω, (X ω - g) ^ 2 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Pi.pow_apply]
  have hsqY : ∫ ω, (X ω - g) ^ 2 ∂μ = g ^ 2 + s ^ 2 := by
    have h := variance_eq_sub hYLp
    rw [hYsq, hmeanY, hvarY] at h
    nlinarith [h]
  -- positive part via `t₊ = (|t| + t)/2`
  have hmax : ∀ ω, max (X ω - g) 0 = (|X ω - g| + (X ω - g)) / 2 := by
    intro ω
    rcases le_total (X ω - g) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hCS := integral_abs_le_sqrt_integral_sq μ (fun ω => X ω - g) hYint hY2
  rw [hsqY] at hCS
  rw [integral_congr_ae (Filter.Eventually.of_forall hmax), integral_div,
    integral_add hYint.abs hYint, hmeanY]
  linarith

/-- Pointwise: the sup over `C` minus the incumbent is dominated by the sum of the
rivals' positive parts. If the maximizer *is* the incumbent the left side is `0`. -/
theorem sup'_sub_le_sum_posPart (C : Finset ι) (hC : C.Nonempty) (i₀ : ι)
    (hi₀ : i₀ ∈ C) (f : ι → ℝ) :
    C.sup' hC f - f i₀ ≤ ∑ i ∈ C.erase i₀, max (f i - f i₀) 0 := by
  obtain ⟨j, hj, hje⟩ := C.exists_mem_eq_sup' hC f
  rw [hje]
  by_cases h : j = i₀
  · subst h
    simp only [sub_self]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · have hjm : j ∈ C.erase i₀ := Finset.mem_erase.mpr ⟨h, hj⟩
    exact le_trans (le_max_left (f j - f i₀) 0)
      (Finset.single_le_sum (f := fun i => max (f i - f i₀) 0)
        (fun i _ => le_max_right _ _) hjm)

/-- **`thm:v1-decision-voi` (ii), assembled.**

`0 ≤ VOI(a) ≤ min{1 - p₀, ½ ∑_{i≠i₀} (√(gᵢ² + sᵢ²) - gᵢ)}`.

The lower bound holds because the incumbent is always available; the first upper bound
because posterior probabilities are at most `1`; the second by
`max_sup'_le_sum_posPart` followed by `posPart_integral_bound` on each rival.

`MEDIUM`: assembly of the three lemmas above. -/
theorem voi_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ C) (hC : C.Nonempty)
    (p : ι → Ω → ℝ) (pbar : ι → ℝ) (s : ι → ℝ)
    (hmean : ∀ i, ∫ ω, p i ω ∂μ = pbar i)
    (hrange : ∀ i ω, p i ω ∈ Set.Icc (0 : ℝ) 1)
    (hbest : ∀ i ∈ C, pbar i ≤ pbar i₀)
    (hs : ∀ i, ∫ ω, (p i ω - p i₀ ω - (pbar i - pbar i₀)) ^ 2 ∂μ = (s i) ^ 2)
    (hLp : ∀ i, MemLp (p i) 2 μ)
    (hsupint : Integrable (fun ω => C.sup' hC (fun i => p i ω)) μ)
    (hmaxint : ∀ i ∈ C.erase i₀,
      Integrable (fun ω => max (p i ω - p i₀ ω) 0) μ) :
    0 ≤ (∫ ω, C.sup' hC (fun i => p i ω) ∂μ) - pbar i₀
      ∧ (∫ ω, C.sup' hC (fun i => p i ω) ∂μ) - pbar i₀
          ≤ min (1 - pbar i₀)
            ((1 / 2 : ℝ) * ∑ i ∈ C.erase i₀,
              (Real.sqrt ((pbar i₀ - pbar i) ^ 2 + (s i) ^ 2)
                - (pbar i₀ - pbar i))) := by
  have hp0 : Integrable (p i₀) μ := (hLp i₀).integrable (by norm_num)
  -- lower bound: the incumbent is always available
  have hge : pbar i₀ ≤ ∫ ω, C.sup' hC (fun i => p i ω) ∂μ := by
    rw [← hmean i₀]
    exact integral_mono hp0 hsupint fun ω => Finset.le_sup' (fun i => p i ω) hi₀
  -- first upper bound: posterior probabilities are at most one
  have hle1 : (∫ ω, C.sup' hC (fun i => p i ω) ∂μ) ≤ 1 := by
    have h := integral_mono hsupint (integrable_const (1 : ℝ))
      fun ω => Finset.sup'_le _ _ fun i _ => (hrange i ω).2
    simpa using h
  -- per-rival bound
  have hrival : ∀ i ∈ C.erase i₀,
      ∫ ω, max (p i ω - p i₀ ω) 0 ∂μ
        ≤ (Real.sqrt ((pbar i₀ - pbar i) ^ 2 + (s i) ^ 2)
            - (pbar i₀ - pbar i)) / 2 := by
    intro i hi
    have hiC : i ∈ C := Finset.mem_of_mem_erase hi
    have hXLp : MemLp (fun ω => p i ω - p i₀ ω - (pbar i - pbar i₀)) 2 μ :=
      ((hLp i).sub (hLp i₀)).sub (memLp_const _)
    have hdiff : Integrable (fun ω => p i ω - p i₀ ω) μ :=
      ((hLp i).integrable (by norm_num)).sub hp0
    have hmeanDiff : ∫ ω, (p i ω - p i₀ ω) ∂μ = pbar i - pbar i₀ := by
      rw [integral_sub ((hLp i).integrable (by norm_num)) hp0, hmean i, hmean i₀]
    have hmeanX : ∫ ω, (p i ω - p i₀ ω - (pbar i - pbar i₀)) ∂μ = 0 := by
      rw [integral_sub hdiff (integrable_const _), hmeanDiff, integral_const]
      simp
    have hgnn : 0 ≤ pbar i₀ - pbar i := by linarith [hbest i hiC]
    have hb := posPart_integral_bound μ
      (fun ω => p i ω - p i₀ ω - (pbar i - pbar i₀))
      (pbar i₀ - pbar i) (s i) hgnn hXLp hmeanX (hs i)
    have hcongr : ∀ ω,
        max (p i ω - p i₀ ω - (pbar i - pbar i₀) - (pbar i₀ - pbar i)) 0
          = max (p i ω - p i₀ ω) 0 := by
      intro ω; congr 1; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr)] at hb
    exact hb
  -- second upper bound
  have hsum : (∫ ω, C.sup' hC (fun i => p i ω) ∂μ) - pbar i₀
      ≤ (1 / 2 : ℝ) * ∑ i ∈ C.erase i₀,
          (Real.sqrt ((pbar i₀ - pbar i) ^ 2 + (s i) ^ 2)
            - (pbar i₀ - pbar i)) := by
    have h1 : (∫ ω, C.sup' hC (fun i => p i ω) ∂μ) - pbar i₀
        = ∫ ω, (C.sup' hC (fun i => p i ω) - p i₀ ω) ∂μ := by
      rw [integral_sub hsupint hp0, hmean i₀]
    rw [h1]
    calc ∫ ω, (C.sup' hC (fun i => p i ω) - p i₀ ω) ∂μ
        ≤ ∫ ω, ∑ i ∈ C.erase i₀, max (p i ω - p i₀ ω) 0 ∂μ := by
          refine integral_mono (hsupint.sub hp0)
            (integrable_finsetSum _ hmaxint) fun ω => ?_
          exact sup'_sub_le_sum_posPart C hC i₀ hi₀ (fun i => p i ω)
      _ = ∑ i ∈ C.erase i₀, ∫ ω, max (p i ω - p i₀ ω) 0 ∂μ :=
          integral_finsetSum _ hmaxint
      _ ≤ ∑ i ∈ C.erase i₀,
            (Real.sqrt ((pbar i₀ - pbar i) ^ 2 + (s i) ^ 2)
              - (pbar i₀ - pbar i)) / 2 := Finset.sum_le_sum hrival
      _ = (1 / 2 : ℝ) * ∑ i ∈ C.erase i₀,
            (Real.sqrt ((pbar i₀ - pbar i) ^ 2 + (s i) ^ 2)
              - (pbar i₀ - pbar i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  exact ⟨by linarith, le_min (by linarith) hsum⟩

/-! ## Decomposed decision regret -/

/-- **`thm:finite-sample-regret`, the selection step.**

Because `x̂` maximizes the *estimated* objective on a fixed finite candidate set, its
true regret is at most twice the uniform estimation error. This is the step that
converts a uniform error bound into a regret bound, and it is where the "fixed finite
candidate set" hypothesis is used. -/
theorem argmax_regret_le_two_sup (C : Finset ι) (hC : C.Nonempty)
    (pstar phat : ι → ℝ) (xhat : ι) (hmem : xhat ∈ C)
    (hmax : ∀ i ∈ C, phat i ≤ phat xhat) :
    C.sup' hC pstar - pstar xhat
      ≤ 2 * C.sup' hC (fun i => |pstar i - phat i|) := by
  obtain ⟨j, hj, hje⟩ := C.exists_mem_eq_sup' hC pstar
  have e₁ : pstar j - phat j ≤ C.sup' hC (fun i => |pstar i - phat i|) :=
    le_trans (le_abs_self _) (Finset.le_sup' (fun i => |pstar i - phat i|) hj)
  have e₂ : phat xhat - pstar xhat ≤ C.sup' hC (fun i => |pstar i - phat i|) := by
    refine le_trans ?_ (Finset.le_sup' (fun i => |pstar i - phat i|) hmem)
    rw [← neg_sub (pstar xhat) (phat xhat)]
    exact neg_le_abs _
  have e₃ : phat j ≤ phat xhat := hmax j hj
  rw [hje]
  linarith

/-- **`thm:finite-sample-regret`, the envelope.**

`max p⋆ - p⋆(x̂) ≤ 2 ε_model + √(2 D_max) + 2 √(log(2N/δ)/(2M))`,
the three terms being physical model discrepancy, spectral truncation (via Pinsker from
`thm:joint-candidate-assay-closure` (iii)) and Monte Carlo error (via Hoeffding and a
union bound over the `N` candidates).

NOTE, as the manuscript stresses: `ε_model` is **not** determined by the fitted
posterior. It appears here as a hypothesis, so the theorem is explicitly model-relative
and makes no claim about unobserved physical experiments.

`MEDIUM-HARD`: the assembly is a triangle inequality over `argmax_regret_le_two_sup`;
the Hoeffding/union-bound term is the part needing real work. -/
theorem finite_sample_regret_envelope (C : Finset ι) (hC : C.Nonempty)
    (pstar ppost pr' phat : ι → ℝ) (xhat : ι) (hmem : xhat ∈ C)
    (hmax : ∀ i ∈ C, phat i ≤ phat xhat)
    (εmodel Dmax mcErr : ℝ)
    (hmodel : ∀ i ∈ C, |pstar i - ppost i| ≤ εmodel)
    (htrunc : ∀ i ∈ C, |ppost i - pr' i| ≤ Real.sqrt (Dmax / 2))
    (hmc : ∀ i ∈ C, |pr' i - phat i| ≤ mcErr) :
    C.sup' hC pstar - pstar xhat
      ≤ 2 * εmodel + 2 * Real.sqrt (Dmax / 2) + 2 * mcErr := by
  have h := argmax_regret_le_two_sup C hC pstar phat xhat hmem hmax
  have hb : C.sup' hC (fun i => |pstar i - phat i|)
      ≤ εmodel + Real.sqrt (Dmax / 2) + mcErr := by
    refine Finset.sup'_le _ _ fun i hi => ?_
    calc |pstar i - phat i|
        = |(pstar i - ppost i) + (ppost i - pr' i) + (pr' i - phat i)| := by
          congr 1; ring
      _ ≤ |pstar i - ppost i| + |ppost i - pr' i| + |pr' i - phat i| :=
          abs_add_three _ _ _
      _ ≤ εmodel + Real.sqrt (Dmax / 2) + mcErr := by
          gcongr
          exacts [hmodel i hi, htrunc i hi, hmc i hi]
  linarith

/-! ## Decision-local post-selection certificate -/

/-- **`prop:app-v47-decision-local` (1), the Gaussian positive-part integral.**

`E[(Z)₊] = σ φ(Δ̃/σ) - Δ̃ Φ(-Δ̃/σ)` for `Z ~ N(-Δ̃, σ²)`.

Proved by pushing `N(-Δ̃, σ²)` back to `N(0,1)` through `u ↦ σu - Δ̃` (Mathlib's
`gaussianReal_map_const_mul` and `gaussianReal_map_sub_const`), after which the positive
part confines the integral to `u > Δ̃/σ` and the two half-line integrals of
`Poma/Mathlib/GaussianTail.lean` finish it. -/
theorem gaussian_posPart_integral (Δt σ : ℝ) (hσ : 0 < σ) :
    ∫ z, max z 0 ∂(gaussianReal (-Δt) (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal))
      = σ * (Real.exp (-(Δt / σ) ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        - Δt * Phi (-(Δt / σ)) := by
  have hσne : σ ≠ 0 := ne_of_gt hσ
  set a : ℝ := Δt / σ with hadef
  set v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩ with hvdef
  -- Push the Gaussian back to `N(0,1)` along `u ↦ σ u - Δt`.
  have hmap1 : (gaussianReal 0 1).map (fun u : ℝ => σ * u) = gaussianReal 0 v := by
    have h := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) σ
    simp only [mul_zero, mul_one] at h
    exact h
  have hmap2 : (gaussianReal 0 v).map (fun x : ℝ => x - Δt) = gaussianReal (-Δt) v := by
    have h := ProbabilityTheory.gaussianReal_map_sub_const (μ := (0 : ℝ)) (v := v) Δt
    simpa using h
  have hcomp : gaussianReal (-Δt) v = (gaussianReal 0 1).map (fun u : ℝ => σ * u - Δt) := by
    rw [← hmap2, ← hmap1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hcomp, integral_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul]
  -- Outside `u > a` the positive part vanishes.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi a) (fun u hu => ?_)]
  swap
  · have hu' : u ≤ a := le_of_not_gt hu
    have : σ * u - Δt ≤ 0 := by
      rw [hadef, le_div_iff₀ hσ] at hu'
      nlinarith
    rw [max_eq_right this, mul_zero]
  -- On `u > a` the integrand splits into the two half-line Gaussian integrals.
  have hsplit : ∀ u ∈ Set.Ioi a,
      ProbabilityTheory.gaussianPDFReal 0 1 u * max (σ * u - Δt) 0
        = σ * (u * Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))
          - Δt * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
    intro u hu
    have hpos : 0 ≤ σ * u - Δt := by
      have : a < u := hu
      rw [hadef, div_lt_iff₀ hσ] at this
      nlinarith
    rw [max_eq_left hpos, ProbabilityTheory.gaussianPDFReal]
    push_cast
    rw [show (2 : ℝ) * Real.pi * 1 = 2 * Real.pi by ring,
      show -(u - 0) ^ 2 / (2 * 1) = -u ^ 2 / 2 by ring]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  have hi1 : IntegrableOn
      (fun u : ℝ => σ * (u * Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)))
      (Set.Ioi a) :=
    ((integrable_mul_exp_neg_half_sq.div_const _).const_mul σ).integrableOn
  have hi2 : IntegrableOn
      (fun u : ℝ => Δt * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)))
      (Set.Ioi a) :=
    ((integrable_exp_neg_half_sq.div_const _).const_mul Δt).integrableOn
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul, integral_div,
    integral_Ioi_mul_exp_neg_half_sq, integral_Ioi_stdNormalPdf, Phi]

/-- **`prop:app-v47-decision-local` (1), the certificate.**

Expected post-selection regret against the top-`M` contenders is bounded by the sum over
rivals of `σ_Δ,j φ(Δ̃ⱼ/σ_Δ,j) - Δ̃ⱼ Φ(-Δ̃ⱼ/σ_Δ,j)`. Each term decays exponentially in
`Δ̃ⱼ/σ_Δ,j`, and `σ_Δ,j² = B_{i⋆i⋆} + B_{jj} - 2 B_{i⋆j}` *cancels* shared epistemic
covariance — the reason this is sharper than a uniform bound.

`MEDIUM` given `gaussian_posPart_integral` and `max_sup'_le_sum_posPart`. -/
theorem decision_local_regret_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Finset ι) (istar : ι) (hT : (T.erase istar).Nonempty)
    (Utrue : ι → Ω → ℝ) (Δt σΔ : ι → ℝ) (hσ : ∀ j, 0 < σΔ j)
    (hLint : Integrable (fun ω =>
      max 0 ((T.erase istar).sup' hT (fun j => Utrue j ω - Utrue istar ω))) μ)
    (hmaxint : ∀ j ∈ T.erase istar,
      Integrable (fun ω => max (Utrue j ω - Utrue istar ω) 0) μ)
    (hposPart : ∀ j ∈ T.erase istar,
      ∫ ω, max (Utrue j ω - Utrue istar ω) 0 ∂μ
        ≤ σΔ j * (Real.exp (-(Δt j / σΔ j) ^ 2 / 2) / Real.sqrt (2 * Real.pi))
          - Δt j * Phi (-(Δt j / σΔ j))) :
    ∫ ω, max 0 ((T.erase istar).sup' hT (fun j => Utrue j ω - Utrue istar ω)) ∂μ
      ≤ ∑ j ∈ T.erase istar,
          (σΔ j * (Real.exp (-(Δt j / σΔ j) ^ 2 / 2) / Real.sqrt (2 * Real.pi))
            - Δt j * Phi (-(Δt j / σΔ j))) := by
  calc ∫ ω, max 0 ((T.erase istar).sup' hT
        (fun j => Utrue j ω - Utrue istar ω)) ∂μ
      ≤ ∫ ω, ∑ j ∈ T.erase istar, max (Utrue j ω - Utrue istar ω) 0 ∂μ := by
        refine integral_mono hLint (integrable_finsetSum _ hmaxint) fun ω => ?_
        exact max_sup'_le_sum_posPart _ hT _
    _ = ∑ j ∈ T.erase istar, ∫ ω, max (Utrue j ω - Utrue istar ω) 0 ∂μ :=
        integral_finsetSum _ hmaxint
    _ ≤ ∑ j ∈ T.erase istar,
          (σΔ j * (Real.exp (-(Δt j / σΔ j) ^ 2 / 2) / Real.sqrt (2 * Real.pi))
            - Δt j * Phi (-(Δt j / σΔ j))) := Finset.sum_le_sum hposPart

/-- **`prop:app-v47-decision-local` (2), union optimality.**

If each rival `j` beats the incumbent `i⋆` with posterior probability at most `q j`, then
`i⋆` is optimal over all contenders with probability at least `1 - ∑_{j} q j`. This is
the genuine union bound behind the manuscript's
`max{0, 1 - ∑_{j≠i⋆} Φ(-Δ̃ⱼ/σ_Δ,j)}`.

`MEDIUM`: `measure_biUnion_finset_le` plus complement bookkeeping in `ℝ≥0∞`. -/
theorem union_optimality_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Finset ι) (E : ι → Set Ω)
    (hmeas : ∀ j ∈ T, MeasurableSet (E j)) (q : ι → ℝ)
    (hq : ∀ j ∈ T, μ.real (E j) ≤ q j) :
    1 - ∑ j ∈ T, q j ≤ μ.real (⋂ j ∈ T, (E j)ᶜ) := by
  have hU : MeasurableSet (⋃ j ∈ T, E j) := T.measurableSet_biUnion hmeas
  have hcompl : (⋂ j ∈ T, (E j)ᶜ) = (⋃ j ∈ T, E j)ᶜ := by
    ext x; simp
  have h1 : μ.real (⋃ j ∈ T, E j) ≤ ∑ j ∈ T, μ.real (E j) :=
    measureReal_biUnion_finset_le T E
  have h2 : ∑ j ∈ T, μ.real (E j) ≤ ∑ j ∈ T, q j := Finset.sum_le_sum hq
  have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
  rw [hcompl, measureReal_compl hU, huniv]
  linarith

end Poma
