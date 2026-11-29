import Poma.Sampling
import Poma.Mathlib.ProductTV
import Poma.Mathlib.Hoeffding

/-!
# Structure-adaptive proposals and finite-budget certificates

Formalizes:

* `Proposition prop:app-v43-landmark-epistasis` (i) three-landmark recovery of low-rank
  pairwise epistasis, (ii) the aggregate energy and third-difference remainder,
  (iii) the Cauchy–Schwarz/Hoeffding proposal audit.
* `Proposition prop:poma-score-cert` score-sensitive error of capped generation.
* `Theorem thm:poma-postselect-cert` simultaneously audited finite-call generation.
* `Proposition prop:poma-adaptive-tilt` certified adaptive tilt and finite-time MH.

## Scope

The manuscript is explicit that the finite-budget results are *conditional* — they
require global residual-weight envelopes that "cannot be inferred merely from the largest
weight observed in a finite pilot". The encodings below keep those envelopes as
hypotheses, so no statement here asserts a certificate that the manuscript does not
claim.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace Poma

/-! ## Three-landmark recovery of pairwise epistasis -/

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- **`prop:app-v43-landmark-epistasis` (i), the landmark identity.**

With `M_GH = P_G J P_Hᵀ` for distinct-site blocks, the three-landmark product recovers
`S_B = P_B J P_Bᵀ` exactly:
`M_BC M_DC⁻¹ M_DB = P_B J P_Cᵀ (P_D J P_Cᵀ)⁻¹ P_D J P_Bᵀ = P_B J P_Bᵀ`.

`MEDIUM`: `Matrix.mul_inv_rev` on the triple product plus cancellation; the
non-singularity of `J` and of each `P_G` is exactly the manuscript's hypothesis. -/
theorem landmark_recovery (J PB PC PD : Matrix r r ℝ)
    (hJ : IsUnit J.det) (hPB : IsUnit PB.det) (hPC : IsUnit PC.det)
    (hPD : IsUnit PD.det) :
    (PB * J * PCᵀ) * (PD * J * PCᵀ)⁻¹ * (PD * J * PBᵀ) = PB * J * PBᵀ := by
  have hPCtd : IsUnit (PCᵀ).det := by
    simpa using hPC
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [show PCᵀ * ((PCᵀ)⁻¹ * (J⁻¹ * (PD⁻¹ * (PD * (J * PBᵀ)))))
        = J⁻¹ * (PD⁻¹ * (PD * (J * PBᵀ))) from
      Matrix.mul_nonsing_inv_cancel_left PCᵀ _ hPCtd,
    show J * (J⁻¹ * (PD⁻¹ * (PD * (J * PBᵀ)))) = PD⁻¹ * (PD * (J * PBᵀ)) from
      Matrix.mul_nonsing_inv_cancel_left J _ hJ,
    show PD⁻¹ * (PD * (J * PBᵀ)) = J * PBᵀ from
      Matrix.nonsing_inv_mul_cancel_left PD _ hPD]

/-- **`prop:app-v43-landmark-epistasis` (i), exact interaction recovery.**

Every off-site interaction is then recovered by `K_uv = t_u S_B⁻¹ t_vᵀ = z_uᵀ J z_v`,
with landmark coordinates `t_u = (P_B J) z_u`.

NOTE: this requires `J` to be **symmetric** — which the manuscript does state ("symmetric
nonsingular `J`") but which an earlier version of this encoding omitted. Without it the
two sides differ by `J` versus `Jᵀ`.

`MEDIUM`: substitute `S_B = P_B J P_Bᵀ`, expand `(P_B J P_Bᵀ)⁻¹` and cancel. -/
theorem landmark_interaction (J PB : Matrix r r ℝ)
    (hJ : IsUnit J.det) (hJsymm : J.IsSymm) (hPB : IsUnit PB.det) (zu zv : r → ℝ) :
    ((PB * J) *ᵥ zu) ⬝ᵥ ((PB * J * PBᵀ)⁻¹ *ᵥ ((PB * J) *ᵥ zv))
      = zu ⬝ᵥ (J *ᵥ zv) := by
  have hq : ∀ (B A : Matrix r r ℝ) (u v : r → ℝ),
      (B *ᵥ u) ⬝ᵥ (A *ᵥ (B *ᵥ v)) = u ⬝ᵥ ((Bᵀ * A * B) *ᵥ v) := by
    intro B A u v
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hPBtd : IsUnit (PBᵀ).det := by simpa using hPB
  have hM : (PB * J)ᵀ * (PB * J * PBᵀ)⁻¹ * (PB * J) = J := by
    rw [Matrix.transpose_mul, hJsymm.eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [show PBᵀ * ((PBᵀ)⁻¹ * (J⁻¹ * (PB⁻¹ * (PB * J))))
          = J⁻¹ * (PB⁻¹ * (PB * J)) from
        Matrix.mul_nonsing_inv_cancel_left PBᵀ _ hPBtd,
      show PB⁻¹ * (PB * J) = J from Matrix.nonsing_inv_mul_cancel_left PB _ hPB,
      show J * (J⁻¹ * J) = J from Matrix.mul_nonsing_inv_cancel_left J _ hJ]
  rw [hq, hM]

/-- **`prop:app-v43-landmark-epistasis` (ii), why doubles cannot certify `H⁽³⁺⁾`.**

The anchored quadratic model built from the anchor, the single effects
`h_u = F(aᵘ) - F(a)` and the off-site pair effects
`K_uv = F(a^{uv}) - F(aᵘ) - F(aᵛ) + F(a)` reproduces `F` *exactly* at every
double mutant, by construction.

Consequently the third-order remainder `H⁽³⁺⁾` is identically zero on the anchor, all
singles and all doubles, so no set of such queries constrains it — which is exactly the
manuscript's point that a quadratic surrogate may be used as a *proposal* but cannot be
certified from single and double mutants alone. -/
theorem quadratic_exact_on_double {L : ℕ} (F : (Fin L → Bool) → ℝ)
    (a : Fin L → Bool) (i j : Fin L) :
    F a + (F (Function.update a i true) - F a)
        + (F (Function.update a j true) - F a)
        + (F (Function.update (Function.update a i true) j true)
            - F (Function.update a i true) - F (Function.update a j true) + F a)
      = F (Function.update (Function.update a i true) j true) := by
  ring

/-- The same statement for a single mutant: the quadratic model is exact there too. -/
theorem quadratic_exact_on_single {L : ℕ} (F : (Fin L → Bool) → ℝ)
    (a : Fin L → Bool) (i : Fin L) :
    F a + (F (Function.update a i true) - F a) = F (Function.update a i true) := by
  ring

/-- **`prop:app-v43-landmark-epistasis` (iii), the Cauchy–Schwarz step.**

`2 TV(Π, Q) = E_Q|W/μ - 1| ≤ √(E_Q[W²]/μ² - 1)`.

This is the honest core of the proposal audit: it bounds total variation by a
*chi-square* quantity. The accompanying Hoeffding confidence step is stated separately
(`proposal_audit_confidence`) because it is what requires the global envelope `W ≤ B`
that the manuscript insists cannot come from a pilot maximum. -/
theorem tv_le_chiSquare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : Ω → ℝ) (m : ℝ)
    (hW : ∀ ω, 0 ≤ W ω) (hm : 0 < m) (hmean : ∫ ω, W ω ∂μ = m)
    (hWLp : MemLp W 2 μ) :
    ∫ ω, |W ω / m - 1| ∂μ
      ≤ Real.sqrt ((∫ ω, (W ω) ^ 2 ∂μ) / m ^ 2 - 1) := by
  have hm' : m ≠ 0 := ne_of_gt hm
  have hWmLp : MemLp (fun ω => W ω / m) 2 μ := by
    refine (memLp_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).mp
      (hWLp.const_mul m⁻¹)
    show m⁻¹ * W ω = W ω / m
    ring
  have hYLp : MemLp (fun ω => W ω / m - 1) 2 μ := hWmLp.sub (memLp_const 1)
  have hYint : Integrable (fun ω => W ω / m - 1) μ := hYLp.integrable (by norm_num)
  have hY2 : Integrable (fun ω => (W ω / m - 1) ^ 2) μ := hYLp.integrable_sq
  have hmeanWm : ∫ ω, W ω / m ∂μ = 1 := by
    rw [integral_div, hmean]; field_simp
  have hmeanY : ∫ ω, (W ω / m - 1) ∂μ = 0 := by
    rw [integral_sub (hWmLp.integrable (by norm_num)) (integrable_const 1), hmeanWm,
      integral_const]
    simp
  -- second moment of `W/m` in terms of that of `W`
  have hq : ∫ ω, (W ω / m) ^ 2 ∂μ = (∫ ω, (W ω) ^ 2 ∂μ) / m ^ 2 := by
    have hpt : ∀ ω, (W ω / m) ^ 2 = (m ^ 2)⁻¹ * (W ω) ^ 2 := fun ω => by
      field_simp
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    field_simp
  have hWmsq : μ[(fun ω => W ω / m) ^ 2] = ∫ ω, (W ω / m) ^ 2 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Pi.pow_apply]
  have hYsq : μ[(fun ω => W ω / m - 1) ^ 2] = ∫ ω, (W ω / m - 1) ^ 2 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [Pi.pow_apply]
  have hvarWm : variance (fun ω => W ω / m) μ
      = (∫ ω, (W ω) ^ 2 ∂μ) / m ^ 2 - 1 := by
    rw [variance_eq_sub hWmLp, hWmsq, hq, hmeanWm]; ring
  have hvarY : variance (fun ω => W ω / m - 1) μ
      = (∫ ω, (W ω) ^ 2 ∂μ) / m ^ 2 - 1 := by
    rw [variance_sub_const hWmLp.aestronglyMeasurable 1]; exact hvarWm
  have hsqY : ∫ ω, (W ω / m - 1) ^ 2 ∂μ
      = (∫ ω, (W ω) ^ 2 ∂μ) / m ^ 2 - 1 := by
    have h := variance_eq_sub hYLp
    rw [hYsq, hmeanY, hvarY] at h
    nlinarith [h]
  have hCS := integral_abs_le_sqrt_integral_sq μ (fun ω => W ω / m - 1) hYint hY2
  rw [hsqY] at hCS
  exact hCS

/-- **`prop:app-v43-landmark-epistasis` (iii), the confidence step.**

Given a *justified global* envelope `0 ≤ W ≤ B`, one-sided Hoeffding bounds on `W` and
`W²` with a union bound give the stated `(1-α)` certificate with
`h_n = √(log(4/α)/(2n))`.

Proved from `Poma.measureReal_abs_mean_sub_ge_le` (the two-sided empirical-mean Hoeffding
inequality built in `Poma/Mathlib/Hoeffding.lean`, which Mathlib lacks). At the stated
radius the exponent is exactly `-log(4/α)`, so the two-sided bound is `α/2`, leaving the
factor-of-two slack the manuscript spends on the union bound over `W` and `W²`.

NOTE the hypothesis `hEnv`: the bound is assumed to hold *everywhere*, not merely on the
pilot sample. This is the manuscript's own caveat, kept visible. -/
theorem proposal_audit_confidence {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    [IsProbabilityMeasure M] (W : Ω → ℝ) (B α : ℝ) (n : ℕ)
    (hB : 0 < B) (hα : 0 < α) (hα1 : α < 1) (hn : 0 < n)
    (hmeas : Measurable W)
    (hEnv : ∀ ω, W ω ∈ Set.Icc (0 : ℝ) B) :
    1 - α ≤
      (Measure.pi fun _ : Fin n => M).real
        {u : Fin n → Ω |
          |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M|
            ≤ B * Real.sqrt (Real.log (4 / α) / (2 * n))} := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log (4 / α) :=
    Real.log_pos (by rw [lt_div_iff₀ hα]; linarith)
  have harg : 0 < Real.log (4 / α) / (2 * n) := by positivity
  set t : ℝ := B * Real.sqrt (Real.log (4 / α) / (2 * n)) with htdef
  have ht : 0 < t := mul_pos hB (Real.sqrt_pos.mpr harg)
  -- At this radius, Hoeffding's exponent is exactly `-log(4/α)`.
  have hexpval : Real.exp (-(2 * (n : ℝ) * t ^ 2) / (B - 0) ^ 2) = α / 4 := by
    have hsq : t ^ 2 = B ^ 2 * (Real.log (4 / α) / (2 * n)) := by
      rw [htdef, mul_pow, Real.sq_sqrt harg.le]
    have hBne : B ≠ 0 := ne_of_gt hB
    have hrw : -(2 * (n : ℝ) * t ^ 2) / (B - 0) ^ 2 = -Real.log (4 / α) := by
      rw [hsq]
      field_simp
      ring
    rw [hrw, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hH := measureReal_abs_mean_sub_ge_le M W 0 B n hn hB hmeas hEnv ht
  rw [hexpval] at hH
  -- Measurability of the deviation event.
  have hDmeas : Measurable
      fun u : Fin n → Ω => |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M| :=
    ((measurable_const.mul
      (Finset.measurable_sum _ fun j _ => hmeas.comp (measurable_pi_apply j))).sub
      measurable_const).abs
  have hS : MeasurableSet
      {u : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M|} :=
    measurableSet_le measurable_const hDmeas
  -- The complement of the deviation event sits inside the certificate event.
  have hsub : {u : Fin n → Ω | t ≤ |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M|}ᶜ
      ⊆ {u : Fin n → Ω | |(n : ℝ)⁻¹ * ∑ j, W (u j) - ∫ ω, W ω ∂M| ≤ t} := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hu
    exact le_of_lt hu
  have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin n => M) hsub
    (measure_ne_top _ _)
  rw [measureReal_compl hS] at hmono
  have huniv : (Measure.pi fun _ : Fin n => M).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv] at hmono
  linarith

/-! ## Capped generation: score-level stability -/

/-- **`prop:poma-score-cert`, the mixture decomposition at the level of CDFs.**

If `μ = (1-η) μ_C + η μ_E` then `W₁(μ, μ_C) = η W₁(μ_E, μ_C)`: the cap-loss fraction
factors out exactly. -/
theorem w1_mixture (η : ℝ) (hη : 0 ≤ η) (FC FE : ℝ → ℝ) :
    W1cdf (fun t => (1 - η) * FC t + η * FE t) FC = η * W1cdf FE FC := by
  unfold W1cdf
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show (1 - η) * FC t + η * FE t - FC t = η * (FE t - FC t) by ring, abs_mul,
      abs_of_nonneg hη]

/-- The scalar step behind the expected-maximum bound: `|aⁿ - bⁿ| ≤ n |a - b|` on `[0,1]`.

`MEDIUM`: induction on `n` with `a, b ∈ [0,1]`. -/
theorem abs_pow_sub_pow_le_of_mem_Icc (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * |a - b| := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  induction n with
  | zero => simp
  | succ m ih =>
      have han : a ^ m ≤ 1 := pow_le_one₀ ha0 ha1
      have han0 : (0 : ℝ) ≤ a ^ m := pow_nonneg ha0 m
      have key : a ^ (m + 1) - b ^ (m + 1)
          = a ^ m * (a - b) + b * (a ^ m - b ^ m) := by ring
      have h1 : a ^ m * |a - b| ≤ 1 * |a - b| :=
        mul_le_mul_of_nonneg_right han (abs_nonneg _)
      have h2 : b * |a ^ m - b ^ m| ≤ 1 * ((m : ℝ) * |a - b|) := by
        calc b * |a ^ m - b ^ m| ≤ 1 * |a ^ m - b ^ m| :=
              mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
          _ = |a ^ m - b ^ m| := one_mul _
          _ ≤ (m : ℝ) * |a - b| := ih
          _ = 1 * ((m : ℝ) * |a - b|) := (one_mul _).symm
      calc |a ^ (m + 1) - b ^ (m + 1)|
          = |a ^ m * (a - b) + b * (a ^ m - b ^ m)| := by rw [key]
        _ ≤ |a ^ m * (a - b)| + |b * (a ^ m - b ^ m)| := abs_add_le _ _
        _ = a ^ m * |a - b| + b * |a ^ m - b ^ m| := by
              rw [abs_mul, abs_mul, abs_of_nonneg han0, abs_of_nonneg hb0]
        _ ≤ ((m : ℝ) + 1) * |a - b| := by linarith
        _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- **`prop:poma-score-cert`, the expected-maximum bound.**

`|E_{P^n} maxᵢ r(Zᵢ) - E_{P_C^n} maxᵢ r(Zᵢ)| ≤ n W₁(μ, μ_C) ≤ n η`,
using `E maxᵢ≤n r = ∫₀¹ (1 - Fⁿ)` for i.i.d. draws and the scalar step above.

`MEDIUM-HARD`: needs the i.i.d. maximum CDF `F^n` and the layer-cake representation.

NOTE: as the manuscript states, this is a bound on a *model-defined* score and does not
transfer to physical assay utility without separate calibration. -/
theorem expectedMax_diff_le (n : ℕ) (F G : ℝ → ℝ)
    (hF : ∀ t, F t ∈ Set.Icc (0 : ℝ) 1) (hG : ∀ t, G t ∈ Set.Icc (0 : ℝ) 1)
    (hFi : IntervalIntegrable (fun t => F t ^ n) MeasureTheory.volume 0 1)
    (hGi : IntervalIntegrable (fun t => G t ^ n) MeasureTheory.volume 0 1)
    (hdi : IntervalIntegrable (fun t => |F t - G t|) MeasureTheory.volume 0 1) :
    |(∫ t in (0 : ℝ)..1, (1 - F t ^ n)) - (∫ t in (0 : ℝ)..1, (1 - G t ^ n))|
      ≤ n * W1cdf F G := by
  have h1 : (∫ t in (0 : ℝ)..1, (1 - F t ^ n)) - (∫ t in (0 : ℝ)..1, (1 - G t ^ n))
      = ∫ t in (0 : ℝ)..1, (G t ^ n - F t ^ n) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_const.sub hFi)
      (intervalIntegrable_const.sub hGi)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show (1 - F t ^ n) - (1 - G t ^ n) = G t ^ n - F t ^ n
    ring
  rw [h1]
  have h2 : |∫ t in (0 : ℝ)..1, (G t ^ n - F t ^ n)|
      ≤ ∫ t in (0 : ℝ)..1, |G t ^ n - F t ^ n| :=
    intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have h3 : ∫ t in (0 : ℝ)..1, |G t ^ n - F t ^ n|
      ≤ ∫ t in (0 : ℝ)..1, ((n : ℝ) * |F t - G t|) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hGi.sub hFi).abs
      (hdi.const_mul _) fun t _ => ?_
    have h := abs_pow_sub_pow_le_of_mem_Icc (G t) (F t) (hG t) (hF t) n
    rwa [abs_sub_comm (G t) (F t)] at h
  have h4 : ∫ t in (0 : ℝ)..1, ((n : ℝ) * |F t - G t|) = n * W1cdf F G := by
    rw [W1cdf, intervalIntegral.integral_const_mul]
  linarith

/-! ## Post-selection-valid finite-call generation -/

/-- **`thm:poma-postselect-cert`, the cap-loss and acceptance arithmetic.**

On the common confidence event, `η_ĵ ≤ A_U/Z_L` and the capped acceptance probability
satisfies `p_ĵ = (Z - A)/C₀ ≥ (Z_L - A_U)/C₀ =: p_L`, provided the numerator is positive.
This part is pure arithmetic and is where the *simultaneous* (over all `J` proposals)
nature of the audit is used: the index `ĵ` may depend on all pilots. -/
theorem capped_acceptance_lower_bound (Z A ZL AU C0 : ℝ)
    (hC0 : 0 < C0) (hZ : ZL ≤ Z) (hA : A ≤ AU) :
    (ZL - AU) / C0 ≤ (Z - A) / C0 := by
  gcongr

/-- **`thm:poma-postselect-cert`, the coupling term.**

Coupling `n` i.i.d. draws from the capped law `P_C` to `n` i.i.d. draws from the target
`P` costs at most `1 - (1 - η)ⁿ` in total variation, where `η` is the cap-loss fraction
of the exact excess-mass decomposition `P = (1-η) P_C + η P_E`.

Proved from `Poma.tv_pi_le` (`Poma/Mathlib/ProductTV.lean`), which obtains the bound
*without* constructing a coupling: the **affinity** `1 - ‖·‖_TV = ∫ min(1, dμ/dν) dν` is
supermultiplicative over products, because `∏ᵢ min(1,rᵢ) ≤ min(1, ∏ᵢ rᵢ)` pointwise, and
the product density of an i.i.d. product is the product of the densities. Subadditivity of
total variation would only give the weaker `n η̄`.

`P_C ≪ P` is assumed; it holds for the capped law, which is `P` restricted and
renormalized on the acceptance region. -/
theorem capped_coupling_tv {Ω : Type*} [MeasurableSpace Ω]
    (P PC : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure PC]
    (hac : PC ≪ P)
    (n : ℕ) (ηbar : ℝ) (hη : ηbar ∈ Set.Icc (0 : ℝ) 1)
    (hmix : tv PC P ≤ ηbar) :
    tv (Measure.pi fun _ : Fin n => PC) (Measure.pi fun _ : Fin n => P)
      ≤ 1 - (1 - ηbar) ^ n := by
  refine (tv_pi_le PC P hac n).trans ?_
  have h1 : (0 : ℝ) ≤ 1 - ηbar := by linarith [hη.2]
  have h2 : (1 : ℝ) - ηbar ≤ 1 - tv PC P := by linarith
  have := pow_le_pow_left₀ h1 h2 n
  linarith

/-- **`thm:poma-postselect-cert`, the Chernoff term.**

If `K p_L ≥ 2n`, the probability that fewer than `n` of `K` independent capped-rejection
attempts are accepted is at most `exp(-K p_L / 8)`.

Proved by the multiplicative Chernoff argument at the *explicit* tilt `t = -log 2`, which
avoids the usual variational optimization: for a `{0,1}` variable
`exp(-log 2 · x) = 1 - x/2` exactly, so each factor of the MGF is `1 - pⱼ/2 ≤ e^{-p_L/2}`.
Mathlib's `measure_le_le_exp_mul_mgf` and `iIndepFun.mgf_sum` then give
`exp(n log 2 - K p_L/2)`, and `2n ≤ K p_L` together with `log 2 ≤ 3/4`
(`Real.log_two_lt_d9`) brings this below `exp(-K p_L/8)`. Hoeffding's inequality would
only give the weaker `exp(-K p_L²/2)`. -/
theorem chernoff_insufficient_accepts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n K : ℕ) (pL : ℝ) (X : Fin K → Ω → ℝ)
    (hpL : 0 < pL) (hpL1 : pL ≤ 1) (hbudget : 2 * (n : ℝ) ≤ (K : ℝ) * pL)
    (hBern : ∀ j ω, X j ω = 0 ∨ X j ω = 1)
    (hmeasX : ∀ j, Measurable (X j))
    (hmean : ∀ j, pL ≤ ∫ ω, X j ω ∂μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | ∑ j, X j ω < (n : ℝ)} ≤ Real.exp (-(K : ℝ) * pL / 8) := by
  set t : ℝ := -Real.log 2 with htdef
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : t ≤ 0 := by rw [htdef]; linarith
  -- On `{0,1}`, the tilt at `-log 2` is exactly affine.
  have hpt : ∀ j ω, Real.exp (t * X j ω) = 1 - X j ω / 2 := by
    intro j ω
    rcases hBern j ω with h | h
    · rw [h]; simp
    · rw [h, htdef, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
  have hXbd : ∀ j ω, ‖X j ω‖ ≤ 1 := by
    intro j ω
    rcases hBern j ω with h | h <;> simp [h]
  have hXint : ∀ j, Integrable (X j) μ := fun j =>
    Integrable.of_bound (hmeasX j).aestronglyMeasurable 1 (.of_forall (hXbd j))
  -- The MGF of each factor.
  have hmgfj : ∀ j, mgf (X j) μ t = 1 - (∫ ω, X j ω ∂μ) / 2 := by
    intro j
    rw [mgf, integral_congr_ae (.of_forall (hpt j)),
      integral_sub (integrable_const 1) ((hXint j).div_const 2), integral_div]
    simp
  have hmgfle : ∀ j, mgf (X j) μ t ≤ Real.exp (-pL / 2) := by
    intro j
    rw [hmgfj j]
    have h1 : 1 - (∫ ω, X j ω ∂μ) / 2 ≤ 1 - pL / 2 := by linarith [hmean j]
    have h2 : 1 - pL / 2 ≤ Real.exp (-pL / 2) := by
      have := Real.add_one_le_exp (-pL / 2)
      linarith
    linarith
  have hmgfnn : ∀ j, 0 ≤ mgf (X j) μ t := fun j => mgf_nonneg
  have hprod : ∏ j, mgf (X j) μ t ≤ Real.exp (-(K : ℝ) * pL / 2) := by
    calc ∏ j, mgf (X j) μ t ≤ ∏ _j : Fin K, Real.exp (-pL / 2) := by
          exact Finset.prod_le_prod₀ (fun j _ => hmgfnn j) (fun j _ => hmgfle j)
      _ = Real.exp (-pL / 2) ^ K := by rw [Finset.prod_const]; simp
      _ = Real.exp (-(K : ℝ) * pL / 2) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  have hsumeq : mgf (∑ j, X j) μ t = ∏ j, mgf (X j) μ t :=
    hindep.mgf_sum hmeasX Finset.univ
  -- The tilted integrand is bounded by `1`, hence integrable.
  have hSmeas : Measurable fun ω => (∑ j, X j) ω := by
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun j _ => hmeasX j
  have hSnn : ∀ ω, 0 ≤ (∑ j, X j) ω := by
    intro ω
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => by
      rcases hBern j ω with h | h <;> simp [h]
  have hintsum : Integrable (fun ω => Real.exp (t * (∑ j, X j) ω)) μ := by
    refine Integrable.of_bound ((hSmeas.const_mul t).exp).aestronglyMeasurable 1
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show (1 : ℝ) = Real.exp 0 from (Real.exp_zero).symm]
    exact Real.exp_le_exp.mpr (by nlinarith [hSnn ω])
  have hch := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := μ) (X := ∑ j, X j)
    (t := t) ((n : ℝ)) ht0 hintsum
  have hmono : μ.real {ω | ∑ j, X j ω < (n : ℝ)}
      ≤ μ.real {ω | (∑ j, X j) ω ≤ (n : ℝ)} := by
    refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
    simp only [Set.mem_setOf_eq, Finset.sum_apply] at hω ⊢
    exact le_of_lt hω
  have hfin : Real.exp (-t * (n : ℝ)) * mgf (∑ j, X j) μ t
      ≤ Real.exp (-(K : ℝ) * pL / 8) := by
    rw [hsumeq]
    refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hl : Real.log 2 ≤ 3 / 4 := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    have hn : (n : ℝ) ≤ (K : ℝ) * pL / 2 := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [htdef]
    nlinarith [hl, hn, hn0, hlog2pos]
  linarith

/-- **`thm:poma-postselect-cert`, the TV bound, assembled.**

`‖L(output ∣ pilot) - P^n‖_TV ≤ min{1, 1 - (1-η̄)ⁿ + exp(-K p_L/8)}`, combining the
coupling term with the declared-failure branch. Total variation of probability measures
is at most `1`, which supplies the `min`.

`MEDIUM` given the two terms; the content is in `capped_coupling_tv` and
`chernoff_insufficient_accepts`. -/
theorem postselect_tv_bound {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P PC : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure PC]
    (output : Measure (Fin n → Ω)) [IsProbabilityMeasure output]
    (ηbar pL pfail : ℝ)
    (hη : ηbar ∈ Set.Icc (0 : ℝ) 1) (hpL : 0 < pL)
    (hbudget : 2 * (n : ℝ) ≤ (K : ℝ) * pL)
    (hcouple : tv (Measure.pi fun _ : Fin n => PC) (Measure.pi fun _ : Fin n => P)
      ≤ 1 - (1 - ηbar) ^ n)
    (hfail : pfail ≤ Real.exp (-(K : ℝ) * pL / 8))
    (hsplit : tv output (Measure.pi fun _ : Fin n => P)
      ≤ tv (Measure.pi fun _ : Fin n => PC) (Measure.pi fun _ : Fin n => P) + pfail) :
    tv output (Measure.pi fun _ : Fin n => P)
      ≤ min 1 (1 - (1 - ηbar) ^ n + Real.exp (-(K : ℝ) * pL / 8)) := by
  refine le_min (tv_le_one _ _) ?_
  linarith

/-! ## Adaptive tilting and finite-time corrected MH -/

/-- **`prop:poma-adaptive-tilt`, the convexity step.**

The partition-of-unity interpolation bound
`W^γ e^{-c_γ θᵀT(x)} ≤ ∑_v W^γ h_{s,v}(T(x)) e^{-c_γ θᵀ v}`
is Jensen's inequality for the convex function `t ↦ e^{-c_γ θᵀ t}` against the weights
`h_{s,v}`. This is what makes the audit valid *simultaneously* over the whole admissible
family, hence permits data-dependent selection of `(a, θ)`.

`MEDIUM`: `inner_le_nnorm`-free; it is `ConvexOn.inner_smul_le_norm_mul_norm`-style
Jensen, available as `ConvexOn.sum_le` / `inner_le_weight_mul_Lp_of_norm_le`. -/
theorem tilt_jensen_bound {V : Type*} [Fintype V] (c θv : V → ℝ) (wts : V → ℝ)
    (hw : ∀ v, 0 ≤ wts v) (hsum : ∑ v, wts v = 1) :
    Real.exp (-∑ v, wts v * θv v) ≤ ∑ v, wts v * Real.exp (-θv v) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := wts)
    (p := fun v => -θv v) (fun v _ => hw v) (by simpa using hsum)
    (fun v _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  calc Real.exp (-∑ v, wts v * θv v)
      = Real.exp (∑ v, wts v * -θv v) := by
        congr 1
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ v, wts v * Real.exp (-θv v) := h

/-- **`prop:poma-adaptive-tilt`, the Markov step.**

`E_Q[R 1_{R>b}] ≤ C/b^{γ-1}` whenever `E_Q[R^γ] ≤ C` and `γ > 1`; equivalently
`E_Q[min(R,b)] ≥ 1 - C/b^{γ-1}`. This is the truncation estimate that converts a
`γ`-moment certificate into the independence-MH minorization constant.

`MEDIUM`: Markov's inequality applied to `R^γ`. -/
theorem truncated_moment_bound {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (R : Ω → ℝ) (γ C b : ℝ)
    (hγ : 1 < γ) (hb : 0 < b) (hR : ∀ ω, 0 ≤ R ω) (hmeas : Measurable R)
    (hmom : ∫ ω, (R ω) ^ γ ∂Q ≤ C)
    (hint : Integrable R Q) (hintγ : Integrable (fun ω => (R ω) ^ γ) Q) :
    ∫ ω, Set.indicator {ω | b < R ω} R ω ∂Q ≤ C / b ^ (γ - 1) := by
  have hmsA : MeasurableSet {ω | b < R ω} := measurableSet_lt measurable_const hmeas
  have hbp : (0 : ℝ) < b ^ (γ - 1) := Real.rpow_pos_of_pos hb _
  have hpt : ∀ ω, Set.indicator {ω | b < R ω} R ω ≤ (R ω) ^ γ / b ^ (γ - 1) := by
    intro ω
    by_cases h : b < R ω
    · have hmem : ω ∈ {ω | b < R ω} := h
      have hRpos : 0 < R ω := lt_trans hb h
      rw [Set.indicator_of_mem hmem, le_div_iff₀ hbp]
      have h1 : b ^ (γ - 1) ≤ (R ω) ^ (γ - 1) :=
        Real.rpow_le_rpow hb.le h.le (by linarith)
      have h2 := Real.rpow_add hRpos 1 (γ - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (γ - 1) = γ by ring] at h2
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 hRpos.le
    · have hnm : ω ∉ {ω | b < R ω} := h
      rw [Set.indicator_of_notMem hnm]
      have hnn : (0 : ℝ) ≤ (R ω) ^ γ := Real.rpow_nonneg (hR ω) _
      positivity
  calc ∫ ω, Set.indicator {ω | b < R ω} R ω ∂Q
      ≤ ∫ ω, (R ω) ^ γ / b ^ (γ - 1) ∂Q :=
        integral_mono (hint.indicator hmsA) (hintγ.div_const _) hpt
    _ = (∫ ω, (R ω) ^ γ ∂Q) / b ^ (γ - 1) := integral_div _ _
    _ ≤ C / b ^ (γ - 1) := by gcongr

/-- **`prop:poma-adaptive-tilt`, the finite-time TV bound.**

With `b ≥ max{1, (2C/ε)^{1/(γ-1)}}` and `t ≥ b/(1-ε/2) · log(2/ε)`, the independence-MH
chain satisfies `‖Q Kᵗ - P‖_TV ≤ (1 - (1 - C/b^{γ-1})/b)ᵗ + C/b^{γ-1} ≤ ε` on the audit
event, and `≤ ε + δ` unconditionally with the declared fallback.

What is proved here is that the manuscript's **declared constants actually deliver `ε`** —
the budget calculation, which is where an error would hide. The coupling inequality that
*produces* the geometric rate `(1 - (1 - C/b^{γ-1})/b)ᵗ` from the independence-MH kernel is
the part Mathlib cannot support (no Markov-chain mixing theory), and it is the hypothesis
shape here rather than the conclusion.

The two halves split exactly: `b ≥ (2C/ε)^{1/(γ-1)}` forces the tail term
`C/b^{γ-1} ≤ ε/2`, and `t ≥ b log(2/ε)/(1-ε/2)` forces `(1-λ)ᵗ ≤ e^{-λt} ≤ ε/2` with
`λ = (1 - C/b^{γ-1})/b`, because `λt ≥ ((1-κ)/(1-ε/2)) log(2/ε) ≥ log(2/ε)`.

NOTE: `C ≥ 0` is required and is automatic in context (`C` bounds `∫ Rᵞ`); without it the
`rpow` in `hb` would have a negative base. The conclusion concerns the *model* target `P`,
not physical assay truth, and the `ε + δ` form keeps the audit-failure branch explicit —
both as the manuscript requires. -/
theorem adaptive_tilt_mixing (γ C b t ε δ : ℝ)
    (hγ : 1 < γ) (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 ≤ δ)
    (hb : b ≥ max 1 ((2 * C / ε) ^ (1 / (γ - 1))))
    (ht : t ≥ b / (1 - ε / 2) * Real.log (2 / ε)) :
    (1 - (1 - C / b ^ (γ - 1)) / b) ^ t + C / b ^ (γ - 1) ≤ ε := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hb1 : (1 : ℝ) ≤ b := le_trans (le_max_left _ _) hb
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb1
  have hbpow : (0 : ℝ) < b ^ (γ - 1) := Real.rpow_pos_of_pos hb0 _
  have heps2 : (0 : ℝ) < 1 - ε / 2 := by linarith
  have hlogpos : 0 < Real.log (2 / ε) :=
    Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  -- The envelope hypothesis caps the tail term at `ε/2`.
  have hraise : 2 * C / ε ≤ b ^ (γ - 1) := by
    have h2 : ((2 * C / ε) ^ (1 / (γ - 1))) ≤ b := le_trans (le_max_right _ _) hb
    have hnn : (0 : ℝ) ≤ 2 * C / ε := by positivity
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h2 hγ1.le
    rwa [← Real.rpow_mul hnn, one_div, inv_mul_cancel₀ (ne_of_gt hγ1),
      Real.rpow_one] at h3
  set κ : ℝ := C / b ^ (γ - 1) with hκdef
  have hκ0 : 0 ≤ κ := div_nonneg hC hbpow.le
  have hκhalf : κ ≤ ε / 2 := by
    rw [hκdef, div_le_div_iff₀ hbpow (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ hε] at hraise
    linarith
  set lam : ℝ := (1 - κ) / b with hlamdef
  have hlam0 : 0 < lam := div_pos (by linarith) hb0
  have hlam1 : lam ≤ 1 := by rw [hlamdef, div_le_one hb0]; linarith
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  -- The budget hypothesis makes the geometric term at most `ε/2`.
  have hlamt : Real.log (2 / ε) ≤ lam * t := by
    have hmono : lam * (b / (1 - ε / 2) * Real.log (2 / ε)) ≤ lam * t :=
      mul_le_mul_of_nonneg_left ht hlam0.le
    have heq : lam * (b / (1 - ε / 2) * Real.log (2 / ε))
        = ((1 - κ) / (1 - ε / 2)) * Real.log (2 / ε) := by
      rw [hlamdef]
      field_simp
    rw [heq] at hmono
    have hfrac : (1 : ℝ) ≤ (1 - κ) / (1 - ε / 2) := by
      rw [le_div_iff₀ heps2]; linarith
    nlinarith [hmono, hfrac, hlogpos]
  have hstep : (1 - lam) ^ t ≤ ε / 2 := by
    have h1 : 1 - lam ≤ Real.exp (-lam) := by
      have := Real.add_one_le_exp (-lam)
      linarith
    have h2 : (1 - lam) ^ t ≤ Real.exp (-lam) ^ t :=
      Real.rpow_le_rpow (by linarith) h1 ht0
    rw [← Real.exp_mul] at h2
    refine h2.trans ?_
    calc Real.exp (-lam * t) ≤ Real.exp (-Real.log (2 / ε)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ε / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

end Poma
