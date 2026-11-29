import Poma.Basic

/-!
# Total variation between product measures

Mathlib has no coupling API and nothing about total variation of product measures. This
file supplies the three missing pieces and the resulting bound.

* `lintegral_pi_prod` — `∫⁻ x, ∏ᵢ gᵢ(xᵢ) ∂(Measure.pi μ) = ∏ᵢ ∫⁻ gᵢ dμ`, by induction on
  `n` through `measurePreserving_piFinSuccAbove` and `lintegral_prod_mul`.
* `pi_withDensity` — `⊗ᵢ (μ.withDensity f) = (⊗ᵢ μ).withDensity (x ↦ ∏ᵢ f(xᵢ))`, i.e. the
  density of an i.i.d. product is the product of the densities.
* `tv_eq_one_sub_integral_min` — the **affinity form of total variation**,
  `1 - ‖μ - ν‖_TV = ∫ min(1, dμ/dν) dν`.

The affinity is what makes the product bound work without constructing a coupling: it is
*supermultiplicative* over products, because `∏ᵢ min(1, rᵢ) ≤ min(1, ∏ᵢ rᵢ)` pointwise.
`tv_pi_le` concludes

`‖⊗ⁿμ - ⊗ⁿν‖_TV ≤ 1 - (1 - ‖μ - ν‖_TV)ⁿ`,

which is strictly sharper than the `n ‖μ - ν‖_TV` that subadditivity gives.
-/

set_option maxHeartbeats 1000000

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Poma

variable {α : Type*} [MeasurableSpace α]

/-! ## Products under a product measure -/

/-- **The `lintegral` of a product factorizes over a product measure.** -/
theorem lintegral_pi_prod (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (g : Fin n → α → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin n → α, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin n => μ)
        = ∏ i, ∫⁻ y, g i y ∂μ := by
  intro n
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
      intro g hg
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
      set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0 with hedef
      set f : α × (Fin n → α) → ℝ≥0∞ :=
        fun z => g 0 z.1 * ∏ j : Fin n, g j.succ (z.2 j) with hfdef
      have hgsnd : ∀ j : Fin n,
          Measurable fun z : α × (Fin n → α) => g j.succ (z.2 j) :=
        fun j => (hg j.succ).comp ((measurable_pi_apply j).comp measurable_snd)
      have hfmeas : Measurable f := by
        rw [hfdef]
        exact ((hg 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ => hgsnd j)
      have hcomp : ∀ x : Fin (n + 1) → α, f (e x) = ∏ i, g i (x i) := by
        intro x
        rw [hfdef, hedef]
        show g 0 (x 0) * ∏ j : Fin n, g j.succ (x ((0 : Fin (n + 1)).succAbove j))
          = ∏ i, g i (x i)
        rw [Fin.prod_univ_succ, Fin.succAbove_zero]
      calc ∫⁻ x : Fin (n + 1) → α, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin (n + 1) => μ)
          = ∫⁻ x : Fin (n + 1) → α, f (e x) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
            simp_rw [hcomp]
        _ = ∫⁻ z, f z ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
            hmp.lintegral_comp hfmeas
        _ = (∫⁻ y, g 0 y ∂μ)
              * ∫⁻ z : Fin n → α, (∏ j, g j.succ (z j))
                  ∂(Measure.pi fun _ : Fin n => μ) := by
            rw [hfdef]
            exact lintegral_prod_mul (hg 0).aemeasurable
              (Finset.measurable_prod _ fun (j : Fin n) _ =>
                (hg j.succ).comp (measurable_pi_apply j)).aemeasurable
        _ = (∫⁻ y, g 0 y ∂μ) * ∏ j : Fin n, ∫⁻ y, g j.succ y ∂μ := by
            rw [ih (fun j => g j.succ) fun j => hg j.succ]
        _ = ∏ i, ∫⁻ y, g i y ∂μ :=
            (Fin.prod_univ_succ fun i => ∫⁻ y, g i y ∂μ).symm

/-- **The density of an i.i.d. product is the product of the densities.** -/
theorem pi_withDensity (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    (f : α → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] :
    (Measure.pi fun _ : Fin n => μ.withDensity f)
      = (Measure.pi fun _ : Fin n => μ).withDensity (fun x => ∏ i, f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hind : ∀ x : Fin n → α,
      Set.indicator (Set.univ.pi s) (fun x => ∏ i, f (x i)) x
        = ∏ i, Set.indicator (s i) f (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine (Finset.prod_congr rfl fun i _ => ?_).symm
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      push_neg at hx
      obtain ⟨i, hi⟩ := hx
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      rw [Set.indicator_of_notMem hi]
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox, lintegral_congr hind,
    lintegral_pi_prod μ n (fun i => Set.indicator (s i) f) fun i => hf.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

/-! ## Affinity form of total variation -/

/-- **`1 - ‖μ - ν‖_TV = ∫ min(1, dμ/dν) dν`.**

The integral on the right is the *affinity* (or overlap) of the two laws. In the
manuscript's `[0,1]` normalization this is exactly `1 - tv`. -/
theorem tv_eq_one_sub_integral_min {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    tv μ ν = 1 - ∫ x, min 1 (μ.rnDeriv ν x).toReal ∂ν := by
  set ρ : Ω → ℝ := fun x => (μ.rnDeriv ν x).toReal with hρdef
  have hρint : Integrable ρ ν := Measure.integrable_toReal_rnDeriv
  have hρ1 : ∫ x, ρ x ∂ν = 1 := by
    rw [hρdef, Measure.integral_toReal_rnDeriv hμν]
    simp [Measure.real]
  have habs : Integrable (fun x => |1 - ρ x|) ν := ((integrable_const 1).sub hρint).abs
  have htv : tvDist μ ν = ∫ x, |1 - ρ x| ∂ν :=
    tvDist_eq_integral_abs_rnDeriv_of_ac hμν
  have hmin : ∀ x, min 1 (ρ x) = (1 + ρ x - |1 - ρ x|) / 2 := by
    intro x
    rcases le_total (ρ x) 1 with h | h
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  have hsplit : ∫ x, (1 + ρ x - |1 - ρ x|) / 2 ∂ν
      = (1 + 1 - ∫ x, |1 - ρ x| ∂ν) / 2 := by
    have h1 : Integrable (fun x => 1 + ρ x) ν := (integrable_const 1).add hρint
    have e2 : ∫ x, (1 + ρ x) ∂ν = 1 + 1 := by
      have := integral_add (μ := ν) (f := fun _ : Ω => (1 : ℝ)) (g := ρ)
        (integrable_const 1) hρint
      rw [this, hρ1, integral_const]
      simp
    have e1 : ∫ x, (1 + ρ x - |1 - ρ x|) ∂ν
        = (∫ x, (1 + ρ x) ∂ν) - ∫ x, |1 - ρ x| ∂ν :=
      integral_sub h1 habs
    rw [integral_div, e1, e2]
  rw [tv, htv, integral_congr_ae (.of_forall hmin), hsplit]
  ring

/-! ## The product bound -/

/-- Supermultiplicativity of the affinity, pointwise. -/
theorem prod_min_le_min_prod {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∏ i, min 1 (r i) ≤ min 1 (∏ i, r i) := by
  refine le_min ?_ ?_
  · calc ∏ i, min 1 (r i) ≤ ∏ _i : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => le_min zero_le_one (hr i))
            (fun i _ => min_le_left _ _)
      _ = 1 := by simp
  · exact Finset.prod_le_prod₀ (fun i _ => le_min zero_le_one (hr i))
      (fun i _ => min_le_right _ _)

/-- **Total variation between i.i.d. product measures.**

`‖⊗ⁿμ - ⊗ⁿν‖_TV ≤ 1 - (1 - ‖μ - ν‖_TV)ⁿ`. Sharper than the `n‖μ - ν‖_TV` of
subadditivity, and the bound a maximal coupling would give. -/
theorem tv_pi_le {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (n : ℕ) :
    tv (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
      ≤ 1 - (1 - tv μ ν) ^ n := by
  classical
  set f : Ω → ℝ≥0∞ := μ.rnDeriv ν with hfdef
  have hfmeas : Measurable f := Measure.measurable_rnDeriv μ ν
  have hf1 : ∫⁻ y, f y ∂ν = 1 := by
    rw [hfdef, Measure.lintegral_rnDeriv hμν]
    simp
  -- The product law has the product density.
  have hpi : (Measure.pi fun _ : Fin n => μ)
      = (Measure.pi fun _ : Fin n => ν).withDensity (fun x => ∏ i, f (x i)) := by
    have hμw : μ = ν.withDensity f := (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
    haveI : IsProbabilityMeasure (ν.withDensity f) := by rw [← hμw]; infer_instance
    rw [show (fun _ : Fin n => μ) = fun _ : Fin n => ν.withDensity f from funext fun _ => hμw]
    exact pi_withDensity ν n f hfmeas
  have hGmeas : Measurable fun x : Fin n → Ω => ∏ i, f (x i) :=
    Finset.measurable_prod _ fun i _ => hfmeas.comp (measurable_pi_apply i)
  have hac : (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν := by
    rw [hpi]; exact withDensity_absolutelyContinuous _ _
  -- Its Radon–Nikodym derivative is the product of the derivatives.
  have hrn : (Measure.pi fun _ : Fin n => μ).rnDeriv (Measure.pi fun _ : Fin n => ν)
      =ᵐ[Measure.pi fun _ : Fin n => ν] fun x => ∏ i, f (x i) := by
    rw [hpi]
    exact Measure.rnDeriv_withDensity _ hGmeas
  -- Affinity, before and after taking products.
  set ρ : Ω → ℝ := fun y => (f y).toReal with hρdef
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => ENNReal.toReal_nonneg
  have hρmeas : Measurable ρ := hfmeas.ennreal_toReal
  have hmeasmin : Measurable fun y => min 1 (ρ y) := measurable_const.min hρmeas
  have haff : ∫ y, min 1 (ρ y) ∂ν = 1 - tv μ ν := by
    rw [tv_eq_one_sub_integral_min μ ν hμν]
    ring
  -- Both integrands are bounded by `1`.
  have hbd1 : Integrable
      (fun x : Fin n → Ω => ∏ i, min 1 (ρ (x i))) (Measure.pi fun _ : Fin n => ν) := by
    refine Integrable.of_bound
      (Finset.measurable_prod _ fun i _ =>
        hmeasmin.comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (.of_forall fun x => ?_)
    have h0 : 0 ≤ ∏ i, min 1 (ρ (x i)) :=
      Finset.prod_nonneg fun i _ => le_min zero_le_one (hρ0 _)
    have h1 : ∏ i, min 1 (ρ (x i)) ≤ 1 := by
      calc ∏ i, min 1 (ρ (x i)) ≤ ∏ _i : Fin n, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => le_min zero_le_one (hρ0 _))
              (fun i _ => min_le_left _ _)
        _ = 1 := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hbd2 : Integrable
      (fun x : Fin n → Ω =>
        min 1 ((Measure.pi fun _ : Fin n => μ).rnDeriv
          (Measure.pi fun _ : Fin n => ν) x).toReal)
      (Measure.pi fun _ : Fin n => ν) := by
    refine Integrable.of_bound
      (measurable_const.min
        (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable 1
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one ENNReal.toReal_nonneg)]
    exact min_le_left _ _
  -- Supermultiplicativity of the affinity.
  have hmono : ∫ x : Fin n → Ω, (∏ i, min 1 (ρ (x i))) ∂(Measure.pi fun _ : Fin n => ν)
      ≤ ∫ x : Fin n → Ω,
          min 1 ((Measure.pi fun _ : Fin n => μ).rnDeriv
            (Measure.pi fun _ : Fin n => ν) x).toReal
          ∂(Measure.pi fun _ : Fin n => ν) := by
    refine integral_mono_ae hbd1 hbd2 ?_
    filter_upwards [hrn] with x hx
    rw [hx, ENNReal.toReal_prod]
    exact prod_min_le_min_prod (fun i => ρ (x i)) fun i => hρ0 _
  have hpow : ∫ x : Fin n → Ω, (∏ i, min 1 (ρ (x i)))
        ∂(Measure.pi fun _ : Fin n => ν)
      = (1 - tv μ ν) ^ n := by
    rw [integral_fintype_prod_eq_pow (fun y => min 1 (ρ y)), haff, Fintype.card_fin]
  rw [tv_eq_one_sub_integral_min _ _ hac]
  rw [hpow] at hmono
  linarith

end Poma
