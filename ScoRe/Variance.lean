import ScoRe.Results

/-!
# Variance reduction through Rao–Blackwell

This proof deliberately uses `reach_raoBlackwell`, followed by Mathlib's law of
 total variance. Equality of the original and two-stage Bernoulli distributions
is reflected in their common mean and idempotent indicator. Independent averaging
then supplies the factor `1/n` for both estimators.
-/

set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace ScoRe

attribute [local instance] Classical.propDecidable

variable {V : Type} [Countable V] [Infinite V]

/-- Forgetting trials recovers exactly the independent avoiding-backbone law. -/
lemma twoStage_fst (M : Model V) [IsProbabilityMeasure (avoidingLaw M)] (n : ℕ) :
    MeasurePreserving Prod.fst (twoStageLaw M n) (iidLaw (avoidingLaw M) n) := by
  refine ⟨measurable_fst, ?_⟩
  rw [twoStageLaw, Measure.map_sum measurable_fst.aemeasurable]
  calc
    _ = Measure.sum (fun xs => iidLaw (avoidingLaw M) n {xs} • Measure.dirac xs) := by
      congr 1
      funext xs
      rw [Measure.map_smul, Measure.map_map measurable_fst (measurable_of_countable _)]
      simp only [Function.comp_def, Measure.map_const, measure_univ, one_smul]
    _ = _ := Measure.sum_smul_dirac _

/-- Conditional expectation contracts variance; proved using total variance. -/
lemma conditional_variance_le {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hm : m ≤ m₀) (hf : MemLp f 2 μ) :
    variance (μ[f | m]) μ ≤ variance f μ := by
  have htotal := integral_condVar_add_variance_condExp hm hf
  have hnonneg : 0 ≤ ∫ x, condVar m f μ x ∂μ := by
    rw [condVar, integral_condExp hm]
    exact integral_nonneg (fun x => sq_nonneg _)
  linarith

/-- The one-backbone trial average is an indicator, including zero/one hazards. -/
lemma trialMean_one_square (z : (Fin 1 → Timeline V) × (Fin 1 → List Bool)) :
    trialMean 1 z ^ 2 = trialMean 1 z := by
  simp only [trialMean, Fin.sum_univ_one, Nat.cast_one, div_one]
  split_ifs <;> norm_num

/-- The original and two-stage one-sample Monte Carlo variables have the same variance. -/
lemma trialMean_one_variance (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] :
    variance (trialMean (V := V) 1) (twoStageLaw M 1) =
      variance (monteCarloScore M) (originalLaw M) := by
  have hY : MemLp (trialMean (V := V) 1) 2 (twoStageLaw M 1) :=
    memLp_of_bounded (ae_of_all _ (trialMean_bounds (by decide)))
      (measurable_of_countable _).aestronglyMeasurable 2
  rw [variance_eq_sub hY]
  have hs : (trialMean (V := V) 1) ^ 2 = trialMean 1 := by
    funext z; exact trialMean_one_square z
  rw [hs, twoStage_trialMean_integral M 1 (by decide), monteCarloScore_variance]
  ring

/-- Single-timeline variance reduction, obtained from the actual Rao–Blackwell identity. -/
lemma reachScore_variance_via_raoBlackwell (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] :
    variance (reachScore M) (avoidingLaw M) ≤ variance (monteCarloScore M) (originalLaw M) := by
  have hY : MemLp (trialMean (V := V) 1) 2 (twoStageLaw M 1) :=
    memLp_of_bounded (ae_of_all _ (trialMean_bounds (by decide)))
      (measurable_of_countable _).aestronglyMeasurable 2
  have hm :
    timelineInformation (V := V) 1 ≤
      (inferInstance : MeasurableSpace ((Fin 1 → Timeline V) × (Fin 1 → List Bool))) :=
    measurable_fst.comap_le
  have hbound := conditional_variance_le hm hY
  -- This is the requested dependency on result 3.
  rw [← variance_congr (reach_raoBlackwell M 1 (by decide))] at hbound
  rw [(twoStage_fst M 1).variance_fun_comp (measurable_of_countable _).aemeasurable,
    trialMean_one_variance M] at hbound
  have hscale := sampleMean_variance (reachScore_memLp M (avoidingLaw M)) 1 (by decide)
  change variance (ℛ M 1) _ = _ at hscale
  simpa only [hscale, Nat.cast_one, div_one] using hbound

/-- REACH and Monte Carlo have finite second moments, and REACH has no greater variance.
The proof uses `reach_raoBlackwell` and total variance, then independent averaging. -/
theorem reach_variance_le_monteCarlo (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ)
    (hn : 0 < n) :
    MemLp (ℛ M n) 2 (iidLaw (avoidingLaw M) n) ∧
      MemLp (M₀ M n) 2 (iidLaw (originalLaw M) n) ∧
      variance (ℛ M n) (iidLaw (avoidingLaw M) n) ≤
        variance (M₀ M n) (iidLaw (originalLaw M) n) := by
  have hr := reachScore_memLp M (avoidingLaw M)
  have hc := monteCarloScore_memLp M (originalLaw M)
  have he := M₀_eq_monteCarlo_ae M hne n
  refine ⟨sampleMean_memLp hr n, (memLp_congr_ae he).mpr (sampleMean_memLp hc n), ?_⟩
  rw [variance_congr he]
  change variance (sampleMean (reachScore M) n) _ ≤ variance (sampleMean (monteCarloScore M) n) _
  rw [sampleMean_variance hr n hn, sampleMean_variance hc n hn]
  exact div_le_div_of_nonneg_right (reachScore_variance_via_raoBlackwell M) (Nat.cast_nonneg n)

end ScoRe
