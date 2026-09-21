import ScoRe.Variance

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory

namespace ScoRe

attribute [local instance] Classical.propDecidable

variable {V : Type} [Countable V] [Infinite V]

/-- Appendix C's equal-probabilities bridge to the original strict target event. -/
theorem equal_probabilities (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) :
    originalLaw M {x | T_O M x < T_E M x} = twoStageLaw M 1 {z | true ∈ z.2 0} := by
  have hmean := twoStage_trialMean_integral M 1 (by decide)
  have hind :
    trialMean (V := V) 1 =
      Set.indicator {z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) | true ∈ z.2 0}
        (fun _ => (1 : ℝ)) := by
    funext z
    simp only [trialMean, Fin.sum_univ_one, Nat.cast_one, div_one, Set.indicator, Set.mem_ofPred_eq]
  have hi :=
    integral_indicator_one (μ := twoStageLaw M 1) (s :=
      {z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) | true ∈ z.2 0})
      (Set.to_countable _ |>.measurableSet)
  rw [hind] at hmean
  change
    (∫ z,
        Set.indicator {z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) | true ∈ z.2 0}
          (1 : ((Fin 1 → Timeline V) × (Fin 1 → List Bool)) → ℝ) z ∂twoStageLaw M 1) =
      eventProbability M at hmean
  rw [hi] at hmean
  have heq :
    (originalLaw M {x | T_O M x < T_E M x}).toReal = (twoStageLaw M 1 {z | true ∈ z.2 0}).toReal :=
    (targetProbability_eq M hne).trans hmean.symm
  calc
    _ = ENNReal.ofReal ((originalLaw M {x | T_O M x < T_E M x}).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := congrArg ENNReal.ofReal heq
    _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- One-sample Monte Carlo in the original and two-stage experiments has the same law.
This identifies the variable being Rao–Blackwellized with ordinary Monte Carlo in law. -/
theorem monteCarlo_one_identDistrib (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) :
    IdentDistrib (trialMean (V := V) 1)
      (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) (twoStageLaw M 1)
      (originalLaw M) := by
  refine ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,
    Measure.map_apply (measurable_of_countable _) hs]
  have hy : trialMean (V := V) 1 = fun z => if true ∈ z.2 0 then (1 : ℝ) else 0 := by
    funext z
    simp only [trialMean, Fin.sum_univ_one, Nat.cast_one, div_one]
  rw [hy]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
  · have hA :
      (fun z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) =>
            if true ∈ z.2 0 then (1 : ℝ) else 0) ⁻¹'
          s =
        Set.univ := by
      ext z; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
    have hB :
      (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) ⁻¹' s = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
    rw [hA, hB, measure_univ, measure_univ]
  · have hA :
      (fun z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) =>
            if true ∈ z.2 0 then (1 : ℝ) else 0) ⁻¹'
          s =
        {z | true ∈ z.2 0} := by
      ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; split_ifs <;> simp_all
    have hB :
      (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) ⁻¹' s =
        {x | T_O M x < T_E M x} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; split_ifs <;> simp_all
    rw [hA, hB, equal_probabilities M hne]
  · have hA :
      (fun z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) =>
            if true ∈ z.2 0 then (1 : ℝ) else 0) ⁻¹'
          s =
        {z | true ∈ z.2 0}ᶜ := by
      ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    have hB :
      (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) ⁻¹' s =
        {x | T_O M x < T_E M x}ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [hA, hB, prob_compl_eq_one_sub (Set.to_countable _ |>.measurableSet),
      prob_compl_eq_one_sub (Set.to_countable _ |>.measurableSet), equal_probabilities M hne]
  · have hA :
      (fun z : (Fin 1 → Timeline V) × (Fin 1 → List Bool) =>
            if true ∈ z.2 0 then (1 : ℝ) else 0) ⁻¹'
          s =
        ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    have hB : (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) ⁻¹' s = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    rw [hA, hB, measure_empty, measure_empty]

end ScoRe
