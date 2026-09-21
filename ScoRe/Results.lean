import ScoRe.Support
import ScoRe.Stopping

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace ScoRe

attribute [local instance] Classical.propDecidable

variable {V : Type} [Countable V] [Infinite V]

/-- SCOPE is integrable and unbiased, for every positive number of independent samples.
No finite expected stopping time is assumed. -/
theorem scope_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ) (hn : 0 < n) :
    Integrable (𝒮 M n) (iidLaw (originalLaw M) n) ∧
      (∫ xs, 𝒮 M n xs ∂iidLaw (originalLaw M) n) = targetProbability M := by
  have hs := scopeScore_integrable M
  refine ⟨sampleMean_integrable hs n, ?_⟩
  exact
    (sampleMean_integral hs n hn).trans
      ((scopeScore_integral M).trans (targetProbability_eq M hne).symm)

/-- REACH is integrable and unbiased under the outcome-avoiding law. -/
theorem reach_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ)
    (hn : 0 < n) :
    Integrable (ℛ M n) (iidLaw (avoidingLaw M) n) ∧
      (∫ xs, ℛ M n xs ∂iidLaw (avoidingLaw M) n) = targetProbability M := by
  have hr := (reachScore_memLp M (avoidingLaw M)).integrable one_le_two
  refine ⟨sampleMean_integrable hr n, ?_⟩
  exact
    (sampleMean_integral hr n hn).trans
      ((reachScore_integral M).trans (targetProbability_eq M hne).symm)

/-- Monte Carlo is integrable and unbiased under the original law. -/
theorem monteCarlo_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ) (hn : 0 < n) :
    Integrable (M₀ M n) (iidLaw (originalLaw M) n) ∧
      (∫ xs, M₀ M n xs ∂iidLaw (originalLaw M) n) = targetProbability M := by
  have hi := (monteCarloScore_memLp M (originalLaw M)).integrable one_le_two
  have he := M₀_eq_monteCarlo_ae M hne n
  refine ⟨(sampleMean_integrable hi n).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact
    (sampleMean_integral hi n hn).trans
      ((monteCarloScore_integral M).trans (targetProbability_eq M hne).symm)

/-- REACH is the conditional expectation of the two-stage Monte Carlo average,
given the complete indexed pool of outcome-free timelines (Appendix Q). -/
theorem reach_raoBlackwell (M : Model V) [IsProbabilityMeasure (avoidingLaw M)] (n : ℕ)
    (hn : 0 < n) :
    (fun z : (Fin n → Timeline V) × (Fin n → List Bool) => ℛ M n z.1) =ᵐ[twoStageLaw M n]
      (twoStageLaw M n)[trialMean n | timelineInformation n] := by
  have hm :
    timelineInformation (V := V) n ≤
      (inferInstance : MeasurableSpace ((Fin n → Timeline V) × (Fin n → List Bool))) :=
    measurable_fst.comap_le
  have hf : Integrable (trialMean (V := V) n) (twoStageLaw M n) := by
    exact
      (memLp_of_bounded (ae_of_all _ (trialMean_bounds hn))
            (measurable_of_countable _).aestronglyMeasurable 1).integrable
        (by simp)
  have hg :
    Integrable (fun z : (Fin n → Timeline V) × (Fin n → List Bool) => ℛ M n z.1)
      (twoStageLaw M n) := by
    have hbound :
      ∀ᵐ z : (Fin n → Timeline V) × (Fin n → List Bool) ∂twoStageLaw M n,
        (ℛ M n z.1) ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ (fun z => reachEstimator_bounds M hn z.1)
    exact
      (memLp_of_bounded hbound
            (measurable_of_countable
                (fun z : (Fin n → Timeline V) × (Fin n → List Bool) =>
                  ℛ M n z.1)).aestronglyMeasurable
            1).integrable
        (by simp)
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hf
  · intro s hs htop
    exact hg.integrableOn
  · intro s hs htop
    rcases hs with ⟨t, ht, rfl⟩
    rw [← integral_indicator (hm _ ⟨t, ht, rfl⟩), ← integral_indicator (hm _ ⟨t, ht, rfl⟩)]
    rw [twoStage_integral M n _ (hg.indicator (hm _ ⟨t, ht, rfl⟩)),
      twoStage_integral M n _ (hf.indicator (hm _ ⟨t, ht, rfl⟩))]
    apply tsum_congr
    intro xs
    by_cases hx : xs ∈ t
    · simp only [Set.indicator, Set.mem_preimage, hx, ite_true]
      rw [integral_const, poolTrial_mean]
      simp [ℛ]
    · simp [Set.indicator, hx]
  · have hmeas :
      @Measurable _ _ (timelineInformation (V := V) n) _
        (fun z : (Fin n → Timeline V) × (Fin n → List Bool) => ℛ M n z.1) :=
      (measurable_of_countable (ℛ M n)).comp (measurable_iff_comap_le.mpr le_rfl)
    exact hmeas.stronglyMeasurable.aestronglyMeasurable

end ScoRe
