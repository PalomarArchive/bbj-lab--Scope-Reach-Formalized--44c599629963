#!/usr/bin/env python3
"""Maintain an auditable, Mathlib-only Challenge with the actual public definitions."""
import pathlib, sys
root=pathlib.Path(__file__).resolve().parents[1]
defs=(root/'ScoRe/Definitions.lean').read_text()
stop=(root/'ScoRe/Stopping.lean').read_text()
filtration=stop[stop.index('/-- Prefix observations'):stop.index('\nlemma endTime_le_iff')]
statements='''namespace ScoRe

/-- The threshold is a stopping time for the natural prefix filtration. -/
theorem T_E_stoppingTime {V : Type} (M : Model V) :
    IsStoppingTime (prefixFiltration V) (T_E M) := by sorry

/-- The original stopped-path law is supported on finite actual threshold times. -/
theorem T_E_finite_original {V : Type} (M : Model V) : ∀ᵐ x ∂originalLaw M, T_E M x < ⊤ := by sorry

/-- The avoiding stopped-path law is supported on finite actual threshold times. -/
theorem T_E_finite_avoiding {V : Type} (M : Model V) : ∀ᵐ x ∂avoidingLaw M, T_E M x < ⊤ := by sorry

variable {V : Type} [Countable V] [Infinite V]

/-- SCOPE is integrable and unbiased for every positive sample count. -/
theorem scope_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ) (hn : 0 < n) :
    Integrable (𝒮 M n) (iidLaw (originalLaw M) n) ∧
      (∫ xs, 𝒮 M n xs ∂iidLaw (originalLaw M) n) = targetProbability M := by
  sorry

/-- REACH is integrable and unbiased under its own sampling law. -/
theorem reach_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ)
    (hn : 0 < n) :
    Integrable (ℛ M n) (iidLaw (avoidingLaw M) n) ∧
      (∫ xs, ℛ M n xs ∂iidLaw (avoidingLaw M) n) = targetProbability M := by
  sorry

/-- Ordinary Monte Carlo is integrable and unbiased. -/
theorem monteCarlo_unbiased (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ) (hn : 0 < n) :
    Integrable (M₀ M n) (iidLaw (originalLaw M) n) ∧
      (∫ xs, M₀ M n xs ∂iidLaw (originalLaw M) n) = targetProbability M := by
  sorry

/-- Appendix Q: integrate out Bernoulli trials, retaining every indexed backbone. -/
theorem reach_raoBlackwell (M : Model V) [IsProbabilityMeasure (avoidingLaw M)] (n : ℕ)
    (hn : 0 < n) :
    (fun z : (Fin n → Timeline V) × (Fin n → List Bool) => ℛ M n z.1) =ᵐ[twoStageLaw M n]
      (twoStageLaw M n)[trialMean n | timelineInformation n] := by
  sorry

/-- Appendix C: equality of the original and two-stage success probabilities. -/
theorem equal_probabilities (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) :
    originalLaw M {x | T_O M x < T_E M x} = twoStageLaw M 1 {z | true ∈ z.2 0} := by sorry

/-- The variable being Rao–Blackwellized is ordinary one-sample Monte Carlo in law. -/
theorem monteCarlo_one_identDistrib (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) :
    IdentDistrib (trialMean (V := V) 1)
      (fun x : Timeline V => if T_O M x < T_E M x then (1 : ℝ) else 0) (twoStageLaw M 1)
      (originalLaw M) := by
  sorry

/-- Both estimators are square-integrable; REACH has no greater variance.
The Solution derives this from `reach_raoBlackwell` and the law of total variance. -/
theorem reach_variance_le_monteCarlo (M : Model V) [IsProbabilityMeasure (originalLaw M)]
    [IsProbabilityMeasure (avoidingLaw M)] (hne : ∀ᵐ x ∂originalLaw M, T_O M x ≠ T_E M x) (n : ℕ)
    (hn : 0 < n) :
    MemLp (ℛ M n) 2 (iidLaw (avoidingLaw M) n) ∧
      MemLp (M₀ M n) 2 (iidLaw (originalLaw M) n) ∧
      variance (ℛ M n) (iidLaw (avoidingLaw M) n) ≤
        variance (M₀ M n) (iidLaw (originalLaw M) n) := by
  sorry

end ScoRe
'''
result=defs+'\nnamespace ScoRe\n\n'+filtration.rstrip()+'\n\nend ScoRe\n\n'+statements
out=root/'Challenge.lean'
if '--check' in sys.argv:
 if not out.exists() or out.read_text()!=result:
  raise SystemExit('Challenge definition/statement parity failed; run scripts/sync-challenge.py')
 print('Challenge matches the definition sources and reviewed statement template.')
else:
 out.write_text(result)
 print(f'Wrote Challenge.lean ({len(result.splitlines())} lines, {len(result.encode())} bytes).')
