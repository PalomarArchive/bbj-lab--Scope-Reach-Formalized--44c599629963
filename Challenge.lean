/-
Copyright (c) 2026 Luke Solo, Matthew B. A. McDermott, William F. Parker,
Bashar Ramadan, Michael C. Burkhart, Brett K. Beaulieu-Jones.
Released under Apache-2.0; see LICENSE.
-/
import Mathlib

/-!
# SCOPE and REACH on countably infinite vocabularies

A timeline is a finite list ending at its first stopping prefix. All finite lengths
are allowed. Normalization of the explicitly weighted path laws expresses almost-sure
termination, without a uniform bound or finite-mean assumption. The end time is a
stopping time for the prefix filtration. Main results use the strict event `T_O < T_E`.
-/

noncomputable section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory

namespace ScoRe

attribute [local instance] Classical.propDecidable

/-- A stopped token timeline; there is no fixed bound on its length. -/
abbrev Timeline (V : Type) :=
  List V

instance (V : Type) : MeasurableSpace (Timeline V) :=
  ⊤

instance (V : Type) : MeasurableSingletonClass (Timeline V) :=
  ⟨fun _ => trivial⟩

/-- Full-history token probabilities and a prefix-observable stopping rule.
`stop` may express accumulated time, discharge, or any other prefix condition. -/
structure Model (V : Type) where
  outcome : V
  next : List V → PMF V
  stop : List V → Prop
  initially_running : ¬stop []

/-- The threshold has not been crossed at this prefix. -/
def running {V : Type} (M : Model V) (h : List V) : Prop :=
  ¬M.stop h

/-- Before both the threshold and the first outcome. -/
def active {V : Type} (M : Model V) (h : List V) : Prop :=
  running M h ∧ M.outcome ∉ h

/-- The list ends at its first threshold crossing. -/
def terminal {V : Type} (M : Model V) (x : Timeline V) : Prop :=
  M.stop x ∧ ∀ i : Fin x.length, running M (x.take i.val)

/-- Original next-token outcome probability. -/
def hazard {V : Type} (M : Model V) (h : List V) : ℝ :=
  (M.next h M.outcome).toReal

/-- Original mass of a complete threshold-stopped timeline. -/
def pathMass {V : Type} (M : Model V) (x : Timeline V) : ℝ≥0∞ :=
  if terminal M x then ∏ i : Fin x.length, M.next (x.take i.val) (x.get i) else 0

/-- Zero the outcome probability and renormalize the remaining token probabilities.
If the hazard is one, all these weights are zero. Normalization of the full avoiding
law rules out loss of positive mass at such a reachable prefix. -/
def avoidingStepMass {V : Type} (M : Model V) (h : List V) (v : V) : ℝ≥0∞ :=
  if v = M.outcome then 0 else M.next h v / (1 - M.next h M.outcome)

/-- Mass of a stopped outcome-free timeline under the avoiding sampler. -/
def avoidingPathMass {V : Type} (M : Model V) (x : Timeline V) : ℝ≥0∞ :=
  if terminal M x ∧ M.outcome ∉ x then
    ∏ i : Fin x.length, avoidingStepMass M (x.take i.val) (x.get i)
  else 0

/-- Original stopped-path law; normalization asserts that all mass terminates. -/
def originalLaw {V : Type} (M : Model V) : Measure (Timeline V) :=
  Measure.sum (fun x => pathMass M x • Measure.dirac x)

/-- Avoiding stopped-path law, separately assumed to have total mass one. -/
def avoidingLaw {V : Type} (M : Model V) : Measure (Timeline V) :=
  Measure.sum (fun x => avoidingPathMass M x • Measure.dirac x)

/-- First outcome position, numbered from one; infinity if it never occurs. -/
def T_O {V : Type} (M : Model V) (x : Timeline V) : WithTop ℕ :=
  if M.outcome ∈ x then (x.idxOf M.outcome + 1 : ℕ) else ⊤

/-- First stopping prefix; infinity when there is no stopping prefix.
Original timelines continue to the actual threshold even after an outcome. -/
def T_E {V : Type} (M : Model V) (x : Timeline V) : WithTop ℕ :=
  if h : ∃ k : ℕ, k ≤ x.length ∧ M.stop (x.take k) then (Nat.find h : ℕ) else ⊤

/-- Information contained in the first `k` observed tokens. -/
@[instance_reducible]
def prefixInformation (V : Type) (k : ℕ) : MeasurableSpace (Timeline V) :=
  MeasurableSpace.comap (fun x : Timeline V => (x.take k : Timeline V)) ⊤

/-- Target probability under the original generative model. -/
def targetProbability {V : Type} (M : Model V) : ℝ :=
  (originalLaw M {x | T_O M x < T_E M x}).toReal

/-- SCOPE score: the inclusive hazard sum through the first outcome or threshold
on terminal timelines. Deliberately unclipped. -/
def scopeScore {V : Type} (M : Model V) (x : Timeline V) : ℝ :=
  ∑ i : Fin x.length, if active M (x.take i.val) then hazard M (x.take i.val) else 0

/-- REACH score: one minus the original-hazard survival product. -/
def reachScore {V : Type} (M : Model V) (x : Timeline V) : ℝ :=
  1 - ∏ i : Fin x.length, (1 - hazard M (x.take i.val))

/-- Independent indexed samples from the specified timeline law. -/
def iidLaw {V : Type} (μ : Measure (Timeline V)) (n : ℕ) : Measure (Fin n → Timeline V) :=
  Measure.pi (fun _ => μ)

/-- Monte Carlo estimator of the strict outcome-before-threshold event. -/
def M₀ {V : Type} (M : Model V) (n : ℕ) (xs : Fin n → Timeline V) : ℝ :=
  (∑ i, if T_O M (xs i) < T_E M (xs i) then (1 : ℝ) else 0) / n

/-- SCOPE average under independent original sampling. -/
def 𝒮 {V : Type} (M : Model V) (n : ℕ) (xs : Fin n → Timeline V) : ℝ :=
  (∑ i, scopeScore M (xs i)) / n

/-- REACH average under independent outcome-avoiding sampling. -/
def ℛ {V : Type} (M : Model V) (n : ℕ) (xs : Fin n → Timeline V) : ℝ :=
  (∑ i, reachScore M (xs i)) / n

/-- Independent Bernoulli trials along a fixed backbone, using original hazards. -/
def trialLaw {V : Type} (M : Model V) (x : Timeline V) : Measure (Fin x.length → Bool) :=
  Measure.pi
    (fun i =>
      bernoulliMeasure true false
        ⟨hazard M (x.take i.val), ENNReal.toReal_nonneg, by
          simpa [hazard] using
            ENNReal.toReal_mono ENNReal.one_ne_top ((M.next _).coe_le_one M.outcome)⟩)

/-- Store trials as a list, giving all timelines a common trial space. -/
def trialListLaw {V : Type} (M : Model V) (x : Timeline V) : Measure (List Bool) :=
  (trialLaw M x).map List.ofFn

/-- Conditionally independent trials for the indexed backbone pool. -/
def poolTrialLaw {V : Type} (M : Model V) {n : ℕ} (xs : Fin n → Timeline V) :
    Measure (Fin n → List Bool) :=
  Measure.pi (fun i => trialListLaw M (xs i))

/-- Draw independent avoiding backbones, then their conditionally independent trials. -/
def twoStageLaw {V : Type} (M : Model V) (n : ℕ) :
    Measure ((Fin n → Timeline V) × (Fin n → List Bool)) :=
  Measure.sum
    (fun xs => iidLaw (avoidingLaw M) n {xs} • (poolTrialLaw M xs).map (fun cs => (xs, cs)))

/-- Monte Carlo average in the two-stage experiment, before conditioning. -/
def trialMean {V : Type} (n : ℕ) (z : (Fin n → Timeline V) × (Fin n → List Bool)) : ℝ :=
  (∑ i, if true ∈ z.2 i then (1 : ℝ) else 0) / n

/-- Retain every indexed backbone and forget only the Bernoulli trials. -/
@[instance_reducible]
def timelineInformation {V : Type} (n : ℕ) :
    MeasurableSpace ((Fin n → Timeline V) × (Fin n → List Bool)) :=
  MeasurableSpace.comap Prod.fst inferInstance

end ScoRe

namespace ScoRe

/-- Prefix observations form an increasing filtration. -/
def prefixFiltration (V : Type) : Filtration ℕ (inferInstance : MeasurableSpace (Timeline V)) where
  seq := prefixInformation V
  mono' := by
    intro i j hij
    rintro s ⟨t, ht, rfl⟩
    refine ⟨(fun x : Timeline V => (x.take i : Timeline V)) ⁻¹' t, trivial, ?_⟩
    ext x
    simp only [Set.mem_preimage, List.take_take, Nat.min_eq_left hij]
  le' := fun _ => le_top

end ScoRe

namespace ScoRe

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
