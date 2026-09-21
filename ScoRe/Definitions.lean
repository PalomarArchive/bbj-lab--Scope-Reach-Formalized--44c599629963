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
