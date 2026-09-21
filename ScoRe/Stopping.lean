import ScoRe.Definitions

noncomputable section

open MeasureTheory

namespace ScoRe

variable {V : Type}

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

lemma endTime_le_iff (M : Model V) (x : Timeline V) (n : ℕ) :
    T_E M x ≤ (n : WithTop ℕ) ↔ ∃ k ≤ n, k ≤ x.length ∧ M.stop (x.take k) := by
  classical
  unfold T_E
  split_ifs with h
  · constructor
    · intro hn
      exact ⟨Nat.find h, by exact_mod_cast hn, Nat.find_spec h⟩
    · rintro ⟨k, hkn, hk⟩
      exact_mod_cast (Nat.find_min' h hk).trans hkn
  · constructor
    · intro hn
      exact False.elim (not_le_of_gt (WithTop.coe_lt_top n) hn)
    · rintro ⟨k, _, hk⟩
      exact False.elim (h ⟨k, hk⟩)

/-- The actual threshold is a stopping time for the natural prefix filtration. -/
theorem T_E_stoppingTime (M : Model V) : IsStoppingTime (prefixFiltration V) (T_E M) := by
  intro n
  refine ⟨{y : Timeline V | ∃ k ≤ n, k ≤ y.length ∧ M.stop (y.take k)}, trivial, ?_⟩
  ext x
  change (∃ k ≤ n, k ≤ (x.take n).length ∧ M.stop ((x.take n).take k)) ↔ T_E M x ≤ (n : WithTop ℕ)
  rw [endTime_le_iff]
  simp only [List.length_take, List.take_take]
  constructor
  · rintro ⟨k, hkn, hkl, hs⟩
    exact ⟨k, hkn, (le_min_iff.mp hkl).2, by simpa [Nat.min_eq_left hkn] using hs⟩
  · rintro ⟨k, hkn, hkl, hs⟩
    exact ⟨k, hkn, le_min hkn hkl, by simpa [Nat.min_eq_left hkn] using hs⟩

end ScoRe
