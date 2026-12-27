import ProcessSmoothing
import FrequencyOrbit
import DecimalSmoothing

/-!
# Smoothing from dynamical data
The finite-past hypotheses are recorded in Dynamics. No separate pointwise
ergodic theorem, frequency estimate or retained-mass bound is used here.
-/
noncomputable section
open Smoothing Filter MeasureTheory
open scoped Topology

namespace Smoothing.Dynamics
variable {a : ℕ} {ha : 2 ≤ a} {P : ∀ n, WordLaw a n}
  {Θ : Type} [MeasurableSpace Θ] {κ : Measure Θ} [IsProbabilityMeasure κ]
  (A : Dynamics ha P κ)

theorem frequency : PrefixTree.FrequencyLaw κ (variance A.m1 A.m2) :=
  PrefixTree.frequency_of_ergodic κ A.τ A.erg _ A.hV A.orbit

include A in
theorem retains {s : ℝ} (hu : s < 1) : ∃ v : ℝ, 0 < v ∧ Retains ha P s v :=
  A.retains_of_frequency A.frequency hu

include A in
theorem smoothing (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha P s v k :=
  A.smooth_of_frequency A.frequency hs hu

#print axioms frequency
#print axioms retains
#print axioms smoothing
end Smoothing.Dynamics

namespace DecimalSmoothing
theorem smoothing_decimal {Θ : Type} [MeasurableSpace Θ]
    {κ : Measure Θ} [IsProbabilityMeasure κ] (P : Source) (A : Dynamics ten P κ) :
    ∃ v : ℝ, 0 < v ∧ ∃ k : ℕ, ∃ hk : 0 < k,
      Tendsto (fun n => (P n).mass ten exponent v) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, Atoms P v n k hk := by
  obtain ⟨v,hv,hr⟩ := A.retains (show exponent < 1 by norm_num [exponent])
  exact ⟨v,hv,lemma_two P v hv hr⟩

#print axioms smoothing_decimal
end DecimalSmoothing
