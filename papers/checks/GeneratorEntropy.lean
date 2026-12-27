import PositiveTable

/-! # Shannon entropy in nats of a finite-valued observation -/
noncomputable section
open Finset MeasureTheory
namespace Generator

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω) (g : Ω → I)

def entropy : ℝ :=
  ∑ i, -(μ.real {x | g x = i} * Real.log (μ.real {x | g x = i}))

theorem entropy_integral [MeasurableSpace I] [MeasurableSingletonClass I]
    [IsProbabilityMeasure μ] (hg : Measurable g) :
    entropy μ g = ∫ x, -Real.log (μ.real {y | g y = g x}) ∂μ := by
  rw [(PredictionCost.observe μ g hg (fun i => -Real.log (μ.real {y | g y = i}))).2]
  simp only [entropy, mul_neg, PredictionCost.prob]

#print axioms entropy
#print axioms entropy_integral
end Generator
