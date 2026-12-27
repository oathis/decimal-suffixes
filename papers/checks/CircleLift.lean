import CircleInput

/-!
# Canonical lifts of input laws and reference marginals

The diagonal reference measure is used only to supply a prescribed
one-coordinate digit law. It is generally not a full-entropy joining.
The input-rate identity is valid for any probability law on the input
sequence, with no stationarity or common-marginal hypothesis.
-/

open MeasureTheory CircleArrays CircleDigits CylinderSpace
noncomputable section
namespace CircleRefinement

variable {a : ℕ} (ha : 2 ≤ a)

theorem lifted_marginal (μ : Measure Inputs) (i : ℕ) (ρ : Measure Point)
    (h : μ.map (fun w => w i) = ρ) :
    (μ.map (sampleLift ha)).map (fun w => w.val.1 i) = ρ.map (encode ha) := by
  have hm : Measurable (fun w : Sample a => w.val.1 i) := measurable_subtypeVal.fst.eval
  have hi : Measurable (fun w : Inputs => w i) := measurable_id.eval
  rw [Measure.map_map hm (measurable_sampleLift ha), ← h,
    Measure.map_map (measurable_encode ha) hi]
  rfl

theorem lifted_projection (μ : Measure Inputs) :
    (μ.map (sampleLift ha)).map (fun w => project w.val) = μ := by
  have hm : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  have h : (fun w : Sample a => project w.val) ∘ sampleLift ha = id :=
    funext (project_lift ha)
  rw [Measure.map_map hm (measurable_sampleLift ha), h, Measure.map_id]

include ha in
theorem projected_probability (ν : Measure (Sample a)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (fun w => project w.val)) := by
  have hm : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  constructor
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem lifted_input_block (μ : Measure Inputs) [IsProbabilityMeasure μ] (m n : ℕ) :
    inputH (μ.map (sampleLift ha)) ha m n = circleInputH ha μ m n := by
  unfold inputH coarse circleInputH
  rw [Table.as_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : MeasurableSet {x | input (a := a) m n x = j} :=
    (measurableSet_singleton j).preimage (measurable_input ha m n)
  have e := Measure.map_apply (μ := μ) (measurable_sampleLift ha) hs
  exact congrArg (fun p : ℝ => -(p * Real.log p) / Real.log a)
    (congrArg ENNReal.toReal e)

theorem lifted_input (μ : Measure Inputs) [IsProbabilityMeasure μ] (m : ℕ) :
    rate (inputH (μ.map (sampleLift ha)) ha m) = circleInputRate ha μ m :=
  congrArg rate (funext (lifted_input_block ha μ m))

def diagonal (x : Point) : Inputs := fun _ => x

theorem measurable_diagonal : Measurable diagonal :=
  Measurable.of_eval fun _ => measurable_id

def reference (ρ : Measure Point) := (ρ.map diagonal).map (sampleLift ha)

theorem diagonal_marginal (ρ : Measure Point) (i : ℕ) :
    (ρ.map diagonal).map (fun w => w i) = ρ := by
  have hi : Measurable (fun w : Inputs => w i) := measurable_id.eval
  rw [Measure.map_map hi measurable_diagonal]
  exact Measure.map_id

theorem reference_marginal (ρ : Measure Point) (i : ℕ) :
    (reference ha ρ).map (fun w => w.val.1 i) = ρ.map (encode ha) :=
  lifted_marginal ha _ i ρ (diagonal_marginal ρ i)

instance reference_probability (ρ : Measure Point) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (reference ha ρ) := by
  have : IsProbabilityMeasure (ρ.map diagonal) :=
    ⟨by rw [Measure.map_apply measurable_diagonal MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  exact lifted_probability ha (ρ.map diagonal)

theorem reference_rate (ρ : Measure Point) [IsProbabilityMeasure ρ] :
    rate (singleH (reference ha ρ) ha 0) = circleRate ha ρ :=
  single_rate _ ha 0 ρ (reference_marginal ha ρ 0)

#print axioms lifted_marginal
#print axioms lifted_projection
#print axioms projected_probability
#print axioms lifted_input_block
#print axioms lifted_input
#print axioms reference_marginal
#print axioms reference_probability
#print axioms reference_rate
end CircleRefinement
