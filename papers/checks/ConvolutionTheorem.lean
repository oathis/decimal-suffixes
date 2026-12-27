import CircleSource

/-!
# Lower Hausdorff dimension of convolution powers

The circle is represented by [0,1) with fractional-part arithmetic.
The entropy hypothesis uses the canonical digit partition, in units
of log a. finitePower ν m is the sum of m+1 independent copies.
No additional premise on the law or its convolution powers is used.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open HeavyCells Filter
open scoped Topology
noncomputable section
namespace ConvolutionTheorem

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]

theorem main (he : Ergodic (times a) ν) (hp : 0 < circleRate ha ν) :
    Tendsto (fun m => lowerDim (finitePower ν m)) atTop (𝓝 1) :=
  of_smoothing ha ν he.toMeasurePreserving (circle_smoothing ha ν he hp)

/-- Equivalent expression for an existing law on the countable product. -/
theorem product (he : Ergodic (times a) ν) (hp : 0 < circleRate ha ν)
    (η : Measure Inputs) (prod : ProductLaw ν η) :
    Tendsto (fun m => lowerDim (powerLaw η m)) atTop (𝓝 1) := by
  simpa only [power_eq_finite ν η prod] using
    (show Tendsto (fun m => lowerDim (finitePower ν m)) atTop (𝓝 1) from main ha ν he hp)

#print axioms main
#print axioms product
end ConvolutionTheorem
