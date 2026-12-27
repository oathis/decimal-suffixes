import CircleErgodic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A conditional conclusion about lower Hausdorff dimension

The geometric quantity uses Mathlib's Hausdorff dimension in the real
coordinate [0,1). The m-th output is the distribution of the sum of m+1
entries reduced modulo one under a law with all product rectangles.

The pointwise joining theorem, an ergodic decomposition with affine
input entropy, and a one-sided entropy to dimension theorem are inputs.
No limit of dimensions or uniformity over components is assumed.
-/
open Filter MeasureTheory CircleRefinement CircleArrays CircleDigits Mixtures Set
open scoped ENNReal Topology
noncomputable section
namespace CircleJoinings
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

def lowerDim (σ : Measure Point) : ℝ :=
  sInf {r : ℝ | ∃ E : Set Point, MeasurableSet E ∧ 0 < σ E ∧
    r = (dimH (Subtype.val '' E : Set ℝ)).toReal}

theorem dim_bound (E : Set Point) :
    dimH (Subtype.val '' E : Set ℝ) ≤ 1 :=
  (dimH_mono (subset_univ _)).trans Real.dimH_univ.le

theorem lower_le_one (σ : Measure Point) [IsProbabilityMeasure σ] : lowerDim σ ≤ 1 := by
  have b := dim_bound univ
  have u : (dimH (Subtype.val '' (univ : Set Point) : Set ℝ)).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top b
  apply le_trans _ u
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨E, _, _, rfl⟩
    exact ENNReal.toReal_nonneg
  · exact ⟨univ, MeasurableSet.univ, by simp, rfl⟩

variable {a : ℕ} (ha : 2 ≤ a) {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ)

/-- The lower-bound direction of the external dimension formula, for
any measurable mixture of ergodic laws over this parameter space. -/
def GeometricBound : Prop :=
  ∀ ν : Θ → Measure Point, ∀ [∀ θ, IsProbabilityMeasure (ν θ)], ∀ h : Kernel ν,
    (∀ᵐ θ ∂κ, Ergodic (times a) (ν θ)) →
    (ae κ).liminf (fun θ => circleRate ha (ν θ)) ≤ lowerDim (mixture κ ν h)

/-- The pointwise external theorem for an ergodic marginal of positive
normalized entropy. -/
def JoiningTheorem : Prop :=
  ∀ ρ : Measure Point, ∀ [IsProbabilityMeasure ρ], Ergodic (times a) ρ →
    0 < circleRate ha ρ → Pointwise ha ρ

variable [IsProbabilityMeasure κ] (η : Measure Inputs) [IsProbabilityMeasure η]
  (μ : Θ → Measure Inputs) [∀ θ, IsProbabilityMeasure (μ θ)]

def powerLaw (m : ℕ) := η.map (sumAt m)

instance power_probability (m : ℕ) : IsProbabilityMeasure (powerLaw η m) :=
  ⟨by rw [powerLaw, Measure.map_apply (measurable_sumAt m) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

omit [IsProbabilityMeasure κ] [IsProbabilityMeasure η] in
theorem lower_ge_floor (dec : Decomposition η κ μ a) (geo : GeometricBound ha κ) (m : ℕ) :
    entropyFloor ha κ μ m ≤ lowerDim (powerLaw η m) := by
  obtain ⟨h, bary, erg⟩ := projected_decomposition η κ μ dec m
  let : ∀ θ, IsProbabilityMeasure ((μ θ).map (sumAt m)) :=
    fun θ => power_probability (μ θ) m
  rw [powerLaw, ← bary]
  exact geo _ h erg

/-- The limit for the sequence of laws of sums under the product.
The parameter m starts at zero, so this is the (m+1)-fold convolution. -/
theorem convolution_limit (ρ : Measure Point) [IsProbabilityMeasure ρ]
    (erg : Ergodic (times a) ρ) (positive : 0 < circleRate ha ρ)
    (prod : ProductLaw ρ η) (dec : Decomposition η κ μ a) (af : AffineInputs ha η κ μ)
    (joining : JoiningTheorem ha) (geo : GeometricBound ha κ) :
    Tendsto (fun m => lowerDim (powerLaw η m)) atTop (𝓝 1) := by
  have lim := component_limit ha ρ η κ μ erg prod dec af (joining ρ erg positive)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    (lower_ge_floor ha κ η μ dec geo) (fun m => lower_le_one (powerLaw η m))

#print axioms dim_bound
#print axioms lower_le_one
#print axioms power_probability
#print axioms lower_ge_floor
#print axioms convolution_limit
end CircleJoinings
