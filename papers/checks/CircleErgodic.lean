import CircleMixtures
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# From ergodic component laws to the entropy floor of the sums

The supplied decomposition has the correct barycenter. The only
entropy identity requested of it is affineness at each finite input
projection. This chapter proves the marginal and sum assertions using
ergodicity, rather than including them in the input record.
-/
open Filter MeasureTheory CircleRefinement CircleArrays CircleDigits Mixtures
open scoped ENNReal Topology
noncomputable section
namespace CircleJoinings
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure Point) [IsProbabilityMeasure ρ]
  (η : Measure Inputs) {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ)
  (μ : Θ → Measure Inputs)

theorem extreme_of_ergodic (h : Ergodic (times a) ρ) : Extreme (times a) ρ := by
  intro ξ sub inv
  let : IsFiniteMeasure ξ := ⟨(sub Set.univ).trans_lt (measure_lt_top _ _)⟩
  obtain ⟨c, eq⟩ := h.eq_smul_of_absolutelyContinuous
    (show MeasurePreserving (times a) ξ ξ from ⟨measurable_times a, inv⟩)
    (Measure.absolutelyContinuous_of_le sub)
  rw [eq, smul_apply, smul_eq_mul, measure_univ, mul_one]

theorem ergodic_sum (h : Ergodic (transform a) η) (m : ℕ) :
    Ergodic (times a) (η.map (sumAt m)) := by
  have mp : MeasurePreserving (sumAt m) η (η.map (sumAt m)) := ⟨measurable_sumAt m, rfl⟩
  exact mp.ergodic_of_ergodic_semiconj h (measurable_times a) (transform_sum a m)

structure Decomposition (a : ℕ) : Prop where
  kernel : Kernel μ
  barycenter : mixture κ μ kernel = η
  erg : ∀ᵐ θ ∂κ, Ergodic (transform a) (μ θ)

structure AffineInputs : Prop where
  identity : ∀ m, (∫⁻ θ, ENNReal.ofReal (circleInputRate ha (μ θ) m) ∂κ) =
    ENNReal.ofReal (circleInputRate ha η m)

theorem projected_decomposition (dec : Decomposition η κ μ a) (m : ℕ) :
    ∃ h : Kernel (fun θ => (μ θ).map (sumAt m)),
      mixture κ (fun θ => (μ θ).map (sumAt m)) h = η.map (sumAt m) ∧
      ∀ᵐ θ ∂κ, Ergodic (times a) ((μ θ).map (sumAt m)) :=
  ⟨kernel_map μ dec.kernel (measurable_sumAt m),
    proj_mix η κ μ dec.kernel dec.barycenter (measurable_sumAt m),
    dec.erg.mono (fun θ h => ergodic_sum (μ θ) h m)⟩

variable [IsProbabilityMeasure κ] [∀ θ, IsProbabilityMeasure (μ θ)]

theorem to_components (h : Ergodic (times a) ρ) (prod : ProductLaw ρ η)
    (dec : Decomposition η κ μ a) (af : AffineInputs ha η κ μ) :
    Components ha ρ κ μ where
  inv := dec.erg.mono (fun _ e => e.toMeasurePreserving.map_eq)
  marginal := component_marginal ρ η κ μ dec.kernel dec.barycenter prod (extreme_of_ergodic ρ h)
    (dec.erg.mono (fun _ e => e.toMeasurePreserving.map_eq))
  mean m := (af.identity m).trans (congrArg ENNReal.ofReal
    (product_rate ha ρ η (rectangles ha ρ η prod) m))

theorem component_limit (h : Ergodic (times a) ρ) (prod : ProductLaw ρ η)
    (dec : Decomposition η κ μ a) (af : AffineInputs ha η κ μ) (hyp : Pointwise ha ρ) :
    Tendsto (entropyFloor ha κ μ) atTop (𝓝 1) :=
  floor_limit ha ρ κ μ hyp (to_components ha ρ η κ μ h prod dec af)

#print axioms extreme_of_ergodic
#print axioms ergodic_sum
#print axioms projected_decomposition
#print axioms to_components
#print axioms component_limit
end CircleJoinings
