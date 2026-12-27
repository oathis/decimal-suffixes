import Mixtures
import CircleProduct

/-!
# Mixtures on the circle with a fixed product barycenter

The product is specified by its values on all finite initial rectangles.
This gives the individual marginals and the block product formula. A
mixture of stationary laws inherits the same marginal on almost every
component under an extremality assumption on the base law.
-/
open Filter MeasureTheory CircleRefinement CircleArrays CircleDigits Mixtures
open scoped ENNReal Topology
noncomputable section
namespace CircleJoinings
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure Point) (η : Measure Inputs)
  {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ)
  (μ : Θ → Measure Inputs)

def ProductLaw : Prop :=
  ∀ m : ℕ, ∀ S : Fin (m+1) → Set Point, (∀ i, MeasurableSet (S i)) →
    η {x | ∀ i, x i.val ∈ S i} = ∏ i, ρ (S i)

theorem rectangles (h : ProductLaw ρ η) : ProductCells ha ρ η := by
  intro m n j
  let S : Fin (m+1) → Set Point := fun i => {x | cell ha n x = j i}
  have hc : Measurable (cell ha n) :=
    (continuous_symbol ha n).measurable.comp (measurable_encode ha)
  have eq : {x | circleBlock ha m n x = j} = {x : Inputs | ∀ i, x i.val ∈ S i} := by
    ext x
    exact funext_iff
  simp only [Measure.real_def, eq, h m S (fun i =>
    (measurableSet_singleton (j i)).preimage hc), ENNReal.toReal_prod]
  rfl

theorem product_common [IsProbabilityMeasure ρ] (h : ProductLaw ρ η) : Common ρ η := by
  intro i
  let j := Fin.last i
  ext U hu
  have hf : Measurable (fun w : Inputs => w i) := measurable_id.eval
  let S := fun l : Fin (i+1) => if l = j then U else Set.univ
  have hs : ∀ l, MeasurableSet (S l) := by
    intro l
    unfold S
    split
    · exact hu
    · exact MeasurableSet.univ
  have eq : (fun w : Inputs => w i) ⁻¹' U = {x : Inputs | ∀ l, x l.val ∈ S l} := by
    ext x
    constructor
    · intro hx l
      by_cases e : l = j
      · subst l
        simpa only [S, ite_true] using (show x j.val ∈ U from hx)
      · simp [S, e]
    · intro hx
      change x j.val ∈ U
      simpa only [S, ite_true] using hx j
  rw [Measure.map_apply hf hu, eq, h i S hs, Finset.prod_eq_single j]
  · simp [S]
  · intro l _ hlj
    simp [S, hlj]
  · simp

theorem kernel_map {Y : Type} [MeasurableSpace Y] (h : Kernel μ)
    {F : Inputs → Y} (hf : Measurable F) : Kernel (fun θ => (μ θ).map F) := by
  intro s hs
  simp only [Measure.map_apply hf hs]
  exact h _ (hf hs)

theorem proj_mix {Y : Type} [MeasurableSpace Y] (h : Kernel μ)
    (barycenter : mixture κ μ h = η) {F : Inputs → Y} (hf : Measurable F) :
    mixture κ (fun θ => (μ θ).map F) (kernel_map μ h hf) = η.map F := by
  rw [← barycenter, map_mix κ μ h hf]

theorem proj_invariant (i : ℕ) (inv : η.map (transform a) = η) :
    (η.map (fun w => w i)).map (times a) = η.map (fun w => w i) := by
  have hi : Measurable (fun w : Inputs => w i) := measurable_id.eval
  rw [Measure.map_map (measurable_times a) hi]
  have eq : times a ∘ (fun w : Inputs => w i) = (fun w => w i) ∘ transform a := rfl
  rw [eq, ← Measure.map_map hi (measurable_transform a), inv]

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure κ] [∀ θ, IsProbabilityMeasure (μ θ)]

theorem component_marginal (h : Kernel μ) (barycenter : mixture κ μ h = η)
    (prod : ProductLaw ρ η) (ext : Extreme (times a) ρ)
    (inv : ∀ᵐ θ ∂κ, (μ θ).map (transform a) = μ θ) (i : ℕ) :
    ∀ᵐ θ ∂κ, (μ θ).map (fun w => w i) = ρ := by
  have hi : Measurable (fun w : Inputs => w i) := measurable_id.eval
  let : ∀ θ, IsProbabilityMeasure ((μ θ).map (fun w => w i)) := fun θ =>
    ⟨by rw [Measure.map_apply hi MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact common_ae κ _ (kernel_map μ h hi) (measurable_times a)
    (inv.mono fun θ hθ => proj_invariant (μ θ) i hθ) ext
    ((proj_mix η κ μ h barycenter hi).trans (product_common ρ η prod i))

#print axioms rectangles
#print axioms product_common
#print axioms kernel_map
#print axioms proj_mix
#print axioms proj_invariant
#print axioms component_marginal
end CircleJoinings
