import CircleUniform
import CircleLift

/-!
# Uniformity for genuine laws on the countable power of the circle

The hypothesis Pointwise is the monotonicity and convergence conclusion
of the external joining theorem for the given marginal. Its quantifiers
range only over invariant probability measures on sequences in [0,1).
-/
open Filter MeasureTheory CircleRefinement CircleArrays CircleDigits CylinderSpace
open scoped Topology
noncomputable section
namespace CircleJoinings
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure Point)

def target (m : ℕ) := (↑(m+1 : ℕ) : ℝ) * circleRate ha ρ

def Common (μ : Measure Inputs) :=
  ∀ i : ℕ, μ.map (fun w => w i) = ρ

def Full (μ : Measure Inputs) :=
  μ.map (transform a) = μ ∧ Common ρ μ ∧ ∀ m, circleInputRate ha μ m = target ha ρ m

def sums (μ : Measure Inputs) (m : ℕ) := circleRate ha (μ.map (sumAt m))

def Pointwise :=
  ∀ μ : Measure Inputs, ∀ [IsProbabilityMeasure μ], Full ha ρ μ →
    (∀ m, sums ha μ m ≤ sums ha μ (m+1)) ∧ Tendsto (sums ha μ) atTop (𝓝 1)

variable [IsProbabilityMeasure ρ]

theorem target_eq (m : ℕ) :
    StationaryLaws.cap ha (reference ha ρ) m = target ha ρ m := by
  rw [StationaryLaws.cap, reference_rate, target]

theorem projected_full (ν : Measure (Sample a)) [IsProbabilityMeasure ν]
    (h : StationaryLaws.full ha (reference ha ρ) ν) :
    Full ha ρ (ν.map (fun w => project w.val)) := by
  have eq : ∀ i, ν.map (fun w => w.val.1 i) = ρ.map (encode ha) :=
    fun i => (h.2.1 i).trans (reference_marginal ha ρ 0)
  refine ⟨projected_invariant ν ha h.1, fun i => projected_marginal ν ha i ρ (eq i), ?_⟩
  intro m
  rw [← input_rate ν ha m ρ eq, h.2.2 m, target_eq]

theorem on_arrays (hyp : Pointwise ha ρ) :
    StationaryLaws.Pointwise ha (reference ha ρ) := by
  intro ν hν h
  let : IsProbabilityMeasure (ν.map (fun w => project w.val)) := projected_probability ha ν
  have eq : (fun m => rate (outputH ν ha m)) = sums ha (ν.map (fun w => project w.val)) :=
    funext fun m => sum_rate ν ha m h.1
  have h' := hyp _ (projected_full ha ρ ν h)
  rw [← eq] at h'
  exact h'

omit [IsProbabilityMeasure ρ] in
theorem lifted_same (μ : Measure Inputs) (h : Common ρ μ) (i : ℕ) :
    StationaryLaws.same (reference ha ρ) (μ.map (sampleLift ha)) i :=
  (lifted_marginal ha μ i ρ (h i)).trans (reference_marginal ha ρ 0).symm

theorem lifted_full (μ : Measure Inputs) [IsProbabilityMeasure μ] (h : Full ha ρ μ) :
    StationaryLaws.full ha (reference ha ρ) (μ.map (sampleLift ha)) := by
  refine ⟨stationary_lift ha μ h.1, lifted_same ha ρ μ h.2.1, ?_⟩
  intro m
  rw [lifted_input, h.2.2 m, target_eq]

theorem ceiling (μ : Measure Inputs) [IsProbabilityMeasure μ] (h : Common ρ μ) (m : ℕ) :
    circleInputRate ha μ m ≤ target ha ρ m := by
  rw [← lifted_input, ← target_eq]
  exact StationaryLaws.ceiling ha (reference ha ρ) _ (lifted_same ha ρ μ h) m

theorem uniform (hyp : Pointwise ha ρ) (t : ℝ) (ht : t < 1) :
    ∃ N, ∀ m ≥ N, ∀ μ : Measure Inputs, ∀ [IsProbabilityMeasure μ],
      Full ha ρ μ → t < sums ha μ m := by
  obtain ⟨N, hn⟩ := StationaryLaws.uniform ha _ (on_arrays ha ρ hyp) t ht
  refine ⟨N, fun m hm μ hp h => ?_⟩
  rw [sums, ← lifted_rate μ ha m h.1]
  exact hn m hm _ (lifted_full ha ρ μ h)

#print axioms target_eq
#print axioms projected_full
#print axioms on_arrays
#print axioms lifted_same
#print axioms lifted_full
#print axioms ceiling
#print axioms uniform
end CircleJoinings
