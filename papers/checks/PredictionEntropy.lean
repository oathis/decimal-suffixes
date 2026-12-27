import PredictionJoint
import GrowthImpossible
import Prediction

/-!
# Positive digit entropy forbids exact prediction

For every fixed block length n, exact prediction forces the expected
coding penalty to vanish with the size of the past. Thus the eventual
entropy increment for a block of any fixed length is bounded by seven
nats. This contradicts a positive lower bound on entropy per digit.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real HeavyCells
open scoped Topology
noncomputable section
namespace PredictionCost
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
  (X : Θ → Point) (hX : MeasurePreserving X κ ν)

omit [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] in
include hX in
theorem cell_prob (n : ℕ) (i : Word a n) :
    κ.real {θ | cell ha n (X θ) = i} = ν.real {x | cell ha n x = i} :=
  hX.measureReal_preimage ((measurableSet_singleton i).preimage (meas_cell ha n)).nullMeasurableSet

omit [IsProbabilityMeasure ν] in
include hX in
theorem entropy_eq (n : ℕ) :
    (∫ θ, info κ (fun z => cell ha n (X z)) θ ∂κ) = nats ha ν n := by
  rw [nats_eq]
  refine (observe κ _ (circle_meas ha X hX.measurable n)
    (fun i => -log (prob κ (fun z => cell ha n (X z)) i))).2.trans ?_
  apply sum_congr rfl
  intro i _
  rw [prob, cell_prob κ ha ν X hX, mul_neg]

include hX in
theorem nonexact {T : Θ ≃ᵐ Θ} {m1 m2 : Θ → ℝ} (H : Prediction κ ha T X m1 m2)
    (hp : 0 < circleRate ha ν) : ¬((fun θ => (X θ).val) =ᵐ[κ] m1) := by
  intro he
  apply no_small_increments ha ν hp
  intro n
  let f := circleMoment κ ha X 1
  have lim : Tendsto (fun j => ∫ θ,
      |((times a)^[j] (X θ)).val - f j (cell ha j (X θ)).val| ∂κ) atTop (𝓝 0) := by
    refine H.limit1.congr' (Eventually.of_forall fun j => ?_)
    have e := past_error κ ha T X H.hT H.hX H.equiv (fun θ => (X θ).val) 1 j
    simp only [orbit_factor T X H.equiv] at e
    refine Eq.trans ?_ e.symm
    apply integral_congr_ae
    filter_upwards [he] with θ hh
    exact congrArg (fun z => |z - pastMoment κ ha T X 1 j θ|) hh.symm
  have small := lim.const_mul (charge (a^n))
  rw [mul_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hj' : charge (a^n) * (∫ θ,
      |((times a)^[j] (X θ)).val - f j (cell ha j (X θ)).val| ∂κ) < 1 := hj
  have bound := joint_bound κ ha X hX.measurable j n (f j)
  rw [entropy_eq κ ha ν X hX, entropy_eq κ ha ν X hX] at bound
  linarith only [hj',bound]

#print axioms cell_prob
#print axioms entropy_eq
#print axioms nonexact
end PredictionCost
