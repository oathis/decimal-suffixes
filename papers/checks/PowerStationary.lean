import CircleDimension
import Mathlib.MeasureTheory.Constructions.Pi

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! Invariance of each convolution law follows from just the relevant
finite rectangle identities and invariance of one coordinate. -/

variable {a : ℕ} (ν : Measure Point) [IsProbabilityMeasure ν] (η : Measure Inputs)
  (prod : ProductLaw ν η)

def first (m : ℕ) (x : Inputs) : Fin (m+1) → Point := fun i => x i.val

def addPoints (m : ℕ) (x : Fin (m+1) → Point) : Point := reduce (∑ i, (x i).val)

theorem first_meas (m : ℕ) : Measurable (first m) :=
  Measurable.of_eval fun i => measurable_id.eval (a := i.val)

theorem addPoints_meas (m : ℕ) : Measurable (addPoints m) := by
  have c : Continuous (fun x : Fin (m+1) → Point => ∑ i, (x i).val) :=
    continuous_finsetSum (f := fun i (x : Fin (m+1) → Point) => (x i).val) _
      (fun i _ => continuous_subtypeVal.comp (continuous_apply i))
  exact measurable_reduce.comp c.measurable

theorem sumAt_factor (m : ℕ) : sumAt m = addPoints m ∘ first m := by
  funext x
  unfold sumAt sumPoint addPoints first
  simp only [Function.comp_apply, List.map_map]
  rw [Fin.sum_univ_eq_sum_range (fun i => (x i).val),
    ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

include prod in
theorem first_product (m : ℕ) :
    η.map (first m) = Measure.pi (fun _ : Fin (m+1) => ν) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have eq : first m ⁻¹' (Set.univ.pi s) = {x : Inputs | ∀ i, x i.val ∈ s i} := by
    ext x
    exact Set.mem_univ_pi
  rw [Measure.map_apply (first_meas m) (MeasurableSet.univ_pi hs), eq, prod m s hs]

include prod in
theorem power_product (m : ℕ) :
    powerLaw η m = (Measure.pi (fun _ : Fin (m+1) => ν)).map (addPoints m) := by
  rw [← first_product ν η prod, Measure.map_map (addPoints_meas _) (first_meas _),
    ← sumAt_factor, powerLaw]

include prod in
theorem power_stationary (inv : MeasurePreserving (times a) ν ν) (m : ℕ) :
    MeasurePreserving (times a) (powerLaw η m) (powerLaw η m) := by
  let f := fun (x : Fin (m+1) → Point) i => times a (x i)
  have e : MeasurePreserving f (η.map (first m)) (η.map (first m)) := by
    rw [first_product ν η prod]
    exact measurePreserving_pi _ _ (f := fun _ : Fin (m+1) => times a) (fun _ => inv)
  have eq : times a ∘ sumAt m = addPoints m ∘ (f ∘ first m) := by
    funext x
    change times a (sumAt m x) = (addPoints m ∘ first m) (transform a x)
    rw [← sumAt_factor, transform_sum]
  refine ⟨measurable_times _, ?_⟩
  unfold powerLaw
  rw [Measure.map_map (measurable_times _) (measurable_sumAt _), eq,
    ← Measure.map_map (addPoints_meas _) (e.measurable.comp (first_meas m)),
    ← Measure.map_map e.measurable (first_meas m), e.map_eq,
    Measure.map_map (addPoints_meas _) (first_meas m), ← sumAt_factor]

#print axioms first_product
#print axioms power_product
#print axioms power_stationary
end HeavyCells
