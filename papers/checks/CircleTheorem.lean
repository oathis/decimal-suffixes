import LowerKS
import UpperKS
import QuotientPower

/-!
# Convolution on the quotient circle, with Kolmogorov–Sinai entropy

The entropy is defined by taking the supremum over finite measurable
observations. Dimensions use the metric on AddCircle 1 itself. Index m
denotes m+1 independent copies, so the sequence starts with one copy.
-/
open MeasureTheory CircleDigits CircleRefinement Filter Generator
open scoped Topology ENNReal
noncomputable section
namespace CircleTheorem

theorem generator {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
    (inv : MeasurePreserving (times a) ν ν) :
    KS ν (times a) = ENNReal.ofReal (circleRate ha ν * Real.log a) :=
  le_antisymm (Generator.upper ha ν inv) (Generator.lower ha ν)

open CircleQuotient
variable {a : ℕ} (ha : 2 ≤ a) (μ : Measure (AddCircle (1:ℝ))) [IsProbabilityMeasure μ]

theorem entropy_formula (inv : MeasurePreserving (fun x => a • x) μ μ) :
    KS μ (fun x => a • x) =
      ENNReal.ofReal (circleRate ha (μ.map wrap.symm) * Real.log a) := by
  let := unwrap_probability μ
  rw [← KS_eq μ a]
  apply generator
  refine ⟨measurable_times a,?_⟩
  rw [Measure.map_map (measurable_times _) wrap.symm.measurable,
    ← (unwrap_times a).comp_eq, ← Measure.map_map wrap.symm.measurable inv.measurable, inv.map_eq]

include ha in
theorem main (he : Ergodic (fun x => a • x) μ) (hp : 0 < KS μ (fun x => a • x)) :
    Tendsto (fun m => lower (power μ m)) atTop (𝓝 1) := by
  apply quotient_main ha μ he
  rw [entropy_formula ha μ he.toMeasurePreserving, ENNReal.ofReal_pos] at hp
  exact pos_of_mul_pos_left hp (Real.log_pos (Nat.one_lt_cast.mpr ha)).le

/- All objects expanded using only Lean and Mathlib. -/
include ha in
theorem explicit_main (he : Ergodic (fun x => a • x) μ)
    (hp : 0 < ⨆ (b : ℕ) (_ : 0 < b) (g : AddCircle (1:ℝ) → Fin b) (_ : Measurable g),
      ENNReal.ofReal (sInf (Set.range (fun n : ℕ =>
        (∑ w : Fin (n+1) → Fin b, (fun p : ℝ => -(p * Real.log p))
          (μ.real {x | (fun i : Fin (n+1) => g ((fun y => a • y)^[i.val] x)) = w}))
          / (↑(n+1:ℕ):ℝ))))) :
    Tendsto (fun m : ℕ =>
      let σ := (Measure.pi (fun _ : Fin (m+1) => μ)).map (fun x => ∑ i, x i)
      sInf {r : ℝ | ∃ E : Set (AddCircle (1:ℝ)), MeasurableSet E ∧ 0 < σ E ∧
        r = (dimH E).toReal}) atTop (𝓝 1) :=
  main ha μ he hp

#print axioms generator
#print axioms entropy_formula
#print axioms main
#print axioms explicit_main
end CircleTheorem
