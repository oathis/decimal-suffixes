import ExtensionLaw
import ExtensionErgodic

/-!
# An invertible ergodic extension of the circle map

The path law is supported on genuine trajectories. To obtain an exact
factor identity at every point without changing that law, we send all
invalid paths to the fixed point zero. Invalidity is invariant under the
two-sided shift.
-/

open MeasureTheory Filter CircleDigits
noncomputable section
namespace CircleExtension

def valid (a : ℕ) : Set (ℤ → Point) := {x | ∀ i : ℤ, x (i+1) = times a (x i)}

theorem valid_meas (a : ℕ) : MeasurableSet (valid a) := by
  have he : valid a = ⋂ i : ℤ, {x : ℤ → Point | x (i+1) = times a (x i)} := by
    ext x
    simp [valid]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply _)
    ((measurable_times a).comp (measurable_pi_apply i))

theorem valid_shift (a : ℕ) (x : ℤ → Point) : leftShift x ∈ valid a ↔ x ∈ valid a := by
  constructor
  · intro h i
    have he := h (i-1)
    change x (i-1+1+1) = times a (x (i-1+1)) at he
    rwa [sub_add_cancel] at he
  · intro h i
    exact h (i + 1)

open scoped Classical in
def observe (a : ℕ) (x : ℤ → Point) : Point :=
  if x ∈ valid a then x 0 else reduce 0

theorem observe_meas (a : ℕ) : Measurable (observe a) := by
  classical
  exact Measurable.ite (valid_meas a) (measurable_pi_apply 0) measurable_const

theorem observe_shift (a : ℕ) (x : ℤ → Point) :
    observe a (leftShift x) = times a (observe a x) := by
  classical
  by_cases hx : x ∈ valid a
  · rw [observe, observe, ite_eq_left ((valid_shift a x).mpr hx), ite_eq_left hx]
    exact hx 0
  · rw [observe, observe, ite_eq_right (mt (valid_shift a x).mp hx), ite_eq_right hx, times]
    simp [reduce]

theorem exists_extension {a : ℕ} (ν : Measure Point) [IsProbabilityMeasure ν]
    (he : Ergodic (times a) ν) :
    ∃ (Θ : Type) (_m : MeasurableSpace Θ) (κ : Measure Θ) (_i : IsProbabilityMeasure κ)
      (T : Θ ≃ᵐ Θ) (X : Θ → Point), Ergodic T κ ∧ MeasurePreserving X κ ν ∧
      ∀ θ, X (T θ) = times a (X θ) := by
  obtain ⟨κ, hκ, hproj⟩ := exists_path_law ν he.toMeasurePreserving
  have hzero := marginal ν κ hproj he.toMeasurePreserving 0
  have horbit := trajectories ν κ hproj
  have hT := stationary ν κ hproj he.toMeasurePreserving
  have hE := shift_ergodic ν he κ leftShift hT (fun _ _ => rfl) hzero horbit
  refine ⟨ℤ → Point, inferInstance, κ, hκ, leftShift, observe a, hE,
    hzero.congr (observe_meas a) ?_, observe_shift a⟩
  filter_upwards [horbit] with x hx
  exact (ite_eq_left (show x ∈ valid a from hx)).symm

#print axioms valid_meas
#print axioms valid_shift
#print axioms observe_shift
#print axioms exists_extension
end CircleExtension
