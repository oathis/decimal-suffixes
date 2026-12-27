import CellBlocks

/-! The canonical digit partition gives the lower bound on the supremum
of partition rates. Equality of its finite name fibers with digit cells
is pointwise, also at the endpoints of the half-open cells. -/

open MeasureTheory CircleDigits CircleRefinement HeavyCells CylinderSpace
noncomputable section
namespace Generator

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]

def firstDigit (x : Point) : Fin a := encode ha x 0

theorem firstDigit_meas : Measurable (firstDigit ha) :=
  (measurable_pi_apply 0).comp (measurable_encode ha)

theorem name_iff (n : ℕ) (x y : Point) :
    names (times a) (firstDigit ha) n x = names (times a) (firstDigit ha) n y ↔
      cell ha n x = cell ha n y := by
  rw [cell, cell, symbol_eq ha n, funext_iff]
  simp only [names, firstDigit, advance, Nat.zero_add]
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i.val i.isLt⟩

theorem firstDigit_entropy (n : ℕ) :
    entropy ν (names (times a) (firstDigit ha) n) = circleH ha ν n * Real.log a := by
  rw [← cell_entropy, entropy_integral ν _ (names_meas _ _ (measurable_times a)
    (firstDigit_meas ha) n), entropy_integral ν _ (meas_cell ha n)]
  simp only [name_iff]

theorem firstDigit_rate :
    partitionRate ν (times a) (firstDigit ha) = circleRate ha ν * Real.log a := by
  have p := Real.log_pos (Nat.one_lt_cast.mpr ha)
  have h (n : ℕ) :
      slope (fun j => entropy ν (names (times a) (firstDigit ha) j)) n =
      slope (circleH ha ν) n * Real.log a := by
    simp only [CylinderSpace.slope,firstDigit_entropy]
    exact mul_div_right_comm _ _ _
  have nn := fun j => entropy_nn ν (names (times a) (firstDigit ha) j)
  apply le_antisymm
  · apply (div_le_iff₀ p).mp
    apply (lower_rate (circle_nonneg ha ν)).mpr
    intro n
    rw [div_le_iff₀ p, ← h]
    exact (lower_rate nn).mp le_rfl n
  · apply (lower_rate nn).mpr
    intro n
    rw [h]
    exact mul_le_mul_of_nonneg_right ((lower_rate (circle_nonneg ha ν)).mp le_rfl n) p.le

theorem lower : ENNReal.ofReal (circleRate ha ν * Real.log a) ≤ KS ν (times a) := by
  rw [← firstDigit_rate]
  exact partition_le ν (times a) (firstDigit ha) (by omega) (firstDigit_meas ha)

#print axioms name_iff
#print axioms firstDigit_rate
#print axioms lower
end Generator
