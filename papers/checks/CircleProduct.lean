import CircleComponents

/-!
# Entropy rate of a law with independent canonical cells

The product hypothesis here is a finite family of equal-depth rectangle
identities for each m and n, on the actual circle partitions. These suffice
without an infinite product construction. The equal-mean statement for an
ergodic decomposition is a separate issue.
-/
open CircleDigits CircleArrays CircleRefinement MeasureTheory CylinderSpace
noncomputable section
namespace CircleJoinings

variable {a : ℕ}

def ProductCells (ha : 2 ≤ a) (ρ : Measure Point) (η : Measure Inputs) : Prop :=
  ∀ m n (j : Block a m n),
    η.real {x | circleBlock ha m n x = j} = ∏ i, ρ.real {x | cell ha n x = j i}

def summand (a : ℕ) (p : ℝ) := -(p * Real.log p) / Real.log a

theorem summand_mul (a : ℕ) (x y : ℝ) :
    summand a (x * y) = summand a x * y + x * summand a y := by
  by_cases hx : x = 0
  · simp [hx, summand]
  by_cases hy : y = 0
  · simp [hy, summand]
  unfold summand
  rw [Real.log_mul hx hy]
  ring

section Finite
variable {Y : Type} [Fintype Y] (p : Y → ℝ) (total : ∑ y, p y = 1)

include total in
theorem prod_normalized (k : ℕ) :
    ∑ j : Fin k → Y, ∏ i, p (j i) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin k => p)]
  simp [total]

include total in
theorem finite_additivity (a k : ℕ) :
    ∑ j : Fin k → Y, summand a (∏ i, p (j i)) = (k : ℝ) * ∑ y, summand a (p y) := by
  induction k with
  | zero => simp [summand]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Y)
    have h (x : Y) (j : Fin k → Y) : ∏ i, p (e (x,j) i) = p x * ∏ i, p (j i) := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [← Equiv.sum_comp e (fun j => summand a (∏ i, p (j i))), Fintype.sum_prod_type]
    simp only [h, summand_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      prod_normalized p total, mul_one, ih, ← Finset.sum_mul, total, one_mul]
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]

end Finite

variable (ha : 2 ≤ a) (ρ : Measure Point) [IsProbabilityMeasure ρ]

theorem cells_total (n : ℕ) :
    ∑ j : Word a n, ρ.real {x | cell ha n x = j} = 1 := by
  let E := fun j => {x | cell ha n x = j}
  have disj : ((Finset.univ : Finset (Word a n)) : Set (Word a n)).PairwiseDisjoint E := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij
      ((show cell ha n x = i from hi).symm.trans hj)
  have meas (j : Word a n) : MeasurableSet (E j) :=
    (measurableSet_singleton j).preimage ((continuous_symbol ha n).measurable.comp
      (measurable_encode ha))
  have cover : (⋃ i ∈ Finset.univ, E i) = Set.univ := by
    ext x
    exact iff_of_true (Set.mem_iUnion.mpr ⟨cell ha n x, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ _, rfl⟩⟩) trivial
  have u := measure_biUnion_finset (μ := ρ) disj (fun j _ => meas j)
  rw [cover, measure_univ] at u
  change ∑ j, (ρ (E j)).toReal = 1
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ← u, ENNReal.toReal_one]

theorem circle_nonneg (n : ℕ) : 0 ≤ circleH ha ρ n := by
  apply Finset.sum_nonneg
  intro j _
  exact ShannonTerm.term_ge ha (atom ρ (cell ha n) j)

variable (η : Measure Inputs)

theorem product_block (h : ProductCells ha ρ η) (m n : ℕ) :
    circleInputH ha η m n = (↑(m+1 : ℕ) : ℝ) * circleH ha ρ n := by
  unfold circleInputH circleH
  simp only [h m n]
  exact finite_additivity (fun j => ρ.real {x | cell ha n x = j}) (cells_total ha ρ n) a (m+1)

theorem product_rate (h : ProductCells ha ρ η) (m : ℕ) :
    circleInputRate ha η m = target ha ρ m := by
  have hp : (0 : ℝ) < ↑(m+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hn : ∀ n, 0 ≤ circleInputH ha η m n := by
    intro n
    rw [product_block ha ρ η h]
    exact mul_nonneg hp.le (circle_nonneg ha ρ n)
  have formula (v : ℝ) : v ≤ circleInputRate ha η m ↔ v ≤ target ha ρ m := by
    rw [circleInputRate, lower_rate hn, target, circleRate, ← div_le_iff₀' hp,
      lower_rate (circle_nonneg ha ρ)]
    apply forall_congr'
    intro n
    rw [slope, slope, product_block ha ρ η h, div_le_iff₀' hp, mul_div_assoc]
  exact le_antisymm ((formula _).mp le_rfl) ((formula _).mpr le_rfl)

#print axioms summand_mul
#print axioms prod_normalized
#print axioms finite_additivity
#print axioms cells_total
#print axioms circle_nonneg
#print axioms product_block
#print axioms product_rate
end CircleJoinings
