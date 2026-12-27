import CodeSplit

/-! Bounded eventual block increments contradict a positive entropy rate. -/

open CircleDigits CircleRefinement CircleJoinings CylinderSpace MeasureTheory Real Filter
noncomputable section
namespace PredictionCost

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]

def nats (n : ℕ) : ℝ := circleH ha ν n * log a

omit [IsProbabilityMeasure ν] in
theorem nats_eq (n : ℕ) :
    nats ha ν n = ∑ i : Word a n,
      -(ν.real {x | cell ha n x = i} * log (ν.real {x | cell ha n x = i})) := by
  rw [nats, circleH, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => div_mul_cancel₀ _ (HeavyCells.log_positive ha).ne')

theorem nats_linear (j : ℕ) (hj : 0 < j) :
    (circleRate ha ν * log a) * j ≤ nats ha ν j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h : circleRate ha ν ≤ slope (circleH ha ν) i :=
    (lower_rate (circle_nonneg ha ν)).mp le_rfl i
  have e := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos i) : (0:ℝ) < ↑(i+1 : ℕ))).mp h
  rw [nats, mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (HeavyCells.log_positive ha).le

theorem no_small_increments (hp : 0 < circleRate ha ν)
    (h : ∀ n : ℕ, ∀ᶠ j : ℕ in atTop, nats ha ν (j+n) ≤ nats ha ν j + 7) :
    False := by
  let c := circleRate ha ν * log a
  have hc : 0 < c := mul_pos hp (HeavyCells.log_positive ha)
  obtain ⟨n,hn⟩ := exists_nat_gt (7/c)
  have gap : 0 < c*n - 7 := sub_pos.mpr ((div_lt_iff₀' hc).mp hn)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h n)
  let j := J+1
  have steps (k : ℕ) :
      nats ha ν (j + k*n) ≤ nats ha ν j + (k:ℝ)*7 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
      exact (hJ _ (show J ≤ j+k*n by dsimp [j]; omega)).trans (by linarith only [ih])
  obtain ⟨k,hk⟩ := exists_nat_gt (nats ha ν j / (c*n-7))
  have upper := (div_lt_iff₀ gap).mp hk
  have lower : c * (↑(j+k*n : ℕ) : ℝ) ≤ nats ha ν j + (k:ℝ)*7 :=
    (nats_linear ha ν _ (by dsimp [j]; omega)).trans (steps k)
  rw [Nat.cast_add, Nat.cast_mul] at lower
  nlinarith only [upper, lower, mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) j)]

#print axioms nats_eq
#print axioms nats_linear
#print axioms no_small_increments
end PredictionCost
