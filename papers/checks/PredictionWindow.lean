import PredictionCost

/-!
# A prediction window and its fallback cost

A prediction to within one cell leaves at most five nearby labels.
The other labels receive uniform weight, with a logarithmic penalty.
The constant six will be divided by an arbitrary block length.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real HeavyCells
open scoped Topology
noncomputable section
namespace PredictionCost
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

variable {a : ℕ} (ha : 2 ≤ a)

def near (N : ℕ) (z : ℝ) : Finset ℕ := Icc (⌊(N:ℝ)*z⌋₊ - 2) (⌊(N:ℝ)*z⌋₊ + 2)

def guess (N : ℕ) (z : ℝ) (i : Fin N) : ℝ :=
  (if i.val ∈ near N z then 1 else 0) + (N:ℝ)⁻¹

theorem guess_pos (N : ℕ) (z : ℝ) (i : Fin N) : 0 < guess N z i := by
  have p : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  unfold guess
  split <;> positivity

theorem guess_size (N : ℕ) (z : ℝ) : ∑ i, guess N z i ≤ 6 := by
  have count : (univ.filter (fun i : Fin N => i.val ∈ near N z)).card ≤ 5 := by
    refine le_trans (card_le_card_of_injOn Fin.val (t := near N z)
      (fun i hi => (mem_filter.mp hi).2) (fun i _ j _ h => Fin.ext h)) ?_
    rw [near, Nat.card_Icc]
    omega
  simp only [guess, sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h : (N:ℝ) * (N:ℝ)⁻¹ ≤ 1 := by
    by_cases hz : (N:ℝ) = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ hz]
  exact (add_le_add (Nat.cast_le.mpr count) h).trans (by norm_num)

theorem nearby (n : ℕ) (z : ℝ) (y : Point)
    (h : (↑(a^n : ℕ) : ℝ) * |y.val - z| ≤ 1) :
    (cell ha n y).val ∈ near (a^n) z := by
  let N := (a^n : ℕ)
  let i := (cell ha n y).val
  have hp := power_pos ha n
  have he : (N:ℝ) * y.val = i + ((times a)^[n] y).val := by
    unfold N i
    rw [Nat.cast_pow]
    exact circle_digits ha n y
  have hy := ((times a)^[n] y).property
  have h1 : (i:ℝ) < (N:ℝ)*z + 2 := by
    linarith only [he,hy.1,h,mul_le_mul_of_nonneg_left (le_abs_self (y.val-z)) hp.le]
  have h2 : (N:ℝ)*z < i + (2:ℝ) := by
    linarith only [he,hy.2,h,mul_le_mul_of_nonneg_left (neg_le_abs (y.val-z)) hp.le]
  have u : i < ⌊(N:ℝ)*z⌋₊ + 3 := by
    exact_mod_cast (show (i:ℝ) < (⌊(N:ℝ)*z⌋₊:ℝ) + 3 by linarith [Nat.lt_floor_add_one ((N:ℝ)*z)])
  have l : ⌊(N:ℝ)*z⌋₊ ≤ i + 2 := by
    rcases le_total 0 ((N:ℝ)*z) with h3|h3
    · exact_mod_cast (Nat.floor_le h3).trans h2.le
    · rw [Nat.floor_of_nonpos h3]; omega
  change i ∈ Icc (⌊(N:ℝ)*z⌋₊ - 2) (⌊(N:ℝ)*z⌋₊ + 2)
  rw [mem_Icc]
  omega

def charge (N : ℕ) : ℝ := log (N:ℝ) * N

theorem guess_bound (n : ℕ) (z : ℝ) (y : Point) :
    -log (guess (a^n) z (cell ha n y)) ≤ charge (a^n) * |y.val - z| := by
  let N := (a^n : ℕ)
  have hp := power_pos ha n
  have hn : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N from
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.cast_pos.mp hp))))
  have le : (N:ℝ)⁻¹ ≤ guess N z (cell ha n y) := by
    unfold guess
    exact le_add_of_nonneg_left (by split <;> norm_num)
  rw [charge,mul_assoc]
  by_cases h : (N:ℝ) * |y.val - z| ≤ 1
  · have he : 1 ≤ guess N z (cell ha n y) := by
      rw [guess,ite_eq_left (nearby ha n z y h)]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hp.le)
    exact (neg_nonpos.mpr (log_nonneg he)).trans
      (mul_nonneg hn (mul_nonneg hp.le (abs_nonneg _)))
  · have cmp := log_le_log (inv_pos.mpr hp) le
    rw [log_inv] at cmp
    exact (neg_le.mp cmp).trans (le_mul_of_one_le_right hn (le_of_not_ge h))

#print axioms guess_pos
#print axioms guess_size
#print axioms nearby
#print axioms guess_bound
end PredictionCost
