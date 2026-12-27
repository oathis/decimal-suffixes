import SmoothOffsets

/-!
# Double counting bad starts across the retained copies

A start is bad precisely when a strict majority of the individual
variance tests fail. Count the failed tests first by start, then by copy.
No independence assumptions are needed.
-/

noncomputable section
open Finset
namespace SmoothOffsets

def majority {k : ℕ} (b : Fin k → Bool) : Bool :=
  decide (k < 2 * (univ.filter (fun i => b i)).card)

theorem majority_count {k : ℕ} (b : Fin k → Bool) :
    (k:ℝ) * (if majority b then 1 else 0) ≤
    (2:ℝ) * ∑ i, (if b i then (1:ℝ) else 0) := by
  rw [sum_boole]
  by_cases h : majority b = true
  · rw [ite_eq_left h, mul_one]
    have hlt : k < 2 * (univ.filter (fun i => b i)).card := of_decide_eq_true h
    exact_mod_cast hlt.le
  · rw [ite_eq_right h, mul_zero]
    exact mul_nonneg two_pos.le (Nat.cast_nonneg _)

theorem badCount {n k : ℕ} {ε : ℝ} (hk : 0 < k) (b : ℕ → Fin k → Bool)
    (each : ∀ i, (((range n).filter (fun j => b j i)).card : ℝ) ≤ ε * n) :
    (((range n).filter (fun j => majority (b j))).card : ℝ) ≤ 2*ε*n := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hk)
  rw [← sum_boole, mul_sum]
  apply (sum_le_sum (s:=range n) (fun j _ => majority_count (b j))).trans
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ (2:ℝ) * ∑ _i : Fin k, ε * n := by
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply sum_le_sum
      intro i _
      rw [sum_boole]
      exact each i
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]; ring

#print axioms badCount
end SmoothOffsets
