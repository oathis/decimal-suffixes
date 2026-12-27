import Reduction

namespace LTP

private def fiveWeight (s : Nat) : Nat := if good 5 s then W s else 0

/- Keep shorter suffixes such as 00003 in the five-place sum. They may occur
   at the end of longer numbers even though they are not five-digit numbers. -/
private theorem initial_counts :
    P 0 = 0 ∧ P 1 = 4 ∧ P 2 = 11 ∧ P 3 = 45 ∧ P 4 = 148 ∧
    total 100000 fiveWeight = 1278 := by
  native_decide

private theorem from_five {t : Nat} (ok : runCheck t = true) (k : Nat) :
    P (k+5) * 10000^k ≤ 1278 * 45397^k := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (P_le5 k)) ?_
  rw [← initial_counts.2.2.2.2.2, total_mul, total_mul]
  apply total_le
  intro s hs
  by_cases hg : good 5 s = true
  · rw [fiveWeight, ite_eq_left hg]
    exact weighted ok k 5 s (by decide) hs
  · rw [C_bad k 5 s hs hg, Nat.zero_mul]
    exact Nat.zero_le _

/-- The normalized upper bound is sharp at one digit, where exactly four
    numbers qualify. Powers are scaled to avoid any rounding. -/
theorem sharp_of_check {t : Nat} (ok : runCheck t = true) (n : Nat) :
    P n * 10000^(n-1) ≤ 4 * 45397^(n-1) := by
  match n with
  | 0 => rw [initial_counts.1]; decide
  | 1 => rw [initial_counts.2.1]; decide
  | 2 => rw [initial_counts.2.2.1]; decide
  | 3 => rw [initial_counts.2.2.2.1]; decide
  | 4 => rw [initial_counts.2.2.2.2.1]; decide
  | k+5 =>
    rw [show k+5-1 = k+4 by omega, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (from_five ok k)) (by omega)

#print axioms initial_counts
#print axioms sharp_of_check

end LTP
