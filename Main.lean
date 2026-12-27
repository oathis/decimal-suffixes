import Sharp
import MathBridge
import Finite
import Barrier

namespace LTP

/-- Count positive integers of exactly n digits, including internal zeroes. -/
theorem decimal_bound (n : Nat) :
    (decimalCount n : Rat) ≤ 4 * (45397 / 10000 : Rat)^(n-1) := by
  rw [decimalCount_eq_P]
  exact rational_bound_of_scaled (P n) (n-1) (sharp_of_check checked n)

theorem sharp_at_one : decimalCount 1 = 4 := by
  rw [decimalCount_eq_P]
  decide +kernel

/-- Bounds on sieve walks only. The left inequality is not a lower bound for primes. -/
theorem sieve_bracket (k x : Nat) (hk : 20 ≤ k) (hx : x < q) :
    F k x * 45395 ≤ F (k+1) x * 10000 ∧ F (k+1) x * 10000 ≤ F k x * 45397 := by
  have h := checked
  unfold runCheck at h
  exact (propagate 20 ((Bool.and_eq_true _ _).mp h).2 k hk x hx).symm

#print decimalCount
#check decimal_bound
#check sharp_at_one
#check sieve_bracket
#print Block.Phi
#print Block.hits
#check Block.endpoint_barrier
#print axioms decimalCount_eq_P
#print axioms F_bound_of_check
#print axioms decimal_bound
#print axioms sharp_at_one
#print axioms sieve_bracket
#print axioms Block.endpoint_barrier

end LTP
