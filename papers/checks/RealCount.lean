import SieveConclusion
import ActualPrimes
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Real exponential bounds for decimal suffix primes

This file converts the cofinal rational bases of DecimalTransfer to every
real base 1 + ε > 1. The two conclusions from SieveConclusion.Inputs remain
conditional on the analytic and probabilistic hypotheses in that interface.
The cumulative count includes exactly widths 1 through n.
-/

namespace DecimalTransfer

/-- A finite test at each cofinal rational base suffices for the bound
at any prescribed real base. The constant is independent of the width. -/
theorem real_bound_of_tests (tests : Sieve.FiniteTests) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (decimalCount n : ℝ) ≤ C * (1+ε)^n := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / ε)
  have hbR : 0 < (b : ℝ) := (one_div_pos.mpr hε).trans hb
  have hbase : (b : ℝ) + 1 ≤ (1+ε) * (b : ℝ) := by
    rw [add_mul, one_mul, mul_comm ε]
    exact add_le_add le_rfl ((div_lt_iff₀ hε).mp hb).le
  obtain ⟨D, hD⟩ := prime_suffix_bound tests b (Nat.cast_pos.mp hbR)
  refine ⟨(D : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one, ?_⟩
  intro n
  have hnat : ((decimalCount n * b^n : ℕ) : ℝ) ≤ ((D * (b+1)^n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hD n)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hnat
  apply (mul_le_mul_iff_left₀ (pow_pos hbR n)).mp
  calc
    _ ≤ (D : ℝ) * ((b : ℝ) + 1)^n := hnat
    _ ≤ (D : ℝ) * ((1+ε) * (b : ℝ))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_pos hbR zero_lt_one).le hbase n)
        (Nat.cast_nonneg D)
    _ ≤ ((D : ℝ) + 1) * ((1+ε) * (b : ℝ))^n :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (pow_pos (mul_pos (add_pos zero_lt_one hε) hbR) n).le
    _ = ((D : ℝ) + 1) * (1+ε)^n * (b : ℝ)^n := by rw [mul_pow, mul_assoc]

/-- The real ε statement for the count defined with Nat.Prime. -/
theorem real_count (H : SieveConclusion.Inputs ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (decimalCount n : ℝ) ≤ C * (1+ε)^n :=
  real_bound_of_tests (SieveConclusion.finiteTests H) ε hε

/-- Number of prime-suffix integers of positive width at most n. -/
noncomputable def cumulativeCount (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, decimalCount (i+1)

/-- Sum the width bounds by induction, with explicit constant C(1+ε)/ε. -/
theorem cumulative_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h : ∀ n : ℕ, (decimalCount n : ℝ) ≤ C * (1+ε)^n) (n : ℕ) :
    (cumulativeCount n : ℝ) ≤ (C * (1+ε) / ε) * (1+ε)^n := by
  let K := C * (1+ε) / ε
  have hK : 0 < K := div_pos (mul_pos hC (add_pos zero_lt_one hε)) hε
  have hstep : K * ε = C * (1+ε) := div_mul_cancel₀ _ hε.ne'
  change (cumulativeCount n : ℝ) ≤ K * (1+ε)^n
  induction n with
  | zero => simpa [cumulativeCount] using hK.le
  | succ n ih =>
    have add : cumulativeCount (n+1) = cumulativeCount n + decimalCount (n+1) :=
      Finset.sum_range_succ (fun i => decimalCount (i+1)) n
    rw [add, Nat.cast_add]
    calc
      _ ≤ K * (1+ε)^n + C * (1+ε)^(n+1) := add_le_add ih (h (n+1))
      _ = K * (1+ε)^n + C * (1+ε) * (1+ε)^n := by rw [pow_succ', mul_assoc C]
      _ = (K + K * ε) * (1+ε)^n := by rw [add_mul, hstep]
      _ = K * (1+ε)^(n+1) := by rw [pow_succ', ← mul_assoc, mul_add, mul_one]

/-- Conditional cumulative version for every positive real ε. -/
theorem real_cumulative (H : SieveConclusion.Inputs ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (cumulativeCount n : ℝ) ≤ K * (1+ε)^n := by
  obtain ⟨C, hC, h⟩ := real_count H ε hε
  exact ⟨C * (1+ε) / ε, div_pos (mul_pos hC (add_pos zero_lt_one hε)) hε,
    cumulative_bound hC hε h⟩

#print axioms real_bound_of_tests
#print axioms real_count
#print axioms cumulative_bound
#print axioms real_cumulative

end DecimalTransfer

