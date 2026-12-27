import RealCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Vanishing logarithmic growth per decimal digit

The logarithm includes 1 so the formula covers empty widths. We first
separate the order-limit argument from the logarithmic estimate. The
applications to the actual counts depend on SieveConclusion.Inputs ℝ.
-/

namespace DecimalTransfer
open Filter
open scoped Topology

/-- An arbitrarily small positive linear slope, with an intercept allowed
to depend on that slope, suffices for the normalized limit. -/
theorem limit_of_linear_bounds (u : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ u n)
    (bounds : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ n : ℕ, u n ≤ K + (n : ℝ) * δ) :
    Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have half : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := bounds (ε/2) half
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (ε/2))
  refine ⟨N+1, ?_⟩
  intro n hn
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_succ_le (Nat.le_trans
    (Nat.succ_le_succ (Nat.zero_le N)) hn))
  have nk : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hn)
  have small : K < (n : ℝ) * (ε/2) := (div_lt_iff₀ half).mp (hN.trans_le nk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (nonneg n) pos.le), div_lt_iff₀ pos]
  calc
    _ ≤ K + (n : ℝ) * (ε/2) := hK n
    _ < (n : ℝ) * (ε/2) + (n : ℝ) * (ε/2) := add_lt_add_left small _
    _ = ε * (n : ℝ) := by rw [← mul_add, add_halves, mul_comm]

/-- Any count satisfying the all-ε exponential bound has zero logarithmic
growth per digit. Enlarging C to 1+C absorbs the extra 1 in the logarithm. -/
theorem log_limit_of_bounds (P : ℕ → ℕ)
    (bounds : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, (P n : ℝ) ≤ C * (1+δ)^n) :
    Tendsto (fun n : ℕ => Real.log (1 + (P n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  apply limit_of_linear_bounds (fun n => Real.log (1 + (P n : ℝ)))
  · intro n
    exact Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro δ hδ
    obtain ⟨C, hC, h⟩ := bounds δ hδ
    refine ⟨Real.log (1+C), ?_⟩
    intro n
    have hr : 0 < 1+δ := add_pos zero_lt_one hδ
    have hC' : 0 < 1+C := add_pos zero_lt_one hC
    have hg : 1 ≤ (1+δ)^n := one_le_pow₀ (le_add_of_nonneg_right hδ.le)
    have hp : 0 < 1 + (P n : ℝ) :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hb : 1 + (P n : ℝ) ≤ (1+C) * (1+δ)^n := by
      rw [add_mul, one_mul]
      exact add_le_add hg (h n)
    have hs : Real.log (1+δ) ≤ δ := Real.log_one_add_le_self (neg_one_lt_zero.trans hδ)
    calc
      _ ≤ Real.log ((1+C) * (1+δ)^n) := Real.log_le_log hp hb
      _ = Real.log (1+C) + (n : ℝ) * Real.log (1+δ) := by
        rw [Real.log_mul hC'.ne' (pow_pos hr n).ne', Real.log_pow]
      _ ≤ Real.log (1+C) + (n : ℝ) * δ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

/-- Conditional logarithmic form of the width-by-width bound of paper A. -/
theorem log_count (H : SieveConclusion.Inputs ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + (decimalCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  log_limit_of_bounds decimalCount (real_count H)

/-- Conditional logarithmic form for all positive widths through n. -/
theorem log_cumulative (H : SieveConclusion.Inputs ℝ) :
    Tendsto (fun n : ℕ => Real.log (1 + (cumulativeCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  log_limit_of_bounds cumulativeCount (real_cumulative H)

#print axioms limit_of_linear_bounds
#print axioms log_limit_of_bounds
#print axioms log_count
#print axioms log_cumulative

end DecimalTransfer

