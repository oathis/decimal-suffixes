import ShiftSpace

/-!
# Maximal entropy under invariant splitting

A binary mixture contributes at most the entropy of its two mixing
weights beyond the weighted sum of component entropies. Passing to
arbitrarily large multiples eliminates this fixed overhead. A deficit
in one component at a single block length would then force the other
component to exceed the maximum at every length.
-/

noncomputable section
open MeasureTheory Finset Real ActualDigits DigitReversal DecimalSmoothing
namespace PathSource.Split

private theorem atom {p x m : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (small : p*x ≤ m) :
    -(p*x*log m) ≤ p * (-(x*log x)) - (p*log p)*x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have z := mul_pos hp h
  have e := mul_le_mul_of_nonneg_left (log_le_log z small) z.le
  rw [log_mul hp.ne' h.ne'] at e
  linarith only [e]

theorem binary {N : ℕ} (P Q R : Fin N → ℝ)
    (pn : ∀ i, 0 ≤ P i) (qn : ∀ i, 0 ≤ Q i)
    (pt : ∑ i, P i = 1) (qt : ∑ i, Q i = 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (mix : ∀ i, R i = p*P i + q*Q i) :
    PrefixTree.H R ≤ p * PrefixTree.H P + q * PrefixTree.H Q -
      (p*log p + q*log q) := by
  unfold PrefixTree.H
  calc
    _ ≤ ∑ i, ((p * (-(P i * log (P i))) - (p*log p)*P i) +
         (q * (-(Q i * log (Q i))) - (q*log q)*Q i)) := by
      apply sum_le_sum
      intro i _
      have e := atom hp (pn i) ((le_add_of_nonneg_right (mul_nonneg hq.le (qn i))).trans_eq
        (mix i).symm)
      have f := atom hq (qn i) ((le_add_of_nonneg_left (mul_nonneg hp.le (pn i))).trans_eq
        (mix i).symm)
      apply le_trans _ (add_le_add e f)
      rw [mix]
      exact le_of_eq (by ring)
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, pt, qt]
      ring

variable {μ ν ξ : Measure Seq} {M : Marking} {h p q : ℝ}

theorem block_mix [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hp : 0 < p) (hq : 0 < q)
    (mix : ∀ E, MeasurableSet E → μ.real E = p*ν.real E + q*ξ.real E) (n : ℕ) :
    blockH μ n ≤ p * blockH ν n + q * blockH ξ n - (p*log p + q*log q) := by
  let P := law ten ν S digit digit_meas n
  let Q := law ten ξ S digit digit_meas n
  refine binary P.p Q.p _ P.nn Q.nn P.total Q.total hp hq ?_
  intro i
  exact mix _ ((measurableSet_singleton i).preimage (U_measurable S digit ten digit_meas n))

theorem multiple [IsProbabilityMeasure ν] (stat : MeasurePreserving S ν ν) (n k : ℕ) :
    blockH ν (k*n) ≤ (k:ℝ) * blockH ν n := by
  have hz : blockH ν 0 = 0 := H_zero ten ν S digit digit_meas
  have sub := ChosenScales.subadd hz
    (fun i => concave_of_stationary ten ν S digit digit_meas i stat)
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (sub _ _).trans (add_le_add ih le_rfl)

/-- At each fixed length the weighted mean of the two block entropies
already dominates the common lower rate. -/
theorem remove_cost [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hh : high μ h) (hs : MeasurePreserving S ν ν) (ht : MeasurePreserving S ξ ξ)
    (hp : 0 < p) (hq : 0 < q)
    (mix : ∀ E, MeasurableSet E → μ.real E = p*ν.real E + q*ξ.real E) (n : ℕ) :
    (n:ℝ)*h ≤ p * blockH ν n + q * blockH ξ n := by
  by_contra! gap
  have pos := sub_pos.mpr gap
  obtain ⟨k,hk⟩ := exists_nat_gt ((-(p*log p + q*log q)) /
    ((n:ℝ)*h - (p * blockH ν n + q * blockH ξ n)))
  have lower := (hh (k*n)).trans (block_mix hp hq mix (k*n))
  rw [Nat.cast_mul] at lower
  linarith only [(div_lt_iff₀ pos).mp hk, lower,
    mul_le_mul_of_nonneg_left (multiple hs n k) hp.le,
    mul_le_mul_of_nonneg_left (multiple ht n k) hq.le]

theorem component [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hh : high μ h) (hn : legal M ν) (hx : legal M ξ)
    (max : ∀ r, high ξ r → r ≤ h) (hp : 0 < p) (hq : 0 < q) (one : p + q = 1)
    (mix : ∀ E, MeasurableSet E → μ.real E = p*ν.real E + q*ξ.real E) :
    high ν h := by
  intro n
  by_cases h0 : n = 0
  · subst n
    rw [Nat.cast_zero, zero_mul]
    exact (show blockH ν 0 = 0 from H_zero ten ν S digit digit_meas).symm.le
  have den := mul_pos hq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
  have high_x : high ξ (((n:ℝ)*h - p * blockH ν n) / (q * n)) := by
    intro m
    rw [← mul_div_assoc, div_le_iff₀ den]
    have b := remove_cost hh hn.1 hx.1 hp hq mix (m*n)
    have x := multiple hx.1 m n
    rw [Nat.mul_comm n m] at x
    rw [Nat.cast_mul] at b
    linarith only [b, mul_le_mul_of_nonneg_left (multiple hn.1 n m) hp.le,
      mul_le_mul_of_nonneg_left x hq.le]
  apply le_of_mul_le_mul_left _ hp
  linarith only [(div_le_iff₀ den).mp (max _ high_x), congrArg (fun t => t * n * h) one]

#print axioms binary
#print axioms component
end PathSource.Split
