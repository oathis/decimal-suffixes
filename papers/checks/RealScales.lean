import EntropyScales
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

/-!
# The scale choice over ℝ

Use the actual normalized dyadic block entropies H(2^j)/2^j. Nonnegativity
and subadditivity of the input block entropies suffice. The marked set is
encoded by A. Its reciprocal divergence and the eventual interval geometry
are hypotheses. No estimate of entropy convergence is required.
-/
namespace EntropyScales
open SparseSelection

/-- Rational density gives an arbitrarily tight upper approximation in ℝ. -/
noncomputable def realComparison : RationalComparison ℝ where
  embed := fun q => (q : ℝ)
  zero := Rat.cast_zero
  add := Rat.cast_add
  order := fun _ _ => Rat.cast_le
  approx := by
    intro x ε hε
    have e : 0 < (ε : ℝ) := Rat.cast_pos.mpr hε
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right x e)
    exact ⟨q, hq.le, hq'.le⟩

/-- Normalized entropy at width W_j = 2^j. -/
noncomputable def dyadic (H : ℕ → ℝ) (j : ℕ) : ℝ := H (2^j) / (2 : ℝ)^j

/-- Adjacent-block mutual information divided by the width. -/
noncomputable def normalizedInfo (H : ℕ → ℝ) (j : ℕ) : ℝ :=
  (2 * H (2^j) - H (2 * 2^j)) / (2 : ℝ)^j

theorem dyadicInfo (H : ℕ → ℝ) (j : ℕ) :
    info (dyadic H) j = normalizedInfo H j := by
  unfold info dyadic normalizedInfo
  rw [pow_succ' (2 : ℕ), pow_succ (2 : ℝ), div_mul_eq_div_div,
    add_halves, sub_div, two_mul (H (2^j)), add_div]

theorem dyadicNonneg {H : ℕ → ℝ} (h : ∀ n, 0 ≤ H n) (j : ℕ) :
    0 ≤ dyadic H j := div_nonneg (h _) (pow_pos zero_lt_two j).le

theorem infoNonneg {H : ℕ → ℝ} (sub : ∀ m n, H (m+n) ≤ H m + H n) (j : ℕ) :
    0 ≤ normalizedInfo H j := by
  apply div_nonneg _ (pow_pos zero_lt_two j).le
  rw [two_mul, two_mul]
  exact sub_nonneg.mpr (sub _ _)

theorem dyadicDecrease {H : ℕ → ℝ} (sub : ∀ m n, H (m+n) ≤ H m + H n) (j : ℕ) :
    dyadic H (j+1) ≤ dyadic H j := by
  have h := infoNonneg sub j
  rw [← dyadicInfo, info, sub_nonneg, ← two_mul, ← two_mul] at h
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp h

/-- The real reciprocal sum through the integers strictly below n. -/
noncomputable def reciprocalSum (A : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range n, if A p then 1 / (p : ℝ) else 0

theorem reciprocalSum_cast (A : ℕ → Bool) (n : ℕ) :
    ((partialSum (reciprocal A) n : ℚ) : ℝ) = reciprocalSum A n := by
  unfold reciprocalSum
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, Rat.cast_add, ih, Finset.sum_range_succ, reciprocal]
    split <;> simp

theorem reciprocalDivergence {A : ℕ → Bool}
    (diverge : ∀ B : ℝ, ∃ n, B < reciprocalSum A n) :
    ∀ B : ℚ, ∃ n, B < partialSum (reciprocal A) n := by
  intro B
  obtain ⟨n, hn⟩ := diverge (B : ℝ)
  rw [← reciprocalSum_cast] at hn
  exact ⟨n, Rat.cast_lt.mp hn⟩

/-- N_j/X_j in real arithmetic, with [X_j,2X_j] closed at both ends. -/
noncomputable def realDensity (A : ℕ → Bool) (X : ℕ → ℕ) (j : ℕ) : ℝ :=
  (countFrom A (X j) (X j+1) : ℝ) / (X j : ℝ)

theorem density_cast (A : ℕ → Bool) (X : ℕ → ℕ) (j : ℕ) :
    (density A X j : ℝ) = realDensity A X j := by
  unfold density realDensity
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- Real-valued scale selection for the entropy data of Section 3.
The strict comparison supplies a quantitative bound indexed by i. -/
theorem realGoodScales (H : ℕ → ℝ) (h0 : ∀ n, 0 ≤ H n)
    (sub : ∀ m n, H (m+n) ≤ H m + H n)
    (A : ℕ → Bool) (X : ℕ → ℕ) (J : ℕ) (hJ : 2 ≤ J)
    (hx : ∀ j, J ≤ j → 0 < X j)
    (rise : ∀ j, J ≤ j → X j < X (j+1))
    (cover : ∀ j, J ≤ j → X (j+1) ≤ 2 * X j)
    (diverge : ∀ B : ℝ, ∃ n, B < reciprocalSum A n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, J ≤ f i ∧
      1 / (f i : ℝ)^2 ≤ realDensity A X (f i) ∧ 0 < realDensity A X (f i) ∧
      0 ≤ normalizedInfo H (f i) / realDensity A X (f i) ∧
      normalizedInfo H (f i) / realDensity A X (f i) < 1 / ((i : ℝ)+1) := by
  obtain ⟨f, inc, selected⟩ := eventualGoodScales realComparison (dyadic H)
    (dyadicNonneg h0) (dyadicDecrease sub) A X J hJ hx rise cover (reciprocalDivergence diverge)
  refine ⟨f, fun _ _ hij => inc _ _ hij, ?_⟩
  intro i
  obtain ⟨start, cutoff, pos, bound⟩ := selected i
  have hd : 0 < realDensity A X (f i) := by
    rw [← density_cast]
    exact Rat.cast_pos.mpr pos
  refine ⟨start, ?_, hd, div_nonneg (infoNonneg sub _) hd.le, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr cutoff
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, density_cast, ← sq] at h
    exact h
  · change info (dyadic H) (f i) < ((density A X (f i) / ((i+1 : ℕ) : ℚ) : ℚ) : ℝ) at bound
    rw [dyadicInfo, Rat.cast_div, density_cast, Rat.cast_natCast, Nat.cast_add, Nat.cast_one] at bound
    have hi : 0 < (i : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    rw [div_lt_div_iff₀ hd hi, one_mul]
    exact (lt_div_iff₀ hi).mp bound

/-- Explicit ε form of convergence to zero. The nonnegative ratio is
bounded at every selected scale, not merely along another subsequence. -/
theorem realScaleLimit (H : ℕ → ℝ) (h0 : ∀ n, 0 ≤ H n)
    (sub : ∀ m n, H (m+n) ≤ H m + H n)
    (A : ℕ → Bool) (X : ℕ → ℕ) (J : ℕ) (hJ : 2 ≤ J)
    (hx : ∀ j, J ≤ j → 0 < X j)
    (rise : ∀ j, J ≤ j → X j < X (j+1))
    (cover : ∀ j, J ≤ j → X (j+1) ≤ 2 * X j)
    (diverge : ∀ B : ℝ, ∃ n, B < reciprocalSum A n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, J ≤ f i ∧ 1 / (f i : ℝ)^2 ≤ realDensity A X (f i) ∧
        0 < realDensity A X (f i)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i, k ≤ i →
        0 ≤ normalizedInfo H (f i) / realDensity A X (f i) ∧
        normalizedInfo H (f i) / realDensity A X (f i) < ε := by
  obtain ⟨f, inc, selected⟩ := realGoodScales H h0 sub A X J hJ hx rise cover diverge
  refine ⟨f, inc, ?_, ?_⟩
  · intro i
    obtain ⟨start, cutoff, pos, _⟩ := selected i
    exact ⟨start, cutoff, pos⟩
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1/ε)
    refine ⟨k, ?_⟩
    intro i hi
    obtain ⟨_, _, _, nonneg, bound⟩ := selected i
    refine ⟨nonneg, lt_trans bound ?_⟩
    have hg : 1 / ε < (i : ℝ) + 1 :=
      hk.trans_le ((Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one))
    rw [div_lt_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one), mul_comm ε]
    exact (div_lt_iff₀ hε).mp hg

#print axioms realComparison
#print axioms dyadicInfo
#print axioms dyadicDecrease
#print axioms realGoodScales
#print axioms realScaleLimit

end EntropyScales

