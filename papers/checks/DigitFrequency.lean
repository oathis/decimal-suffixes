import SieveConclusion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The frequency step from stationary two-point data

The only long-range input is the one-event Cesàro correlation conclusion
of ergodicity. Correlations at individual lags need not tend to zero.
The argument is uniform over the starting positions of consecutive windows.
-/
open SieveConclusion Finset
open scoped Topology
noncomputable section
namespace DigitFrequency

variable {α : Type}

theorem expect_sum (P : Law ℝ α) (f : ℕ → α → ℝ) (n : ℕ) :
    P.E (fun x => ∑ i ∈ range n, f i x) = ∑ i ∈ range n, P.E (f i) := by
  induction n with
  | zero => simp only [range_zero, sum_empty, Law.constant]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [Law.add, ih]

/-- Linear envelope for the partial sums at every length, absorbing the
initial finite segment into a single constant. -/
theorem envelope {g : ℕ → ℝ} (cesaro :
    Filter.Tendsto (fun n : ℕ => (∑ j ∈ range n, g j) / (n : ℝ)) Filter.atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∑ j ∈ range n, g j ≤ B + δ * n := by
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp cesaro).2 _ hd)
  let B := ∑ j ∈ range (k+1), |g j|
  have bp : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B, bp, fun n => ?_⟩
  by_cases h : n ≤ k
  · have hsum : ∑ j ∈ range n, g j ≤ B :=
      (sum_le_sum (fun j _ => le_abs_self (g j))).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : n ≤ k+1))
          (fun _ _ _ => abs_nonneg _))
    exact hsum.trans (le_add_of_nonneg_right (mul_nonneg hd.le (Nat.cast_nonneg _)))
  · have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_iff₀ hn).mp (hk n (by omega))).le.trans (le_add_of_nonneg_left bp)

def prefixSum (f : ℕ → α → ℝ) (n : ℕ) (x : α) := ∑ i ∈ range n, f i x

theorem moment (P : Law ℝ α) (f : ℕ → α → ℝ) (g : ℕ → ℝ)
    {δ B : ℝ} (hd : 0 < δ) (bound : ∀ n : ℕ, ∑ j ∈ range n, g j ≤ B + δ * n)
    (n : ℕ) (diag : ∀ i < n, ∀ x, (f i x)^2 ≤ 1)
    (corr : ∀ i < n, ∀ j < i, P.E (fun x => f j x * f i x) = g (i-1-j)) :
    P.E (fun x => (prefixSum f n x)^2) ≤ (2*B+1)*n + δ*(n:ℝ)^2 := by
  induction n with
  | zero => simp [prefixSum, Law.constant]
  | succ n ih =>
    have prev := ih (fun i hi => diag i (by omega)) (fun i hi => corr i (by omega))
    have cross : P.E (fun x => prefixSum f n x * f n x) = ∑ j ∈ range n, g j := by
      simp only [prefixSum, sum_mul]
      rw [expect_sum P (fun j x => f j x * f n x), ← sum_range_reflect g n]
      exact sum_congr rfl (fun j hj => corr n (by omega) j (mem_range.mp hj))
    have eq : (fun x => (prefixSum f (n+1) x)^2) =
        fun x => (prefixSum f n x)^2 + 2 * (prefixSum f n x * f n x) + (f n x)^2 := by
      funext x
      simp only [prefixSum, sum_range_succ]
      ring
    rw [eq, Law.add, Law.add, Law.scale, cross, Nat.cast_succ]
    have this := P.upper (f := fun x => (f n x)^2) (diag n (by omega))
    linarith [bound n]

theorem small_loss (V : Window ℝ) {d ε : ℝ} (he : 0 < ε)
    (h : V.P.E (fun x => (V.frequency x - d)^2) ≤ ε^2) :
    V.P.E (V.loss d) ≤ ε := by
  have step (x) : (2*ε) * V.loss d x ≤ (V.frequency x - d)^2 + ε^2 := by
    unfold Window.loss
    split
    · linarith [sq_nonneg (d - V.frequency x - ε)]
    · linarith [sq_nonneg (V.frequency x - d - ε)]
  have e := V.P.mono step
  rw [Law.scale, Law.add, Law.constant] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*ε by linarith)
  linarith

/-- The lag index j represents distance j+1. The event is the nonzero
digit and the mean d is its stationary marginal. -/
structure Data (D : Experiments ℝ) where
  bounded : D.params.d ≤ 1
  length : ℕ → ℕ
  diverges : Filter.Tendsto length Filter.atTop Filter.atTop
  time : ∀ i, ℕ → (D.atScale i).Time
  average : ∀ i x, (length i : ℝ) * (D.atScale i).frequency x =
    ∑ j ∈ range (length i), (D.atScale i).gate (time i j) x
  g : ℕ → ℝ
  stationary : ∀ i k, k < length i → ∀ j < k,
    let V := D.atScale i
    V.P.E (fun x => (V.gate (time i j) x - D.params.d) *
      (V.gate (time i k) x - D.params.d)) = g (k-1-j)
  cesaro : Filter.Tendsto (fun n : ℕ => (∑ j ∈ range n, g j) / (n : ℝ))
    Filter.atTop (𝓝 0)

variable {D : Experiments ℝ}
theorem Data.frequency (H : Data D) : D.Frequency := by
  intro ε he
  let δ := ε^2 / 2
  have hd : 0 < δ := div_pos (pow_pos he 2) zero_lt_two
  obtain ⟨B, _, bound⟩ := envelope H.cesaro hd
  obtain ⟨K,hK⟩ := exists_nat_gt ((2*B+1)/δ)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp H.diverges (K+1))
  refine ⟨n, fun i hi => ?_⟩
  let V := D.atScale i
  let f := fun j x => V.gate (H.time i j) x - D.params.d
  let m := H.length i
  have ml : K+1 ≤ m := hn i hi
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have diag (j : ℕ) (_ : j < m) (x) : (f j x)^2 ≤ 1 := by
    have dp := D.params.dPos
    have du := H.bounded
    unfold f Window.gate
    split <;> nlinarith
  have loss := moment V.P f H.g hd bound m diag (H.stationary i)
  have eq : (fun x => (prefixSum f m x)^2) =
      fun x => (m:ℝ)^2 * (V.frequency x - D.params.d)^2 := by
    funext x
    rw [← mul_pow, mul_sub, H.average]
    unfold prefixSum f
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [eq, Law.scale] at loss
  have c : 2*B+1 ≤ (m:ℝ)*δ :=
    (div_le_iff₀ hd).mp (hK.le.trans (Nat.cast_le.mpr (by omega)))
  apply small_loss V he
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  apply loss.trans
  unfold δ at *
  linarith [mul_le_mul_of_nonneg_right c pos.le]

#print axioms envelope
#print axioms moment
#print axioms small_loss
#print axioms Data.frequency
end DigitFrequency
