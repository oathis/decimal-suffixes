import WindowCode

/-!
# Entropy of an average of shifted paths

The empirical block law gives a strictly positive probability to every
observed word, including words crossing the right boundary of the initial
N digits. Its total logarithmic cost is exactly N times the sample size
times the block entropy. Applying the finite window code gives the bound
with one prefix penalty of l² log 10.
-/

open MeasureTheory Finset DigitReversal Real
noncomputable section
namespace PathSource

variable (W : Finset Seq) (hw : W.Nonempty) (N : ℕ) (hn : 0 < N)
  (inj : Set.InjOn (U S digit N) (W : Set Seq))
  (μ : Measure Seq) [IsProbabilityMeasure μ]
  (avg : ∀ E : Set Seq, MeasurableSet E →
    μ.real E = (∑ t ∈ range N, ∑ x ∈ W, E.indicator (fun _ => (1:ℝ)) ((S^[t]) x)) /
      ((N : ℝ) * W.card))

namespace WindowCode

def freq (l : ℕ) (i : Fin (10^l)) := μ.real {x | U S digit l x = i}

theorem freq_total (l : ℕ) : ∑ i, freq μ l i = 1 :=
  PredictionCost.mass_one μ _ (U_measurable S digit (by decide) digit_meas l)

def flag (l : ℕ) (i : Fin (10^l)) (t : ℕ) (x : Seq) :=
  {y | U S digit l y = i}.indicator (fun _ => (1:ℝ)) ((S^[t]) x)

theorem flag_eq (l : ℕ) (i : Fin (10^l)) (t : ℕ) (x : Seq) :
    flag l i t x = if word l t x = i then 1 else 0 := by
  by_cases h : U S digit l ((S^[t]) x) = i <;> simp [flag, word, h]

include hw hn avg in
omit [IsProbabilityMeasure μ] in
theorem empirical (l : ℕ) (i : Fin (10^l)) :
    ((N : ℝ) * W.card) * freq μ l i = ∑ t ∈ range N, ∑ x ∈ W, flag l i t x := by
  have hm : MeasurableSet {x | U S digit l x = i} :=
    (measurableSet_singleton _).preimage (U_measurable S digit (by decide) digit_meas l)
  have hpos : 0 < (N : ℝ) * W.card :=
    mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (card_pos.mpr hw))
  rw [freq, avg _ hm, mul_div_cancel₀ _ hpos.ne']
  rfl

include hw hn avg in
omit [IsProbabilityMeasure μ] in
theorem freq_positive (l : ℕ) (t : ℕ) (ht : t ∈ range N) (x : Seq) (hx : x ∈ W) :
    0 < freq μ l (word l t x) := by
  let i := word l t x
  have hn0 (u : ℕ) (y : Seq) : 0 ≤ flag l i u y :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h : 1 ≤ ((N : ℝ) * W.card) * freq μ l i := by
    rw [empirical W hw N hn μ avg]
    calc
      _ = flag l i t x := (flag_eq l i t x).trans (ite_eq_left rfl) |>.symm
      _ ≤ ∑ y ∈ W, flag l i t y := single_le_sum (fun y _ => hn0 t y) hx
      _ ≤ _ := single_le_sum (fun u _ => sum_nonneg fun y _ => hn0 u y) ht
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h)
    (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg _))

include hw hn avg in
omit [IsProbabilityMeasure μ] in
theorem log_cost (l : ℕ) :
    (∑ t ∈ range N, ∑ x ∈ W, -log (freq μ l (word l t x))) =
      ((N : ℝ) * W.card) * blockH μ l := by
  have he (i : Fin (10^l)) :
      ((N : ℝ) * W.card) * -(freq μ l i * log (freq μ l i)) =
        ∑ t ∈ range N, ∑ x ∈ W, flag l i t x * -log (freq μ l i) := by
    simp only [← sum_mul]
    rw [← empirical W hw N hn μ avg]
    ring
  change _ = ((N : ℝ) * W.card) * ∑ i, -(freq μ l i * log (freq μ l i))
  rw [mul_sum]
  simp only [he]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro x _
  simp only [flag_eq, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

end WindowCode

include hw hn inj avg in
theorem averaged_entropy_sharp (l : ℕ) (hl : 0 < l) :
    (l : ℝ) * Real.log (W.card : ℝ) ≤
      (N : ℝ) * blockH μ l + (l : ℝ) ^ 2 * Real.log 10 := by
  have h := WindowCode.all_cost W hw N inj l hl (WindowCode.freq μ l)
    (fun _ => measureReal_nonneg) (WindowCode.freq_total μ l)
    (WindowCode.freq_positive W hw N hn μ avg l)
  rw [WindowCode.log_cost W hw N hn μ avg l] at h
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hw) : 0 < (W.card : ℝ))
  linarith only [h]

include hw hn inj avg in
theorem averaged_entropy (l : ℕ) (hl : 0 < l) :
    (l : ℝ) * Real.log (W.card : ℝ) ≤
      (N : ℝ) * blockH μ l + 2 * (l : ℝ) ^ 2 * Real.log 10 := by
  have h := averaged_entropy_sharp W hw N hn inj μ avg l hl
  have hnn := mul_nonneg (sq_nonneg (l : ℝ))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10))
  linarith only [h, hnn]

#print axioms WindowCode.freq_total
#print axioms WindowCode.empirical
#print axioms WindowCode.freq_positive
#print axioms WindowCode.log_cost
#print axioms averaged_entropy_sharp
#print axioms averaged_entropy
end PathSource
