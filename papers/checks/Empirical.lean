import AveragedEntropy
import DigitClopen

open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! The time average of the uniform distribution on a finite set of paths.
The two error bounds are uniform in the measurable set tested. -/

theorem empirical (W : Finset Seq) (hw : W.Nonempty) (N : ℕ) (hn : 0 < N) :
    ∃ μ : PM, ∀ E : Set Seq, MeasurableSet E → mass E μ =
      (∑ t ∈ range N, ∑ x ∈ W, E.indicator (fun _ => (1:ℝ)) ((S^[t]) x)) /
        ((N:ℝ)*W.card) := by
  let C := (N : ℝ≥0∞) * W.card
  let M : Measure Seq := ∑ t ∈ range N, ∑ x ∈ W, Measure.dirac ((S^[t]) x)
  let ν : Measure Seq := C⁻¹ • M
  have hc : C ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr (card_pos.mpr hw).ne')
  have hc' : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hM : M Set.univ = C := by
    simp [M, C]
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = C⁻¹ • M from rfl, smul_apply, smul_eq_mul, hM,
      ENNReal.inv_mul_cancel hc hc']
  refine ⟨⟨ν, hν⟩, ?_⟩
  intro E hE
  change ((C⁻¹ • M) E).toReal = _
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    show C.toReal = (N:ℝ)*W.card by simp [C], div_eq_mul_inv, mul_comm]
  congr 1
  simp only [M, sum_apply]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.dirac_apply' _ hE]
  by_cases h : (S^[t]) x ∈ E <;> simp [h]

private def countAt (W : Finset Seq) (E : Set Seq) (t : ℕ) : ℝ :=
  ∑ x ∈ W, E.indicator (fun _ => (1:ℝ)) ((S^[t]) x)

private theorem count_bounds (W : Finset Seq) (E : Set Seq) (t : ℕ) :
    0 ≤ countAt W E t ∧ countAt W E t ≤ W.card := by
  constructor
  · exact sum_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · unfold countAt
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) (by simp)
    intro x _
    by_cases h : S^[t] x ∈ E <;> simp [h]

theorem average_shift (W : Finset Seq) (hw : W.Nonempty) (N : ℕ) (hn : 0 < N)
    (μ : PM) (avg : ∀ E : Set Seq, MeasurableSet E → mass E μ =
      (∑ t ∈ range N, ∑ x ∈ W, E.indicator (fun _ => (1:ℝ)) ((S^[t]) x)) /
        ((N:ℝ)*W.card))
    (E : Set Seq) (hE : MeasurableSet E) :
    |mass (S ⁻¹' E) μ - mass E μ| ≤ 1 / (N:ℝ) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hW : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hshift (t : ℕ) : countAt W (S ⁻¹' E) t = countAt W E (t+1) := by
    refine sum_congr rfl fun x _ => ?_
    rw [Function.iterate_succ_apply']
    by_cases h : S ((S^[t]) x) ∈ E <;> simp [h]
  rw [avg _ (hE.preimage S.measurable), avg E hE, ← sub_div, abs_div,
    abs_of_pos (mul_pos hN hW), div_le_div_iff₀ (mul_pos hN hW) hN]
  change |(∑ t ∈ range N, countAt W (S ⁻¹' E) t) - ∑ t ∈ range N, countAt W E t| * _ ≤ _
  simp only [hshift, ← sum_sub_distrib, sum_range_sub]
  have he : |countAt W E N - countAt W E 0| ≤ W.card := by
    obtain ⟨h₁,h₂⟩ := count_bounds W E N
    obtain ⟨h₃,h₄⟩ := count_bounds W E 0
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa only [one_mul, mul_comm (N:ℝ)] using mul_le_mul_of_nonneg_right he hN.le

theorem average_tail (W : Finset Seq) (hw : W.Nonempty) (N : ℕ) (hn : 0 < N)
    (μ : PM) (avg : ∀ E : Set Seq, MeasurableSet E → mass E μ =
      (∑ t ∈ range N, ∑ x ∈ W, E.indicator (fun _ => (1:ℝ)) ((S^[t]) x)) /
        ((N:ℝ)*W.card))
    (E : Set Seq) (hE : MeasurableSet E) (b : ℕ)
    (h : ∀ t : ℕ, t+b ≤ N → ∀ x ∈ W, S^[t] x ∉ E) :
    mass E μ ≤ (b:ℝ) / N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hW : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have h0 : (∑ t ∈ range (N-b), countAt W E t) = 0 := by
    refine sum_eq_zero fun t ht => sum_eq_zero fun x hx => ?_
    have ht' := mem_range.mp ht
    exact Set.indicator_of_notMem (h t (by omega) x hx) _
  have h1 : (∑ t ∈ range N, countAt W E t) ≤ (b:ℝ)*W.card := by
    have he := sum_range_add (countAt W E) (N-b) (N-(N-b))
    rw [Nat.add_sub_of_le (Nat.sub_le N b), h0, zero_add] at he
    rw [he]
    refine le_trans (sum_le_card_nsmul _ _ (W.card:ℝ)
      (fun _ _ => (count_bounds _ _ _).2)) ?_
    rw [card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hW.le
  rw [avg E hE, div_le_div_iff₀ (mul_pos hN hW) hN]
  exact (mul_le_mul_of_nonneg_right h1 hN.le).trans_eq (by ring)

#print axioms empirical
#print axioms average_shift
#print axioms average_tail
end PathSource
