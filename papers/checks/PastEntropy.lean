import TrimmingFrequency
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Endpoint ambiguity and entropy given the past

If the past mean determines the future real value exactly, then the
conditional word law is supported on at most two integers. It suffices
to test the conditional probabilities against events seen by the mean.
-/
open MeasureTheory Finset Real Filter
open scoped ENNReal
noncomputable section
namespace PrefixTree
set_option maxHeartbeats 1000000

def H {N : ℕ} (p : Fin N → ℝ) := ∑ i, -(p i * log (p i))

theorem endpoint_entropy {N : ℕ} (p : Fin N → ℝ) (nn : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (x : ℝ)
    (supp : ∀ i, p i ≠ 0 → (i.val:ℝ) ≤ x ∧ x ≤ (i.val:ℝ)+1) :
    H p ≤ log 2 := by
  let F := univ.filter (fun i => p i ≠ 0)
  have card : F.card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun i : Fin N => i.val)
      (t := {⌊x⌋₊, ⌊x⌋₊ - 1}) ?_ (fun _ _ _ _ => Fin.ext)) card_le_two
    intro i hi
    obtain ⟨lo,up⟩ := supp i (mem_filter.mp hi).2
    have nnx := (Nat.cast_nonneg _).trans lo
    have l : i.val ≤ ⌊x⌋₊ := Nat.le_floor lo
    have u : ⌊x⌋₊ ≤ i.val + 1 := by
      exact_mod_cast (Nat.floor_le nnx).trans up
    simp only [coe_insert, Set.mem_insert_iff, coe_singleton, Set.mem_singleton_iff]
    omega
  have drop (i : Fin N) (_ : i ∈ univ) (hi : i ∉ F) : p i = 0 := by
    simpa [F] using hi
  have sF : ∑ i ∈ F, p i = 1 := (sum_subset (subset_univ F) drop).trans total
  unfold H
  rw [← sum_subset (subset_univ F) (fun i hi he => by simp [drop i hi he])]
  have h (i : Fin N) (hi : i ∈ F) :
      -(p i * log (p i)) ≤ p i * log 2 + (1/2 - p i) := by
    have h0 : 0 < p i := lt_of_le_of_ne (nn i) (Ne.symm (mem_filter.mp hi).2)
    have cmp := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<1/2) h0)) h0.le
    rw [log_div (by norm_num) h0.ne', one_div, log_inv, sub_mul (2⁻¹ / p i),
      div_mul_cancel₀ _ h0.ne', one_mul] at cmp
    linarith only [cmp]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sF, sum_const, nsmul_eq_mul]
  linarith [show (F.card:ℝ) ≤ 2 by exact_mod_cast card]

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

/-- One witness length of conditional entropy above log 2 suffices. -/
structure PastWitness (Y m : Θ → ℝ) (N : ℕ) where
  word : Θ → Fin N
  q : Θ → Fin N → ℝ
  nn : ∀ θ i, 0 ≤ q θ i
  total : ∀ᵐ θ ∂κ, ∑ i, q θ i = 1
  measurable : ∀ i, Measurable (fun θ => q θ i)
  position : ∀ᵐ θ ∂κ, ((word θ).val:ℝ) ≤ N * Y θ ∧ N * Y θ ≤ (word θ).val + (1:ℝ)
  project : ∀ i, ∀ A : Set ℝ, MeasurableSet A →
    (∫⁻ θ in m ⁻¹' A, ENNReal.ofReal (q θ i) ∂κ) = κ {θ | word θ = i ∧ m θ ∈ A}
  entropy : ENNReal.ofReal (log 2) < ∫⁻ θ, ENNReal.ofReal (H (q θ)) ∂κ

theorem not_determined {Y m : Θ → ℝ} {N : ℕ} (hm : Measurable m)
    (W : PastWitness κ Y m N) : ¬ (Y =ᵐ[κ] m) := by
  intro eq
  have ok : ∀ᵐ θ ∂κ, ∀ i, W.q θ i ≠ 0 →
      (i.val:ℝ) ≤ N * m θ ∧ N * m θ ≤ i.val + (1:ℝ) := by
    apply ae_all_iff.mpr
    intro i
    let A : Set ℝ := {x | (i.val:ℝ) ≤ N*x ∧ N*x ≤ i.val+(1:ℝ)}ᶜ
    have hA : MeasurableSet A := by
      apply MeasurableSet.compl
      exact (measurableSet_le measurable_const (measurable_const.mul measurable_id)).inter
        (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
    have hz := W.project i A hA
    have null : κ {θ | W.word θ = i ∧ m θ ∈ A} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [W.position, eq] with θ h e
      rintro ⟨h₀, hin⟩
      rw [h₀, e] at h
      exact hin h
    rw [null] at hz
    have van := (lintegral_eq_zero_iff (W.measurable i).ennreal_ofReal).mp hz
    have global := (ae_restrict_iff' (hm hA)).mp van
    filter_upwards [global] with θ h
    intro ne
    by_contra fail
    have z : ENNReal.ofReal (W.q θ i) = 0 := h fail
    exact ne (le_antisymm (ENNReal.ofReal_eq_zero.mp z) (W.nn θ i))
  apply (not_le.mpr W.entropy)
  calc
    _ ≤ ∫⁻ _θ, ENNReal.ofReal (log 2) ∂κ := by
      apply lintegral_mono_ae
      filter_upwards [ok, W.total] with θ h t
      exact ENNReal.ofReal_le_ofReal (endpoint_entropy _ (W.nn θ) t _ h)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

#print axioms endpoint_entropy
#print axioms not_determined
end PrefixTree
