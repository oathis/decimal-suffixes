import WordPieces

/-! Exact stationary one-block marginals of finite decimal words. -/
open Finset MeasureTheory DigitReversal DecimalSmoothing
noncomputable section
namespace WordArrays
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

variable {Θ : Type} [MeasurableSpace Θ]

section Digits
variable (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10)

theorem U_append (t d : ℕ) (θ : Θ) :
    (U T D (t+d) θ).val = (U T D t θ).val + 10^t * (U T D d (T^[t] θ)).val := by
  rw [U_val, sum_range_add, U_val, U_val, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, Nat.add_comm t j, Function.iterate_add_apply]
  ring

theorem U_cut {n t d : ℕ} (h : t+d ≤ n) (θ : Θ) :
    cut t d (U T D n θ) = U T D d (T^[t] θ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc]
  apply Fin.ext
  simp only [cut, U_append T D t, Nat.add_mul_div_left _ _ (show 0 < 10^t by positivity),
    Nat.div_eq_of_lt (U T D t θ).isLt, zero_add]
  rw [U_append T D d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (U T D d (T^[t] θ)).isLt]

theorem U_history {n m : ℕ} (h : m ≤ n) (θ : Θ) :
    history m (U T D n θ) = U T D m θ := by
  simpa only [cut, history, pow_zero, Nat.div_one, Function.iterate_zero_apply] using
    U_cut T D (t := 0) (d := m) (by omega : 0 + m ≤ n) θ

theorem U_future (m d : ℕ) (θ : Θ) :
    future m (U T D (m+d) θ) = (U T D d (T^[m] θ)).val := by
  rw [future, U_append, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (U T D m θ).isLt, zero_add]

end Digits

open BlockTransfer PrefixTree
variable (κ : Measure Θ) [IsProbabilityMeasure κ] (T : Θ ≃ᵐ Θ)
  (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
local notation "P" => law ten κ T D hD

include he in
theorem expect_cut {n t d : ℕ} (h : t+d ≤ n) (F : Word d → ℝ) :
    (∑ i, (P n).p i * F (cut t d i)) = ∑ x, (P d).p x * F x := by
  have emb : MeasurableEmbedding (T^[t]) := by
    clear h
    induction t with
    | zero => exact MeasurableEmbedding.id
    | succ t ih => exact ih.comp T.measurableEmbedding
  have e := (he.toMeasurePreserving.iterate t).integral_comp emb (fun θ => F (U T D d θ))
  have l := (PredictionCost.observe κ _ (U_measurable T D ten hD n)
    (fun i => F (cut t d i))).2
  have r := (PredictionCost.observe κ _ (U_measurable T D ten hD d) F).2
  simp only [U_cut T D h] at l
  exact l.symm.trans (e.trans r)

include he in
theorem marginal_cut {n t d : ℕ} (h : t+d ≤ n) (i : Word n) :
    marginal (P n).p (fun j => (cut t d j).val) i = (P d).p (cut t d i) := by
  have e := expect_cut κ T he D hD h (fun x => if x = cut t d i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at e
  unfold marginal
  rw [sum_filter]
  simpa only [Fin.val_inj] using e

include he in
theorem marginal_history {n m : ℕ} (h : m ≤ n) (i : Word n) :
    marginal (P n).p (history m) i = (P m).p (history m i) := by
  simpa only [cut, history, pow_zero, Nat.div_one, marginal, Fin.mk.injEq] using
    marginal_cut κ T he D hD (t := 0) (d := m) (by omega : 0 + m ≤ n) i

include he in
theorem entropy_cut {n t d : ℕ} (h : t+d ≤ n) :
    -(∑ i, (P n).p i * Real.log (marginal (P n).p (fun j => (cut t d j).val) i)) =
      H (P d).p := by
  simp only [marginal_cut κ T he D hD h, H, sum_neg_distrib]
  exact congrArg Neg.neg (expect_cut κ T he D hD h (fun x => Real.log ((P d).p x)))

include he in
theorem entropy_history {n m : ℕ} (h : m ≤ n) :
    -(∑ i, (P n).p i * Real.log (marginal (P n).p (history m) i)) = H (P m).p := by
  simpa only [cut, history, pow_zero, Nat.div_one, marginal, Fin.mk.injEq] using
    entropy_cut κ T he D hD (t := 0) (d := m) (by omega : 0 + m ≤ n)

#print axioms U_cut
#print axioms U_history
#print axioms U_future
#print axioms expect_cut
#print axioms marginal_cut
#print axioms marginal_history
#print axioms entropy_cut
#print axioms entropy_history
end WordArrays
