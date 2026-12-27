import PrefixCopies
import ConvolutionCoeffs

/-!
# Retention and integer convolution

Condition each copy on a common finite set. The mass of any event under
the resulting product law is its joint mass with all copies retained,
divided by the k-th power of the retained mass. On decimal words this
identifies each FourierBlocks coefficient with the corresponding event.
-/

noncomputable section
open Finset

namespace PrefixTree.Tree

variable {n k : ℕ}
section General
open scoped Classical
variable {X : Type} [Fintype X] {a : ℕ} (R : Tree X a n)

def retained (G : Finset X) := ∑ x ∈ G, R.p x

def trim (G : Finset X) (x : X) :=
  (if x ∈ G then R.p x else 0) / R.retained G

def trimJoint (G : Finset X) (w : Fin k → X) := ∏ i, R.trim G (w i)

theorem retained_nn (G : Finset X) : 0 ≤ R.retained G :=
  sum_nonneg (fun _ _ => R.nn _)

theorem retained_le (G : Finset X) : R.retained G ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun _ _ _ => R.nn _)).trans_eq R.total

theorem trim_nn (G : Finset X) (x : X) : 0 ≤ R.trim G x := by
  apply div_nonneg _ (R.retained_nn G)
  split
  · exact R.nn x
  · exact le_rfl

theorem trim_total (G : Finset X) (hG : 0 < R.retained G) : ∑ x, R.trim G x = 1 := by
  unfold trim
  rw [← sum_div, ← sum_filter, show univ.filter (fun x => x ∈ G) = G by ext x; simp]
  exact div_self hG.ne'

theorem trim_at (G : Finset X) (w : Fin k → X) :
    R.trimJoint G w =
      (if ∀ i, w i ∈ G then R.joint w else 0) / R.retained G ^ k := by
  unfold trimJoint trim
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  split
  next h => exact prod_congr rfl (fun i _ => ite_eq_left (h i))
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem trim_event (k : ℕ) (G : Finset X) (P : (Fin k → X) → Prop) [DecidablePred P] :
    (∑ w with P w, R.trimJoint G w) =
      (∑ w with P w ∧ ∀ i, w i ∈ G, R.joint w) / R.retained G ^ k := by
  simp only [R.trim_at, ← sum_div, ← sum_filter, filter_filter]

end General

section Decimal

variable (S : Tree (Fin (10^n)) 10 n) (G : Finset (Fin (10^n))) (hG : 0 < S.retained G)

def decimalLaw : FourierBlocks.Law where
  width := n
  p := S.trim G
  nn := S.trim_nn G
  total := S.trim_total G hG

theorem decimal_coefficient (hk : 0 < k) (u : Fin (k * 10^n)) :
    (S.decimalLaw G hG).coefficient hk u =
      ∑ w : Fin k → Fin (10^n) with (∑ i, (w i).val) = u.val, S.trimJoint G w := by
  unfold FourierBlocks.Law.coefficient
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases e : (S.decimalLaw G hG).index hk w = u
  · rw [ite_eq_left e, ite_eq_left (show (∑ i, (w i).val) = u.val from congrArg Fin.val e)]
    rfl
  · rw [ite_eq_right e, ite_eq_right (show (∑ i, (w i).val) ≠ u.val from fun h => e (Fin.ext h))]

end Decimal

#print axioms trim_total
#print axioms trim_event
#print axioms decimal_coefficient
end PrefixTree.Tree
