import CylinderSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Finite entropy of probability rows

A row lists the probabilities of the atoms of a finite observable.
Refinement consists of a deterministic map of atoms and the corresponding
summation of masses, including zero coordinates. We use natural logarithms
until the last step, when the base is changed. No independence is assumed.
-/
open CylinderSpace Finset
noncomputable section
namespace FiniteEntropy

abbrev Row := List Prob
abbrev Idx (p : Row) := Fin p.length
def v (p : Row) (i : Idx p) : ℝ := (p.get i).val
def UnitMass (p : Row) : Prop := ∑ i, v p i = 1
def score (p : Row) : ℝ := ∑ i, v p i * Real.log (v p i)

theorem nn (p : Row) (i : Idx p) : 0 ≤ v p i := (p.get i).property.1

structure Projection (p q : Row) where
  f : Idx p → Idx q
  push : ∀ j, ∑ i with f i = j, v p i = v q j

variable {p q r : Row}

namespace Projection
variable (P : Projection p q)

theorem below (i : Idx p) : v p i ≤ v q (P.f i) := by
  rw [← P.push]
  exact single_le_sum (fun j _ => nn p j) (mem_filter.mpr ⟨mem_univ i, rfl⟩)

theorem integrate (g : Idx q → ℝ) :
    ∑ i, v p i * g (P.f i) = ∑ j, v q j * g j := by
  rw [← sum_fiberwise univ P.f (fun i => v p i * g (P.f i))]
  apply sum_congr rfl
  intro j _
  rw [← P.push, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

include P in
theorem unit (hp : UnitMass p) : UnitMass q := by
  have h := P.integrate (fun _ => 1)
  simp only [mul_one] at h
  exact h.symm.trans hp

theorem log_sum : ∑ i, v p i * Real.log (v q (P.f i)) = score q :=
  P.integrate (fun j => Real.log (v q j))

include P in
theorem monotone : score p ≤ score q := by
  rw [← P.log_sum]
  apply sum_le_sum
  intro i _
  rcases (nn p i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (P.below i)) h.le

def Fibers (k : ℕ) : Prop :=
  ∀ j, (univ.filter (fun i => P.f i = j)).card ≤ k

theorem capacity {k : ℕ} (hp : UnitMass p) (bound : P.Fibers k) :
    ∑ i, v q (P.f i) ≤ k := by
  calc
    _ = ∑ j, ∑ i with P.f i = j, v q (P.f i) :=
      (sum_fiberwise univ P.f (fun i => v q (P.f i))).symm
    _ ≤ ∑ j, (k : ℝ) * v q j := by
      apply sum_le_sum
      intro j _
      calc
        _ = ∑ i with P.f i = j, v q j := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound j)) (nn q j)
    _ = k := by rw [← mul_sum, show ∑ j, v q j = 1 from P.unit hp, mul_one]

end Projection

/-- The reference weights only have to sum to at most one. -/
theorem gibbs (hp : UnitMass p) (w : Idx p → ℝ)
    (hw : ∀ i, 0 ≤ w i) (supp : ∀ i, 0 < v p i → 0 < w i)
    (total : ∑ i, w i ≤ 1) :
    ∑ i, v p i * Real.log (w i) ≤ score p := by
  have step (i : Idx p) :
      v p i * Real.log (w i) ≤ v p i * Real.log (v p i) + (w i - v p i) := by
    rcases (nn p i).eq_or_lt with h|h
    · simpa only [← h, zero_mul, sub_zero, zero_add] using hw i
    · have hi := supp i h
      have l := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hi h)) h.le
      rw [Real.log_div hi.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at l
      linarith
  have s := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, sum_sub_distrib, show ∑ i, v p i = 1 from hp] at s
  exact s.trans (add_le_of_nonpos_right (sub_nonpos.mpr total))

theorem loss (P : Projection p q) (hp : UnitMass p) {k : ℕ}
    (hk : 0 < k) (bound : P.Fibers k) :
    score q - Real.log k ≤ score p := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let w := fun i => v q (P.f i) / (k : ℝ)
  have wt : ∑ i, w i ≤ 1 := by
    simp only [w, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ pos, one_mul]
    exact P.capacity hp bound
  have h := gibbs hp w (fun i => div_nonneg (nn q _) pos.le)
    (fun i hi => div_pos (hi.trans_le (P.below i)) pos) wt
  refine le_trans (le_of_eq ?_) h
  rw [← P.log_sum, ← one_mul (Real.log k), ← show ∑ i, v p i = 1 from hp,
    sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (nn p i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul, zero_mul, sub_zero]
  · unfold w
    rw [← mul_sub, Real.log_div (h.trans_le (P.below i)).ne' pos.ne']

theorem mass_score (a : ℕ) (p : Row) :
    mass (fun x => -(x.val * Real.log x.val) / Real.log a) p =
      -(score p) / Real.log a := by
  unfold score
  rw [← sum_neg_distrib, div_eq_mul_inv, sum_mul]
  induction p with
  | nil => simp [mass, Idx]
  | cons x xs ih =>
    rw [mass, ih, div_eq_mul_inv]
    exact (Fin.sum_univ_succ (n := xs.length)
      (fun i => -(v (x :: xs) i * Real.log (v (x :: xs) i)) * (Real.log a)⁻¹)).symm

theorem carry (a : ℕ) (ha : 2 ≤ a) (P : Projection p q) (hp : UnitMass p) {k : ℕ}
    (hk : 0 < k) (bound : P.Fibers k) :
    let term := fun x : Prob => -(x.val * Real.log x.val) / Real.log a
    mass term q ≤ mass term p ∧ mass term p ≤ mass term q + Real.log k / Real.log a := by
  dsimp only
  have ha' : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a from ha))
  rw [mass_score, mass_score, ← add_div]
  exact ⟨div_le_div_of_nonneg_right (neg_le_neg P.monotone) ha'.le,
    div_le_div_of_nonneg_right (by linarith [loss P hp hk bound]) ha'.le⟩

#print axioms Projection.monotone
#print axioms Projection.capacity
#print axioms gibbs
#print axioms loss
#print axioms mass_score
#print axioms carry
end FiniteEntropy
