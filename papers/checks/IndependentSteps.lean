import PrefixVariance
import PrefixCopies
import GoodWords

/-!
# The increments after revealing b more digits

On a fixed prefix tuple of positive mass we construct the independent
centered system itself, and prove its variance threshold by counting
low-variance prefixes. The conditional measure stays untrimmed.
-/
open Finset Smoothing
noncomputable section
namespace PrefixTree.Tree
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X] {a n b : ℕ} {s v : ℝ} (R : Tree X a n)
local notation "T" => (a^b : ℕ)
local notation "W" => (Fin (T^2) → X)

def system (h : Ready a b s v) (j : ℕ) (hj : j+b ≤ n)
    (w : W) (hw : 0 < R.weight j w) : Increment.System T X where
  large := h.large
  p i := R.cond j (w i)
  Z i y := R.delta j b (w i) y / (T:ℝ)
  nn i := R.cond_nn j (w i)
  mass i := R.cond_one j _ (R.each_pos j w hw i)
  center i := by
    simp only [← mul_div_assoc, ← Finset.sum_div, R.center, zero_div]
  width i y z := by
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T)]
    exact div_le_div_of_nonneg_right (R.width j b _ (by omega) y z) (Nat.cast_nonneg _)

theorem average {k : ℕ} (j : ℕ) (w : Fin k → X) (hv : 0 < v) (good : R.bad v j w = false)
    (f : Fin k → ℝ) (nn : ∀ i, 0 ≤ f i)
    (bound : ∀ i, R.var j (w i) ≤ f i + 8*v) : 4*v*(k:ℝ) ≤ ∑ i, f i := by
  let weak := fun i => R.weak v j (w i)
  let l := (univ.filter (fun i => weak i)).card
  have hl : 2 * l ≤ k := by
    by_contra! h
    exact Bool.false_ne_true (good.symm.trans (decide_eq_true h))
  have hl' : 2*(l:ℝ) ≤ k := by exact_mod_cast hl
  have per (i : Fin k) : 8*v ≤ f i + (if weak i then (1:ℝ) else 0) * (8*v) := by
    by_cases hw : weak i = true
    · rw [ite_eq_left hw, one_mul]
      exact le_add_of_nonneg_left (nn i)
    · rw [ite_eq_right hw, zero_mul, add_zero]
      have e : 16*v ≤ R.var j (w i) :=
        le_of_not_gt fun h => hw (decide_eq_true h)
      linarith [bound i]
  have all := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
    ← sum_mul, sum_boole] at all
  change (k:ℝ) * (8*v) ≤ (∑ i, f i) + (l:ℝ) * (8*v) at all
  linarith [mul_le_mul_of_nonneg_right hl' hv.le]

theorem system_variance (h : Ready a b s v) (j : ℕ) (hj : j+b ≤ n)
    (w : W) (hw : 0 < R.weight j w) (hg : R.bad v j w = false) :
    let S := R.system h j hj w hw
    4*v ≤ ∑ i, ∑ x, S.p i x * (S.Z i x)^2 := by
  have ht : 0 < T := lt_of_lt_of_le (by decide : 0 < 2) h.large
  let f (i : Fin (T^2)) := ∑ y, R.cond j (w i) y * (R.delta j b (w i) y)^2
  have hn : ∀ i, 0 ≤ f i := fun i =>
    sum_nonneg fun y _ => mul_nonneg (R.cond_nn j (w i) y) (sq_nonneg _)
  have hv := R.average j w h.variance hg f hn (by
    intro i
    have sm := h.small
    rw [Nat.cast_pow] at sm
    exact (R.variance h.base j b _ hj).trans (add_le_add le_rfl sm))
  change 4*v ≤ ∑ i, ∑ y, R.cond j (w i) y * (R.delta j b (w i) y / (T:ℝ))^2
  simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr ht) 2)]
  rw [Nat.cast_pow] at hv
  exact hv

#print axioms system
#print axioms average
#print axioms system_variance
end PrefixTree.Tree
