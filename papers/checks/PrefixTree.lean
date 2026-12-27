import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite prefix partitions and conditional moments

The keys need only define nested partitions. They need not be consecutive
integers. On null fibers the weights vanish, and the mean falls back to the
given observation. This retains the diameter estimate everywhere.
-/

open Finset
noncomputable section
namespace PrefixTree

structure Tree (X : Type) [Fintype X] (a n : ℕ) where
  p : X → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  Y : X → ℝ
  key : ℕ → X → ℕ
  nested : ∀ i j, i ≤ j → ∀ x y, key j x = key j y → key i x = key i y
  narrow : ∀ j, j ≤ n → ∀ x y, key j x = key j y →
    |(a : ℝ) ^ j * (Y x - Y y)| ≤ 1

namespace Tree

variable {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n)

def mass (j : ℕ) (x : X) : ℝ := ∑ y with R.key j y = R.key j x, R.p y

def cond (j : ℕ) (x y : X) : ℝ :=
  (if R.key j y = R.key j x then R.p y else 0) / R.mass j x

def mean (j : ℕ) (x : X) : ℝ :=
  if 0 < R.mass j x then ∑ y, R.cond j x y * R.Y y else R.Y x

def var (j : ℕ) (x : X) : ℝ :=
  ∑ y, R.cond j x y * ((a : ℝ) ^ j * (R.Y y - R.mean j x)) ^ 2

def delta (j b : ℕ) (x y : X) : ℝ :=
  if R.key j y = R.key j x then
    (a : ℝ) ^ j * (R.mean (j + b) y - R.mean j x)
  else 0

theorem mass_nn (j : ℕ) (x : X) : 0 ≤ R.mass j x :=
  sum_nonneg fun y _ => R.nn y

theorem mass_le_one (j : ℕ) (x : X) : R.mass j x ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun y => R.key j y = R.key j x) univ) (fun y _ _ => R.nn y)).trans_eq R.total

theorem p_le_mass (j : ℕ) (x : X) : R.p x ≤ R.mass j x :=
  single_le_sum (f := R.p) (fun y _ => R.nn y) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

theorem mass_same (j : ℕ) (x y : X) (h : R.key j x = R.key j y) :
    R.mass j x = R.mass j y := by
  unfold mass
  rw [h]

theorem cond_nn (j : ℕ) (x y : X) : 0 ≤ R.cond j x y := by
  apply div_nonneg _ (R.mass_nn j x)
  split
  · exact R.nn y
  · exact le_rfl

theorem cond_one (j : ℕ) (x : X) (h : 0 < R.mass j x) :
    ∑ y, R.cond j x y = 1 := by
  unfold cond
  rw [← sum_div, ← sum_filter]
  exact div_self h.ne'

theorem cond_le_one (j : ℕ) (x : X) : ∑ y, R.cond j x y ≤ 1 := by
  rcases (R.mass_nn j x).eq_or_lt with h | h
  · simp [cond, ← h]
  · exact (R.cond_one j x h).le

theorem cond_same (j : ℕ) (x y : X) (h : R.key j x = R.key j y) :
    R.cond j x = R.cond j y := by
  funext z
  rw [cond, cond, h, R.mass_same j x y h]

theorem cond_support (j : ℕ) (x y : X) (h : R.cond j x y ≠ 0) :
    R.key j y = R.key j x ∧ 0 < R.p y := by
  by_cases hk : R.key j y = R.key j x
  · refine ⟨hk, (R.nn y).lt_of_ne ?_⟩
    intro he
    exact h (by rw [cond, ite_eq_left hk, ← he, zero_div])
  · exact False.elim (h (by rw [cond, ite_eq_right hk, zero_div]))

theorem mean_same (j : ℕ) (x y : X) (h : R.key j x = R.key j y)
    (hp : 0 < R.mass j x) : R.mean j x = R.mean j y := by
  rw [mean, mean, ite_eq_left hp, ← R.mass_same j x y h, ite_eq_left hp, R.cond_same j x y h]

theorem var_nn (j : ℕ) (x : X) : 0 ≤ R.var j x :=
  sum_nonneg fun y _ => mul_nonneg (R.cond_nn j x y) (sq_nonneg _)

theorem var_same (j : ℕ) (x y : X) (h : R.key j x = R.key j y) :
    R.var j x = R.var j y := by
  unfold var
  rw [← R.cond_same j x y h]
  rcases (R.mass_nn j x).eq_or_lt with hm | hm
  · simp [cond, ← hm]
  · rw [R.mean_same j x y h hm]

theorem mean_ball (j : ℕ) (x : X) (c z : ℝ)
    (h : ∀ y, R.key j y = R.key j x → |c * (z - R.Y y)| ≤ 1) :
    |c * (z - R.mean j x)| ≤ 1 := by
  unfold mean
  split
  next hp =>
    have eq : c * (z - ∑ y, R.cond j x y * R.Y y) =
        ∑ y, R.cond j x y * (c * (z - R.Y y)) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, R.cond_one j x hp, one_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro y _
      ring
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (R.cond_one j x hp).le)
    apply sum_le_sum
    intro y _
    rw [abs_mul, abs_of_nonneg (R.cond_nn j x y)]
    by_cases hs : R.cond j x y = 0
    · simp [hs]
    exact mul_le_of_le_one_right (R.cond_nn j x y) (h y (R.cond_support j x y hs).1)
  next => exact h x rfl

theorem error (j : ℕ) (hj : j ≤ n) (x : X) :
    |(a : ℝ) ^ j * (R.Y x - R.mean j x)| ≤ 1 :=
  R.mean_ball j x _ _ (fun y hy => R.narrow j hj x y hy.symm)

theorem var_le (j : ℕ) (hj : j ≤ n) (x : X) : R.var j x ≤ 1 := by
  refine le_trans ?_ (R.cond_le_one j x)
  apply sum_le_sum
  intro y _
  by_cases hs : R.cond j x y = 0
  · simp [hs]
  apply mul_le_of_le_one_right (R.cond_nn j x y)
  have h := R.mean_ball j x ((a : ℝ) ^ j) (R.Y y)
    (fun z hz => R.narrow j hj y z ((R.cond_support j x y hs).1.trans hz.symm))
  simpa only [one_pow] using (sq_le_sq.mpr (h.trans_eq (abs_one (α := ℝ)).symm))

#print axioms cond_nn
#print axioms cond_one
#print axioms cond_support
#print axioms var_same
#print axioms error
#print axioms var_le

end Tree
end PrefixTree
