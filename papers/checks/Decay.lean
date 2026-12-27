import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From small balls and exponential moments to a predictable factor

A split according to the size of the current displacement avoids any
interpolation theorem. Near the origin we use a geometric strip sum,
and far from it we use a fixed higher exponential moment.
-/
open Real Finset
noncomputable section
namespace Decay
variable {Ω : Type} [Fintype Ω] (p D : Ω → ℝ)

def Small (T C : ℝ) := ∀ y : ℝ, (∑ w with |D w-y| ≤ 1/T, p w) ≤ C/T

def strips (C : ℝ) := (1 - exp (-1))⁻¹ * (2 * C)

theorem strips_pos {C : ℝ} (h : 0 < C) : 0 < strips C :=
  mul_pos (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))) (by positivity)

theorem geom (N : ℕ) :
    ∑ j ∈ range N, exp (-1) ^ j ≤ (1 - exp (-1))⁻¹ := by
  have h : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  rw [geom_sum_eq h.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (exp_pos _).le _)) (sub_nonneg.mpr h.le)

variable {T C : ℝ}

theorem strip_mass (hp : ∀ w, 0 ≤ p w) (ht : 0 < T) (small : Small p D T C)
    (z : ℝ) (j : ℕ) :
    (∑ w with ⌊T * |z + D w|⌋₊ = j, p w) ≤ 2 * C / T := by
  let u := (j : ℝ) / T - z
  let v := -((j : ℝ) / T) - z
  have covered (w : Ω) (hw : ⌊T * |z + D w|⌋₊ = j) :
      |D w - u| ≤ 1/T ∨ |D w - v| ≤ 1/T := by
    have lo := Nat.floor_le (mul_nonneg ht.le (abs_nonneg (z + D w)))
    have hi := Nat.lt_floor_add_one (T * |z + D w|)
    rw [hw] at lo hi
    rcases le_total 0 (z + D w) with h|h
    · rw [abs_of_nonneg h] at lo hi
      left
      rw [← mul_le_mul_iff_right₀ ht, ← abs_of_pos ht, ← abs_mul, abs_of_pos ht,
        mul_one_div_cancel ht.ne']
      unfold u
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ ht.ne', abs_le]
      constructor <;> linarith
    · rw [abs_of_nonpos h] at lo hi
      right
      rw [← mul_le_mul_iff_right₀ ht, ← abs_of_pos ht, ← abs_mul, abs_of_pos ht,
        mul_one_div_cancel ht.ne']
      unfold v
      rw [mul_sub, mul_sub, mul_neg, mul_div_cancel₀ _ ht.ne', abs_le]
      constructor <;> linarith
  have h := add_le_add (small u) (small v)
  rw [← add_div, ← two_mul] at h
  apply le_trans _ h
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have nn := hp w
  by_cases hw : ⌊T * |z + D w|⌋₊ = j
  · rw [ite_eq_left hw]
    rcases covered w hw with a|b
    · rw [ite_eq_left a]; split <;> linarith
    · rw [ite_eq_left b]; split <;> linarith
  · rw [ite_eq_right hw]
    split <;> split <;> linarith

theorem kernel (hp : ∀ w, 0 ≤ p w) (ht : 0 < T) (hc : 0 < C)
    (small : Small p D T C) (z : ℝ) :
    ∑ w, p w * exp (-(T * |z + D w|)) ≤ strips C / T := by
  classical
  let f := fun w => ⌊T * |z + D w|⌋₊
  obtain ⟨N, hN⟩ := exists_nat_subset_range (univ.image f)
  have inside : ∀ w ∈ univ, f w ∈ range N := fun w hw => hN (mem_image_of_mem f hw)
  rw [← sum_fiberwise_of_maps_to inside]
  refine le_trans (b := ∑ j ∈ range N, exp (-1)^j * (2*C/T)) ?_ ?_
  · apply sum_le_sum
    intro j _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip_mass p D hp ht small z j)
      (pow_nonneg (exp_pos _).le j))
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    rw [mul_comm (p w), ← exp_natCast_mul]
    apply mul_le_mul_of_nonneg_right _ (hp w)
    have lo := Nat.floor_le (mul_nonneg ht.le (abs_nonneg (z + D w)))
    rw [show ⌊T * |z + D w|⌋₊ = j from (mem_filter.mp hw).2] at lo
    exact exp_le_exp.mpr (by linarith)
  · rw [← sum_mul, strips, mul_div_assoc _ (2*C)]
    exact mul_le_mul_of_nonneg_right (geom N) (by positivity)

#print axioms geom
#print axioms strip_mass
#print axioms kernel
end Decay
