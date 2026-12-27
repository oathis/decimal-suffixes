import IncrementSystem
import IncrementHoeffding

/-! Uniform characteristic and Laplace estimates for the independent contributions at
a single time. All sums include the zero-mass atoms. -/

noncomputable section
namespace Increment
open Finset ComplexConjugate

variable {X : Type} [Fintype X]

private theorem cos_quadratic (x : ℝ) (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x^2/4 := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have h2 : |x|^4 ≤ |x|^2 :=
    pow_le_pow_of_le_one (abs_nonneg x) hx (by decide : 2 ≤ 4)
  rw [sq_abs] at h2
  linarith only [h, h2, sq_nonneg x]

private theorem atom_pair (p q x y : ℝ) :
    (((p : ℂ) * Complex.exp (Complex.I * ↑x)) *
      conj ((q : ℂ) * Complex.exp (Complex.I * ↑y))).re = p*q * Real.cos (x-y) := by
  have h : ((p : ℂ) * Complex.exp (Complex.I * ↑x)) *
      conj ((q : ℂ) * Complex.exp (Complex.I * ↑y)) =
        ↑(p*q : ℝ) * Complex.exp (↑(x-y : ℝ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub,
        show ((x:ℂ) - ↑y) * Complex.I =
          Complex.I * ↑x + -Complex.I * ↑y by ring, Complex.exp_add]
    ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

private theorem pair_formula (p z : X → ℝ) (t : ℝ) :
    ‖∑ x, (p x : ℂ) * Complex.exp (Complex.I * ↑(t*z x))‖^2 =
      ∑ x, ∑ y, p x * p y * Real.cos (t * (z x-z y)) := by
  have h (a : ℂ) : ‖a‖^2 = (a * conj a).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [h, map_sum, sum_mul, Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro y _
  rw [atom_pair, mul_sub]

private theorem pair_square (p z : X → ℝ) (mass : ∑ x, p x = 1)
    (center : ∑ x, p x * z x = 0) :
    ∑ x, ∑ y, p x * p y * (z x-z y)^2 = 2 * ∑ x, p x * (z x)^2 := by
  calc
    _ = ∑ x, ∑ y, ((p x * (z x)^2)*p y + p x * (p y * (z y)^2) -
        2*(p x*z x)*(p y*z y)) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, mass, center, mul_one,
        mul_zero, sub_zero, ← sum_mul, one_mul]
      ring

/-- The square of the characteristic function is the cosine average over two
independent draws. Centering identifies the resulting quadratic term. -/
theorem characteristic_atom (p z : X → ℝ) (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (center : ∑ i, p i * z i = 0) (t : ℝ) (small : ∀ i j, |t * (z i-z j)| ≤ 1) :
    ‖∑ x, (p x : ℂ) * Complex.exp (Complex.I * ↑(t*z x))‖ ≤
      Real.exp ((-t^2/4) * ∑ x, p x * (z x)^2) := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by decide : 2 ≠ 0)).mp
  rw [pair_formula, sq (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Real.add_one_le_exp _)
  calc
    _ ≤ ∑ x, ∑ y, (p x * p y - t^2/4 * (p x * p y * (z x-z y)^2)) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact (mul_le_mul_of_nonneg_left (cos_quadratic _ (small x y))
        (mul_nonneg (nn x) (nn y))).trans_eq (by ring)
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum, mass, mul_one, pair_square p z mass center]
      ring

namespace System
variable {T : ℕ} (S : System T X)

include S in
private theorem large_pos : (0:ℝ) < T := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) S.large)

theorem characteristic (v : ℝ) (hv : 4*v ≤ ∑ i, ∑ x, S.p i x * (S.Z i x)^2)
    (t : ℝ) (ht : |t| ≤ (T : ℝ)) :
    ‖∑ w, (S.prob w : ℂ) * Complex.exp (Complex.I * ↑(t*S.D w))‖ ≤
      Real.exp (-(v*t^2)) := by
  have atom (i : Fin (T^2)) := characteristic_atom (S.p i) (S.Z i) (S.nn i)
    (S.mass i) (S.center i) t (by
      intro x y
      rw [abs_mul]
      refine (mul_le_mul ht (S.width i x y) (abs_nonneg _) S.large_pos.le).trans_eq ?_
      have h := S.large_pos.ne'
      field_simp)
  calc
    _ = ‖∏ i, ∑ x, (S.p i x : ℂ) * Complex.exp (Complex.I * ↑(t*S.Z i x))‖ := by
      rw [Fintype.prod_sum]
      simp only [prob, D, mul_sum, Complex.ofReal_sum, Complex.exp_sum,
        Complex.ofReal_prod, prod_mul_distrib]
    _ ≤ ∏ i, Real.exp ((-t^2/4) * ∑ x, S.p i x * (S.Z i x)^2) := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => atom i)
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

theorem mgf (t : ℝ) :
    ∑ w, S.prob w * Real.exp (t * S.D w) ≤ Real.exp (t^2 / 8) := by
  have atom (i : Fin (T^2)) := hoeffding (S.p i) (fun x => t * S.Z i x) (S.nn i)
    (S.mass i) (by
      simp only [mul_left_comm (S.p i _) t, ← mul_sum, S.center, mul_zero])
    (|t| * (1 / T : ℝ)) (by
      intro x y
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (S.width i x y) (abs_nonneg _))
  calc
    _ = ∏ i, ∑ x, S.p i x * Real.exp (t * S.Z i x) := by
      rw [Fintype.prod_sum]
      simp only [prob, D, mul_sum, Real.exp_sum, prod_mul_distrib]
    _ ≤ ∏ _i : Fin (T^2), Real.exp ((|t| * (1 / T : ℝ))^2/8) :=
      prod_le_prod₀ (fun i _ => sum_nonneg fun x _ =>
        mul_nonneg (S.nn i x) (Real.exp_pos _).le) (fun i _ => atom i)
    _ = _ := by
      rw [← Real.exp_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, mul_pow, sq_abs]
      have h := S.large_pos.ne'
      field_simp

end System
end Increment

#print axioms Increment.characteristic_atom
#print axioms Increment.System.characteristic
#print axioms Increment.System.mgf
