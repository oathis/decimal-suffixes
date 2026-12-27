import Decay
open Real Finset
noncomputable section
namespace Decay
variable {Ω : Type} [Fintype Ω] (p D : Ω → ℝ)

def M (K r : ℝ) := 2 * exp (K * r^2)

theorem abs_moment (hp : ∀ w, 0 ≤ p w) {K r : ℝ} (hr : 0 ≤ r)
    (mgf : ∀ t : ℝ, |t| ≤ r → ∑ w, p w * exp (t * D w) ≤ exp (K * t^2)) :
    ∑ w, p w * exp (r * |D w|) ≤ M K r := by
  have h := add_le_add (mgf r (by simp [abs_of_nonneg hr]))
    (mgf (-r) (by simp [abs_of_nonneg hr]))
  rw [neg_sq, ← two_mul, ← sum_add_distrib] at h
  apply le_trans _ h
  apply sum_le_sum
  intro w _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp w)
  rcases le_total 0 (D w) with a|a
  · rw [abs_of_nonneg a]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos a, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

variable {T C : ℝ}

def factor (T z : ℝ) := ∑ w, p w * exp (-(T * |z+D w|))

theorem broad (hp : ∀ w, 0 ≤ p w) (ht : 1 ≤ T) {K : ℝ}
    (mgf : ∀ t : ℝ, |t| ≤ 1 → ∑ w, p w * exp (t * D w) ≤ exp (K * t^2))
    (z : ℝ) : factor p D T z ≤ M K 1 * exp (-|z|) := by
  have h := mul_le_mul_of_nonneg_right (abs_moment p D hp zero_le_one mgf) (exp_pos (-|z|)).le
  rw [sum_mul] at h
  apply le_trans _ h
  apply sum_le_sum
  intro w _
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (hp w)
  have hz : |z| ≤ |z + D w| + |D w| := by
    simpa using abs_sub (z + D w) (D w)
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg (z+D w))])

theorem sharp (hp : ∀ w, 0 ≤ p w) (ht : 1 ≤ T) (hc : 0 < C)
    (small : Small p D T C) {K r δ g : ℝ} (hr : 1 ≤ r) (rt : r ≤ T)
    (rd : (r-1)*δ = 1) (hd : 0 ≤ δ) (hg : g+2*δ ≤ 1)
    (a : strips C ≤ exp (δ * log T)) (b : M K r ≤ exp (δ * log T))
    (mgf : ∀ t : ℝ, |t| ≤ r → ∑ w, p w * exp (t * D w) ≤ exp (K * t^2))
    (z : ℝ) : factor p D T z ≤ exp (-(g * log T)) * exp (-|z|) := by
  have hT := zero_lt_one.trans_le ht
  have hlog := log_nonneg ht
  have e := mul_le_mul_of_nonneg_right hg hlog
  rw [← exp_add]
  rcases le_total |z| (δ*log T) with near|far
  · refine (kernel p D hp hT hc small z).trans ?_
    refine (div_le_div_of_nonneg_right a hT.le).trans ?_
    rw [div_le_iff₀ hT]
    conv_rhs => rhs; rw [← exp_log hT]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · have ineq := mul_le_mul_of_nonneg_left far (sub_nonneg.mpr hr)
    rw [← mul_assoc, rd, one_mul] at ineq
    have cmp := (abs_moment p D hp (zero_le_one.trans hr) mgf).trans b
    have bound := mul_le_mul_of_nonneg_right cmp (exp_pos (-(r*|z|))).le
    rw [sum_mul, ← exp_add] at bound
    refine le_trans (le_trans ?_ bound) (exp_le_exp.mpr (by
      linarith [mul_nonneg hd hlog]))
    apply sum_le_sum
    intro w _
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (hp w)
    have hz : |z| ≤ |z + D w| + |D w| := by simpa using abs_sub (z + D w) (D w)
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hz (zero_le_one.trans hr),
      mul_le_mul_of_nonneg_right rt (abs_nonneg (z+D w))])

#print axioms abs_moment
#print axioms broad
#print axioms sharp
end Decay
