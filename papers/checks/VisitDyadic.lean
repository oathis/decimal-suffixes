import VisitBounds

/-!
# Dyadic windows and exact intervals of moduli

For W = 2^j and C positive, X is the natural floor of W/(C log W).
The formula for y uses log W = j log 2. All asymptotic claims below
are at positive j, so the value of y at zero is not used.
-/

open Filter Real
open scoped Topology
noncomputable section
namespace VisitBounds.Dyadic

def y (C : ℝ) (j : ℕ) : ℝ := (2 : ℝ)^j / (C * Real.log 2 * (j : ℝ))
def X (C : ℝ) (j : ℕ) : ℕ := ⌊y C j⌋₊
variable {C : ℝ}

theorem y_formula (C : ℝ) (j : ℕ) :
    y C j = (2 : ℝ)^j / (C * Real.log ((2 : ℝ)^j)) := by
  unfold y
  rw [Real.log_pow, mul_comm (j : ℝ), mul_assoc]

theorem log2pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem log_ratio : Tendsto (fun j : ℕ => Real.log (j : ℝ) / j) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h

theorem large (hC : 0 < C) :
    ∀ᶠ j : ℕ in atTop, 2 * (j : ℝ) ≤ y C j := by
  have a := mul_pos hC log2pos
  have t : Tendsto (fun j : ℕ => Real.log (2 * (C * Real.log 2)) / j +
      2 * (Real.log (j : ℝ) / j)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
        (Real.log (2 * (C * Real.log 2)))).add (log_ratio.const_mul 2)
  filter_upwards [t.eventually_lt_const log2pos, eventually_gt_atTop (0:ℕ)] with j hj h
  have jpos : 0 < (j : ℝ) := Nat.cast_pos.mpr h
  unfold y
  rw [le_div_iff₀ (mul_pos a jpos)]
  rw [show 2 * (j : ℝ) * (C * Real.log 2 * (j : ℝ)) =
      (2 * (C * Real.log 2)) * (j : ℝ)^2 by ring]
  have two := mul_pos zero_lt_two a
  rw [← Real.log_le_log_iff (mul_pos two (pow_pos jpos 2)) (pow_pos zero_lt_two j),
    Real.log_mul two.ne' (pow_pos jpos 2).ne', Real.log_pow, Real.log_pow,
    Nat.cast_ofNat]
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ jpos, mul_comm (Real.log 2)] at hj
  exact hj.le

theorem step (C : ℝ) {j : ℕ} (hj : 0 < j) :
    y C (j+1) * ((j : ℝ)+1) = y C j * (2 * (j : ℝ)) := by
  have jpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have j1 := add_pos jpos zero_lt_one
  unfold y
  rw [Nat.cast_add, Nat.cast_one, pow_succ, ← div_div, div_mul_cancel₀ _ j1.ne',
    ← div_div ((2:ℝ)^j) (C * Real.log 2), mul_comm 2 (j : ℝ), ← mul_assoc, div_mul_cancel₀ _ jpos.ne',
    div_mul_eq_mul_div]

theorem cover (hC : 0 < C) :
    ∀ᶠ j in atTop, 0 < X C j ∧ X C j < X C (j+1) ∧ X C (j+1) ≤ 2 * X C j := by
  filter_upwards [large hC, eventually_ge_atTop (2:ℕ)] with j h hj
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have pos : 0 < (j:ℝ)+1 := by linarith
  have yp : 0 ≤ y C j := by linarith
  have a := step C (show 0 < j by omega)
  have grow : y C j + 1 ≤ y C (j+1) := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith [mul_nonneg (sub_nonneg.mpr j2) yp]
  have up : y C (j+1) ≤ 2 * (y C j - 1) := by
    apply le_of_mul_le_mul_right _ pos
    linarith
  have floor := Nat.floor_le yp
  have rev := Nat.lt_floor_add_one (y C j)
  refine ⟨Nat.le_floor ?_, Nat.le_floor ?_, ?_⟩
  · simp only [Nat.cast_one]
    linarith
  · rw [Nat.cast_succ]
    unfold X
    linarith
  · have floor' := Nat.floor_le (show 0 ≤ y C (j+1) by linarith)
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold X
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith

#print axioms y_formula
#print axioms cover
end VisitBounds.Dyadic
