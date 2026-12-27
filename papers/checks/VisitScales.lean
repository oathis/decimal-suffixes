import VisitDyadic

/-!
# Geometry of the dyadic scales for the two cost estimates

All asymptotic estimates below follow from the literal floor and ceiling
formulas. We specify X^β as exp(β log X) on the positive tail.
-/
open Filter Real SieveConclusion
open scoped Topology
noncomputable section
namespace VisitBounds.Dyadic

variable {C β : ℝ}

theorem y_top (hC : 0 < C) : Tendsto (y C) atTop atTop :=
  tendsto_atTop_mono' _ (large hC)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two)

theorem X_top (hC : 0 < C) :
    Tendsto (fun j => (X C j : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large hC] with j hj
  unfold X
  exact Nat.cast_le.mpr (Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) j]))

theorem fraction (hC : 0 < C) :
    Tendsto (fun j => (X C j : ℝ) / y C j) atTop (𝓝 1) := by
  have a := (y_top hC).const_div_atTop 1
  have lower : Tendsto (fun j => 1 - 1 / y C j) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [(y_top hC).eventually (eventually_gt_atTop 0)] with j hj
    rw [le_div_iff₀ hj, sub_mul, one_mul, div_mul_cancel₀ _ hj.ne']
    unfold X
    linarith [Nat.lt_floor_add_one (y C j)]
  · filter_upwards [(y_top hC).eventually (eventually_gt_atTop 0)] with j hj
    rw [div_le_iff₀ hj, one_mul]
    exact Nat.floor_le hj.le

theorem lograte (hC : 0 < C) :
    Tendsto (fun j => Real.log (X C j) / (j : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  have r := ((fraction hC).log one_ne_zero).div_atTop nat
  have small := (nat.const_div_atTop (Real.log (C * Real.log 2))).add log_ratio
  have t := (r.add_const (Real.log 2)).sub small
  rw [zero_add, zero_add, sub_zero] at t
  apply t.congr'
  filter_upwards [(X_top hC).eventually (eventually_gt_atTop 0),
    (y_top hC).eventually (eventually_gt_atTop 0), eventually_gt_atTop (0:ℕ)]
    with j hx hy hj
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have a := mul_pos hC log2pos
  rw [Real.log_div hx.ne' hy.ne']
  unfold y
  rw [
    Real.log_div (pow_pos (by norm_num : (0:ℝ)<2) j).ne' (mul_pos a jp).ne',
    Real.log_pow, Real.log_mul a.ne' jp.ne']
  simp only [sub_div, add_div, mul_div_cancel_left₀ _ jp.ne']
  ring

theorem scale_ratio (hC : 0 < C) :
    Tendsto (fun j => (X C j : ℝ) * Real.log (X C j) / (2:ℝ)^j)
      atTop (𝓝 (1/C)) := by
  have t := ((fraction hC).mul (lograte hC)).div_const (C * Real.log 2)
  rw [mul_div_mul_right _ _ log2pos.ne'] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have a := mul_pos hC log2pos
  simp only [y, div_div_eq_mul_div, div_mul_div_comm, div_div]
  rw [show ∀ x r A t : ℝ, x * (A * t) * r = x * r * (t * A) from
      fun _ _ _ _ => by ring, mul_assoc ((2:ℝ)^j)]
  exact mul_div_mul_right _ _ (mul_pos jp a).ne'

theorem mesh (hC : 0 < C) :
    Tendsto (fun j => ((2:ℝ)^j / 2 + 1) / ((X C j : ℝ) * Real.log (X C j)))
      atTop (𝓝 (C/2)) := by
  have top : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have t := ((top.const_div_atTop 1).const_add (1/2)).div (scale_ratio hC)
    (one_div_ne_zero hC.ne')
  rw [add_zero, div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul] at t
  apply t.congr'
  apply Eventually.of_forall
  intro j
  rw [Pi.div_apply]
  dsimp
  rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero),
    div_mul_eq_mul_div, one_mul]

def threshold (C β : ℝ) (j : ℕ) : ℕ := ⌊Real.exp (β * Real.log (X C j))⌋₊

theorem threshold_large (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ j in atTop, j^5 ≤ threshold C β j := by
  have lo : Tendsto (fun j : ℕ => 5 * (Real.log (j : ℝ) / j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using log_ratio.const_mul 5
  have hi := (lograte hC).const_mul β
  have pos := mul_pos hβ log2pos
  obtain ⟨t, ht, hb⟩ := exists_between pos
  filter_upwards [lo.eventually_lt_const ht, hi.eventually_const_lt hb, eventually_gt_atTop (0:ℕ)]
    with j hl hh hj
  apply Nat.le_floor
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [Nat.cast_pow, ← Real.log_le_log_iff (pow_pos jp _) (Real.exp_pos _),
    Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have h := (hl.trans hh).le
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right jp).mp h

#print axioms X_top
#print axioms fraction
#print axioms lograte
#print axioms scale_ratio
#print axioms mesh
#print axioms threshold_large
end VisitBounds.Dyadic
