import ProjectionFinite

/-!
# Convergence and nonnegativity of the past variances
-/
noncomputable section
open CircleDigits CircleRefinement MeasureTheory Filter
open scoped Topology
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] {a : ℕ}

structure Prediction (κ : Measure Θ) (ha : 2 ≤ a) (T : Θ ≃ᵐ Θ)
    (X : Θ → Point) (m1 m2 : Θ → ℝ) : Prop where
  hT : MeasurePreserving T κ κ
  hX : Measurable X
  equiv : ∀ θ, X (T θ) = times a (X θ)
  meas1 : Measurable m1
  meas2 : Measurable m2
  unit1 : ∀ᵐ θ ∂κ, 0 ≤ m1 θ ∧ m1 θ ≤ 1
  unit2 : ∀ᵐ θ ∂κ, 0 ≤ m2 θ ∧ m2 θ ≤ 1
  limit1 : Tendsto (fun j => ∫ θ, |m1 θ - pastMoment κ ha T X 1 j θ| ∂κ) atTop (𝓝 0)
  limit2 : Tendsto (fun j => ∫ θ, |m2 θ - pastMoment κ ha T X 2 j θ| ∂κ) atTop (𝓝 0)

def pastV (κ : Measure Θ) (ha : 2 ≤ a) (T : Θ ≃ᵐ Θ) (X : Θ → Point)
    (j : ℕ) (θ : Θ) :=
  Projection.var κ (pastKey ha T X j) (fun t => (X t).val) (pastKey ha T X j θ)

namespace Prediction
variable {κ : Measure Θ} [IsProbabilityMeasure κ] {ha : 2 ≤ a} {T : Θ ≃ᵐ Θ}
  {X : Θ → Point} {m1 m2 : Θ → ℝ} (H : Prediction κ ha T X m1 m2)

include H

omit [IsProbabilityMeasure κ] in
theorem value_meas : Measurable (fun θ => (X θ).val) := measurable_subtypeVal.comp H.hX

omit [IsProbabilityMeasure κ] in
theorem v_meas : Measurable (fun θ => m2 θ - (m1 θ)^2) :=
  H.meas2.sub (H.meas1.pow_const 2)

theorem v_int : Integrable (fun θ => m2 θ - (m1 θ)^2) κ :=
  integrable_variance κ m1 m2 H.meas1 H.unit1 (Projection.unit_int κ m2 H.meas2 H.unit2)

theorem m_unit (j : ℕ) (θ : Θ) :
    0 ≤ pastMoment κ ha T X 1 j θ ∧ pastMoment κ ha T X 1 j θ ≤ 1 := by
  simp only [pastMoment, pow_one]
  exact Projection.ratio_unit κ _ _ H.value_meas
    (fun t => ⟨(X t).property.1,(X t).property.2.le⟩) _

theorem v_unit (j : ℕ) (θ : Θ) :
    0 ≤ pastV κ ha T X j θ ∧ pastV κ ha T X j θ ≤ 1 :=
  Projection.var_unit κ _ _ H.value_meas (fun t => ⟨(X t).property.1,(X t).property.2.le⟩) _

omit [IsProbabilityMeasure κ] in
theorem past_meas (j : ℕ) : Measurable (pastV κ ha T X j) := by
  have h := (past_measurable κ ha T X H.hX 2 j).sub
    ((past_measurable κ ha T X H.hX 1 j).pow_const 2)
  change Measurable (fun θ => pastV κ ha T X j θ)
  change Measurable (fun θ => pastMoment κ ha T X 2 j θ - (pastMoment κ ha T X 1 j θ)^2) at h
  simpa only [pastMoment, pow_one, pastV, Projection.var] using h

theorem past_int (j : ℕ) : Integrable (pastV κ ha T X j) κ :=
  Projection.unit_int κ _ (H.past_meas j) (Eventually.of_forall (H.v_unit j))

theorem error_int (j : ℕ) :
    Integrable (fun θ => |(m2 θ - (m1 θ)^2) - pastV κ ha T X j θ|) κ :=
  (H.v_int.sub (H.past_int j)).abs

theorem error_limit :
    Tendsto (fun j => ∫ θ, |(m2 θ - (m1 θ)^2) - pastV κ ha T X j θ| ∂κ) atTop (𝓝 0) := by
  have hl := H.limit2.add (H.limit1.const_mul 2)
  rw [mul_zero, add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
  intro j
  have d1 : Integrable (fun θ => |m1 θ - pastMoment κ ha T X 1 j θ|) κ :=
    ((Projection.unit_int κ _ H.meas1 H.unit1).sub (past_integrable κ ha T X H.hX 1 j)).abs
  have d2 : Integrable (fun θ => |m2 θ - pastMoment κ ha T X 2 j θ|) κ :=
    ((Projection.unit_int κ _ H.meas2 H.unit2).sub (past_integrable κ ha T X H.hX 2 j)).abs
  dsimp only
  rw [← integral_const_mul, ← integral_add d2 (d1.const_mul 2)]
  apply integral_mono_ae (H.error_int j) (d2.add (d1.const_mul 2))
  filter_upwards [H.unit1] with θ h
  have e := moment_difference h (H.m_unit j θ) (m2 θ) (pastMoment κ ha T X 2 j θ)
  simpa only [pastMoment, pow_one, pastV, Projection.var, Pi.add_apply] using e

theorem nn : ∀ᵐ θ ∂κ, 0 ≤ m2 θ - (m1 θ)^2 := by
  let V := fun θ => m2 θ - (m1 θ)^2
  have h0 : 0 ≤ (fun θ => |V θ| - V θ) := fun θ => sub_nonneg.mpr (le_abs_self _)
  have hi : Integrable (fun θ => |V θ| - V θ) κ := H.v_int.abs.sub H.v_int
  have hr : (∫ θ, |V θ| - V θ ∂κ) ≤ 0 := by
    have lim := H.error_limit.const_mul 2
    rw [mul_zero] at lim
    refine ge_of_tendsto' lim (fun j => ?_)
    rw [← integral_const_mul]
    apply integral_mono hi ((H.error_int j).const_mul 2)
    intro θ
    change |V θ| - V θ ≤ 2 * |V θ - pastV κ ha T X j θ|
    have h := abs_sub_abs_le_abs_sub (V θ) (pastV κ ha T X j θ)
    rw [abs_of_nonneg (H.v_unit j θ).1] at h
    linarith only [h, neg_le_abs (V θ - pastV κ ha T X j θ)]
  have hz := (integral_eq_zero_iff_of_nonneg h0 hi).mp (hr.antisymm (integral_nonneg h0))
  filter_upwards [hz] with θ h
  change |V θ| - V θ = 0 at h
  exact (abs_nonneg _).trans_eq (sub_eq_zero.mp h)

#print axioms error_limit
#print axioms nn
end Prediction
end PrefixTree
