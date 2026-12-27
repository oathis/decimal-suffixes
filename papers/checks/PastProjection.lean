import PredictionStep

/-!
# Limiting predictions on the zero-variance event

The events of finite variance at most δ are measurable at finite past
depth. On the limiting zero event their complements cost at most the
L¹ error of the approximating variance divided by δ. Taking the depth
to infinity before sending δ to zero avoids any regularity assumption
on the distribution at zero.
-/
noncomputable section
open CircleDigits CircleRefinement MeasureTheory Filter
open scoped Topology ENNReal
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] {κ : Measure Θ}

theorem Control.zero (V Z : Θ → ℝ) (v z d : ℕ → Θ → ℝ)
    (hV : Measurable V) (hZ : Integrable Z κ) (hn : 0 ≤ᵐ[κ] Z)
    (hi : ∀ j, Integrable (fun θ => |V θ - v j θ|) κ)
    (hv : Tendsto (fun j => ∫ θ, |V θ - v j θ| ∂κ) atTop (𝓝 0))
    (di : ∀ j, Integrable (d j) κ) (dn : ∀ j θ, 0 ≤ d j θ)
    (hd : Tendsto (fun j => ∫ θ, d j θ ∂κ) atTop (𝓝 0))
    (hu : ∀ j θ, z j θ ≤ 1) (hz : ∀ j, ∀ᵐ θ ∂κ, Z θ ≤ z j θ + d j θ)
    {C : ℝ} (hc : 0 ≤ C) (ctrl : ∀ j δ, 0 < δ → Control κ (v j) (z j) δ C) :
    (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (Z θ) ∂κ) = 0 := by
  let A := {θ | V θ = 0}
  have ha : MeasurableSet A := measurableSet_eq_fun hV measurable_const
  have hia := hZ.indicator ha
  have hna : 0 ≤ᵐ[κ] A.indicator Z := by
    filter_upwards [hn] with θ h
    by_cases e : θ ∈ A
    · rw [Set.indicator_of_mem e]; exact h
    · rw [Set.indicator_of_notMem e]; exact le_rfl
  let L := ∫ θ, A.indicator Z θ ∂κ
  have le (δ : ℝ) (hp : 0 < δ) : L ≤ C * δ := by
    have lim := (tendsto_const_nhds (x:=C*δ) |>.add (hv.const_mul δ⁻¹)).add hd
    rw [mul_zero, add_zero, add_zero] at lim
    refine ge_of_tendsto' lim fun j => ?_
    obtain ⟨F, fi, fn, fs, fb⟩ := ctrl j δ hp
    have hi' : Integrable (fun θ => F θ + δ⁻¹ * |V θ - v j θ|) κ :=
      fi.add ((hi j).const_mul _)
    calc
      L ≤ ∫ θ, (F θ + δ⁻¹ * |V θ - v j θ|) + d j θ ∂κ := by
        apply integral_mono_ae hia (hi'.add (di j))
        filter_upwards [hz j] with θ h
        change A.indicator Z θ ≤ F θ + δ⁻¹ * |V θ - v j θ| + d j θ
        have he := mul_nonneg (inv_pos.mpr hp).le (abs_nonneg (V θ - v j θ))
        by_cases e : θ ∈ A
        · rw [Set.indicator_of_mem e]
          apply h.trans
          apply add_le_add _ le_rfl
          by_cases small : v j θ ≤ δ
          · exact (fs θ small).trans (le_add_of_nonneg_right he)
          · apply (hu j θ).trans
            apply le_trans _ (le_add_of_nonneg_left (fn θ))
            rw [show V θ = 0 from e, zero_sub, abs_neg]
            exact (inv_mul_cancel₀ hp.ne').symm.le.trans
              (mul_le_mul_of_nonneg_left ((le_of_not_ge small).trans (le_abs_self _))
                (inv_pos.mpr hp).le)
        · rw [Set.indicator_of_notMem e]
          exact add_nonneg (add_nonneg (fn θ) he) (dn j θ)
      _ ≤ _ := by
        rw [integral_add hi' (di j), integral_add fi ((hi j).const_mul _), integral_const_mul]
        exact add_le_add (add_le_add fb le_rfl) le_rfl
  have h0 : L ≤ 0 := by
    by_contra! pos
    have hp := add_pos_of_nonneg_of_pos hc zero_lt_one
    have e := div_pos pos hp
    have eq := mul_div_cancel₀ L hp.ne'
    linarith only [le _ e, e, eq]
  have hx := (integral_eq_zero_iff_of_nonneg_ae hna hia).mp
    (h0.antisymm (integral_nonneg_of_ae hna))
  apply Eq.trans (lintegral_congr_ae _) lintegral_zero
  filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem ha] with θ he ea
  rw [Set.indicator_of_mem ea] at he
  rw [he]
  exact ENNReal.ofReal_zero

private theorem unit_loss {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (x-y)^2 ≤ 1 := by
  have e : |x-y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa only [sq_abs] using pow_le_one₀ (n:=2) (abs_nonneg _) e

private theorem loss_drift {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) : (x-y)^2 ≤ (x-z)^2 + 2*|y-z| := by
  have b : |(x-y)+(x-z)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [sq_sub_sq, abs_mul, show x-y-(x-z) = z-y by ring, abs_sub_comm z y]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

namespace Prediction
variable [IsProbabilityMeasure κ] {a : ℕ} {ha : 2 ≤ a} {T : Θ ≃ᵐ Θ}
  {X : Θ → Point} {m1 m2 : Θ → ℝ} (H : Prediction κ ha T X m1 m2)

include H

theorem first :
    (∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0}, ENNReal.ofReal (((X θ).val - m1 θ)^2) ∂κ) =
      ∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0}, ENNReal.ofReal (m2 θ - (m1 θ)^2) ∂κ := by
  have hs := measurableSet_eq_fun H.v_meas (measurable_const (a:=(0:ℝ)))
  have hz : (∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0},
      ENNReal.ofReal (m2 θ - (m1 θ)^2) ∂κ) = 0 := by
    exact setLIntegral_eq_zero hs (fun _ h => ENNReal.ofReal_eq_zero.mpr
      (show _ = (0:ℝ) from h).le)
  rw [hz]
  have hi : Integrable (fun θ => ((X θ).val - m1 θ)^2) κ := by
    apply Projection.unit_int κ _ ((H.value_meas.sub H.meas1).pow_const 2)
    filter_upwards [H.unit1] with θ h
    exact ⟨sq_nonneg _, unit_loss ⟨(X θ).property.1,(X θ).property.2.le⟩ h⟩
  let D (j : ℕ) (θ : Θ) := 2 * |m1 θ - pastMoment κ ha T X 1 j θ|
  have di (j : ℕ) : Integrable (D j) κ := by
    have him := Projection.unit_int κ _ H.meas1 H.unit1
    exact ((him.sub (past_integrable κ ha T X H.hX 1 j)).abs.const_mul 2)
  have dl : Tendsto (fun j => ∫ θ, D j θ ∂κ) atTop (𝓝 0) := by
    simp only [D, integral_const_mul]
    simpa only [mul_zero] using H.limit1.const_mul 2
  refine Control.zero _ _ (pastV κ ha T X) (lossAt κ ha T X) D H.v_meas hi
    (Eventually.of_forall (fun _ => sq_nonneg _)) H.error_int H.error_limit di
    (fun _ _ => mul_nonneg two_pos.le (abs_nonneg _)) dl ?_ ?_ zero_le_one
    (fun j _ hd => H.first_control j hd)
  · exact fun j θ => unit_loss ⟨(X θ).property.1,(X θ).property.2.le⟩ (H.m_unit j θ)
  · intro j
    filter_upwards [H.unit1] with θ h
    exact loss_drift ⟨(X θ).property.1,(X θ).property.2.le⟩ h (H.m_unit j θ)

theorem next_zero : (∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0},
    ENNReal.ofReal (m2 (T θ) - (m1 (T θ))^2) ∂κ) = 0 := by
  let V := fun θ => m2 θ - (m1 θ)^2
  let Z := fun j θ => pastV κ ha T X (j+1) (T θ)
  let D := fun j θ => |V (T θ) - Z j θ|
  have di (j : ℕ) : Integrable (D j) κ :=
    H.hT.integrable_comp_of_integrable (H.error_int (j+1))
  have dl : Tendsto (fun j => ∫ θ, D j θ ∂κ) atTop (𝓝 0) := by
    have e (j : ℕ) : (∫ θ, D j θ ∂κ) = ∫ θ, |V θ - pastV κ ha T X (j+1) θ| ∂κ :=
      H.hT.integral_comp' (fun θ => |V θ - pastV κ ha T X (j+1) θ|)
    simp only [e]
    exact H.error_limit.comp (tendsto_add_atTop_nat 1)
  refine Control.zero V (fun θ => V (T θ)) (pastV κ ha T X) Z D H.v_meas
    (H.hT.integrable_comp_of_integrable H.v_int) (H.hT.quasiMeasurePreserving.ae H.nn)
    H.error_int H.error_limit di (fun _ _ => abs_nonneg _) dl
    (fun _ _ => (H.v_unit _ _).2) ?_ (sq_nonneg (a:ℝ)) (fun j _ hd => H.next_control j hd)
  exact fun j => Eventually.of_forall (fun θ =>
    sub_le_iff_le_add'.mp (le_abs_self (V (T θ) - Z j θ)))

theorem next (digit : Θ → ℝ) :
    (∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0}, ENNReal.ofReal (m2 (T θ) - (m1 (T θ))^2) ∂κ) ≤
      ∫⁻ θ in {θ | m2 θ - (m1 θ)^2 = 0},
        ENNReal.ofReal (((X (T θ)).val - ((a:ℝ) * m1 θ - digit θ))^2) ∂κ :=
  H.next_zero.trans_le bot_le

#print axioms Control.zero
#print axioms first
#print axioms next_zero
#print axioms next
end Prediction
end PrefixTree
