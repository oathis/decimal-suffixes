import Prediction

/-!
# One-digit conditional prediction on a small-variance event
-/
noncomputable section
open CircleDigits CircleRefinement MeasureTheory Filter
open scoped Topology
namespace PrefixTree
variable {Θ : Type*} [MeasurableSpace Θ] {a : ℕ}

def Control (κ : Measure Θ) (V Z : Θ → ℝ) (δ C : ℝ) : Prop :=
  ∃ F : Θ → ℝ, Integrable F κ ∧ (∀ θ, 0 ≤ F θ) ∧
    (∀ θ, V θ ≤ δ → Z θ ≤ F θ) ∧ (∫ θ, F θ ∂κ) ≤ C * δ

namespace Prediction
variable {κ : Measure Θ} [IsProbabilityMeasure κ] {ha : 2 ≤ a} {T : Θ ≃ᵐ Θ}
  {X : Θ → Point} {m1 m2 : Θ → ℝ} (H : Prediction κ ha T X m1 m2)

def lossAt (κ : Measure Θ) (ha : 2 ≤ a) (T : Θ ≃ᵐ Θ) (X : Θ → Point)
    (j : ℕ) (θ : Θ) := ((X θ).val - pastMoment κ ha T X 1 j θ)^2

include H

theorem first_cut (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun θ => if pastV κ ha T X j θ ≤ δ then lossAt κ ha T X j θ else 0) κ ∧
    (∫ θ, if pastV κ ha T X j θ ≤ δ then lossAt κ ha T X j θ else 0 ∂κ) ≤ δ := by
  let K := pastKey ha T X j
  let Y := fun θ => (X θ).val
  have q := Projection.project κ K Y H.value_meas
    (fun t => ⟨(X t).property.1,(X t).property.2.le⟩)
    (past_finite ha T X j) (past_fibers ha T X H.hX j)
    (fun r => Projection.var κ K Y r ≤ δ) (ratio κ K Y)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at q
  have e : (∫ θ, if Projection.var κ K Y (K θ) ≤ δ then
      (Y θ - ratio κ K Y (K θ))^2 else 0 ∂κ) ≤ δ := by
    apply q.2.2.trans_le
    have l := integral_mono q.2.1 (integrable_const δ) (fun θ =>
      show (if Projection.var κ K Y (K θ) ≤ δ then Projection.var κ K Y (K θ) else 0) ≤ δ
        by split <;> first | assumption | exact hd.le)
    rwa [integral_const, probReal_univ, one_smul] at l
  simp only [lossAt, pastMoment, pow_one]
  exact ⟨q.1,e⟩

theorem first_control (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Control κ (pastV κ ha T X j) (lossAt κ ha T X j) δ 1 := by
  obtain ⟨h1,h2⟩ := H.first_cut j hd
  refine ⟨_,h1,?_,?_,by rw [one_mul]; exact h2⟩
  · intro θ
    split
    · exact sq_nonneg _
    · exact le_rfl
  · intro θ h
    rw [ite_eq_left h]

omit H [IsProbabilityMeasure κ] in
theorem prev_key (j : ℕ) (θ : Θ) :
    pastKey ha T X (j+1) (T θ) / a = pastKey ha T X j θ := by
  have e := circle_nested ha (X ((T.symm)^[j] θ)) (Nat.le_succ j)
  rw [show j.succ - j = 1 by omega, pow_one] at e
  rw [pastKey, Function.iterate_succ_apply, T.symm_apply_apply]
  exact e.symm

omit [IsProbabilityMeasure κ] in
theorem next_digit (j : ℕ) (θ : Θ) :
    (X (T θ)).val = (a:ℝ)*(X θ).val - ((pastKey ha T X (j+1) (T θ) % a : ℕ):ℝ) := by
  have h := past_nested ha T X H.equiv (show 1 ≤ j+1 by omega) (T θ)
  rw [pow_one, show T θ = T^[1] θ from rfl, past_shift] at h
  change (cell ha 1 (X θ)).val = pastKey ha T X (j+1) (T θ) % a at h
  have e := circle_digits ha 1 (X θ)
  rw [pow_one] at e
  rw [← h, H.equiv]
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e.symm))

theorem next_control (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Control κ (pastV κ ha T X j) (fun θ => pastV κ ha T X (j+1) (T θ)) δ ((a:ℝ)^2) := by
  let K := pastKey ha T X j
  let U := fun θ => pastKey ha T X (j+1) (T θ)
  let Y := fun θ => (X θ).val
  let Z := fun θ => (X (T θ)).val
  let G := fun r => Projection.var κ K Y (r/a) ≤ δ
  let pred := fun r => (a:ℝ) * ratio κ K Y (r/a) - ((r % a : ℕ):ℝ)
  have finite : (Set.range U).Finite := (past_finite ha T X (j+1)).subset (by
    rintro _ ⟨θ,rfl⟩
    exact ⟨T θ,rfl⟩)
  have fibers (r : ℕ) : MeasurableSet {θ | U θ = r} :=
    (past_fibers ha T X H.hX (j+1) r).preimage T.measurable
  have q := Projection.project κ U Z (H.value_meas.comp T.measurable)
    (fun t => ⟨(X (T t)).property.1,(X (T t)).property.2.le⟩) finite fibers G pred
  have next (θ : Θ) : Projection.var κ U Z (U θ) = pastV κ ha T X (j+1) (T θ) := by
    have b := ratio_shift T κ H.hT 1 _ (past_fibers ha T X H.hX (j+1)) Y (U θ)
    have c := ratio_shift T κ H.hT 1 _ (past_fibers ha T X H.hX (j+1))
      (fun t => (Y t)^2) (U θ)
    exact congrArg₂ (fun s t : ℝ => s - t^2) c b
  have back (θ : Θ) : U θ / a = K θ := prev_key (ha:=ha) (X:=X) (T:=T) j θ
  have test (θ : Θ) : G (U θ) ↔ pastV κ ha T X j θ ≤ δ := by
    unfold G
    rw [back]
    rfl
  refine ⟨_, q.2.1, ?_, ?_, ?_⟩
  · intro θ
    split
    · rw [next]
      exact add_nonneg (H.v_unit _ _).1 (sq_nonneg _)
    · exact le_rfl
  · intro θ h
    rw [ite_eq_left ((test θ).mpr h), next]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply q.2.2.symm.trans_le
    have eq (θ : Θ) : (if G (U θ) then (Z θ - pred (U θ))^2 else 0) =
        (a:ℝ)^2 * (if pastV κ ha T X j θ ≤ δ then lossAt κ ha T X j θ else 0) := by
      by_cases h : pastV κ ha T X j θ ≤ δ
      · rw [ite_eq_left ((test θ).mpr h), ite_eq_left h]
        have d : Z θ = (a:ℝ)*Y θ - ((U θ % a : ℕ):ℝ) := H.next_digit j θ
        unfold pred
        rw [d, back, sub_sub_sub_cancel_right, ← mul_sub, mul_pow]
        simp only [lossAt, pastMoment, pow_one]
        rfl
      · rw [ite_eq_right (mt (test θ).mp h), ite_eq_right h, mul_zero]
    simp only [eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H.first_cut j hd).2 (sq_nonneg _)

#print axioms first_control
#print axioms next_control
end Prediction
end PrefixTree
