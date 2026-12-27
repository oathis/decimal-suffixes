import CircleProjection
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Removing the maximal digit endpoint

Under ergodicity the value-one event is null unless the first digit is
almost surely maximal. Applying this to the current and next values
identifies the first canonical digit. Stationarity gives all the others.
-/
open CircleDigits CircleRefinement MeasureTheory SymbolicCarries Filter
noncomputable section
namespace DigitReversal

private theorem endpoint {a : ℕ} (ha : 2 ≤ a) (d : Digits a) (h : value d = 1) :
    value (shift d) = 1 ∧ (d 0).val = a-1 := by
  have step := shift_value ha d
  rw [h, mul_one] at step
  have ub : value (shift d) ≤ 1 := (range_value ha (shift d)).2
  have dig : (d 0).val + 1 ≤ a := (d 0).isLt
  have lo : ((d 0).val:ℝ) + 1 ≤ a := by exact_mod_cast dig
  have hi : (a:ℝ) ≤ ((d 0).val:ℝ) + 1 := by linarith only [step,ub]
  have hi' : a ≤ (d 0).val + 1 := by exact_mod_cast hi
  exact ⟨by linarith only [step,lo,hi], by omega⟩

private theorem first_digit {a : ℕ} (ha : 2 ≤ a) (d : Digits a)
    (hx : value d < 1) (hy : value (shift d) < 1) :
    encode ha (imagePoint d) 0 = d 0 := by
  have eq : (imagePoint d).val = value d := Int.fract_eq_self.mpr ⟨(range_value ha d).1,hx⟩
  apply Fin.ext
  change ⌊(a:ℝ) * (imagePoint d).val⌋₊ = _
  rw [eq, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (range_value ha d).1)]
  have step := shift_value ha d
  have lo := (range_value ha (shift d)).1
  constructor <;> linarith

theorem canonical_ae {a : ℕ} (ha : 2 ≤ a) {Θ : Type*} [MeasurableSpace Θ]
    (κ : Measure Θ) [IsProbabilityMeasure κ] (S : Θ → Θ) (he : Ergodic S κ)
    (F : Θ → Digits a) (hF : Measurable F) (hshift : ∀ θ, F (S θ) = shift (F θ))
    (hne : ¬(∀ᵐ θ ∂κ, (F θ 0).val = a-1)) :
    ∀ᵐ θ ∂κ, encode ha (imagePoint (F θ)) = F θ := by
  let A := {θ | value (F θ) = 1}
  have hm : MeasurableSet A :=
    measurableSet_eq_fun ((continuous_value ha).measurable.comp hF) measurable_const
  have forward : ∀ᵐ θ ∂κ, θ ∈ A → S θ ∈ A := by
    refine Eventually.of_forall fun θ h => ?_
    change value (F (S θ)) = 1
    rw [hshift]
    exact (endpoint ha (F θ) h).1
  have proper : ∀ᵐ θ ∂κ, value (F θ) < 1 := by
    rcases he.ae_empty_or_univ_of_ae_le_preimage hm.nullMeasurableSet forward with h | h
    · filter_upwards [eventuallyEqSet_iff.mp h] with θ e
      exact (range_value ha (F θ)).2.lt_of_ne (fun eq => (e.mp eq).elim)
    · exfalso
      apply hne
      filter_upwards [eventuallyEqSet_iff.mp h] with θ e
      exact (endpoint ha (F θ) (e.mpr (Set.mem_univ θ))).2
  have digit (n : ℕ) : ∀ᵐ θ ∂κ, encode ha (imagePoint (F θ)) n = F θ n := by
    induction n with
    | zero =>
      filter_upwards [proper, he.toMeasurePreserving.quasiMeasurePreserving.ae proper] with θ e f
      rw [hshift] at f
      exact first_digit ha _ e f
    | succ n ih =>
      filter_upwards [he.toMeasurePreserving.quasiMeasurePreserving.ae ih] with θ e
      rw [hshift, shift_factor ha, encode_times ha] at e
      exact e
  filter_upwards [ae_all_iff.mpr digit] with θ h
  exact funext h

#print axioms canonical_ae
end DigitReversal
