import PastProjection
import RatioLimit
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Obtaining the first two predictors on the two-sided system

Apply the ratio convergence theorem to the current coordinate and its
square using the same increasing past partitions. Ergodicity is needed
later for positivity. Here measure preservation suffices.
-/

noncomputable section
open CircleDigits MeasureTheory Filter
open scoped Topology
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  {a : ℕ} (ha : 2 ≤ a) (T : Θ ≃ᵐ Θ)

theorem past_moment_exists (X : Θ → Point) (hX : Measurable X)
    (equiv : ∀ θ, X (T θ) = times a (X θ)) (k : ℕ) :
    ∃ m : Θ → ℝ, Measurable m ∧ (∀ᵐ θ ∂κ, 0 ≤ m θ ∧ m θ ≤ 1) ∧
      Tendsto (fun j => ∫ θ, |m θ - pastMoment κ ha T X k j θ| ∂κ) atTop (𝓝 0) := by
  have refines (i j : ℕ) (hij : i ≤ j) (x y : Θ)
      (h : pastKey ha T X j x = pastKey ha T X j y) :
      pastKey ha T X i x = pastKey ha T X i y := by
    rw [past_nested ha T X equiv hij x, past_nested ha T X equiv hij y, h]
  apply ratio_limit κ _ (past_finite ha T X) (past_fibers ha T X hX) refines
    (fun θ => (X θ).val ^ k) ((measurable_subtypeVal.comp hX).pow_const k)
  exact Eventually.of_forall fun θ =>
    ⟨pow_nonneg (X θ).property.1 _, pow_le_one₀ (X θ).property.1 (X θ).property.2.le⟩

theorem prediction_of_preserving (hT : MeasurePreserving T κ κ)
    (X : Θ → Point) (hX : Measurable X) (equiv : ∀ θ, X (T θ) = times a (X θ)) :
    ∃ m1 m2 : Θ → ℝ, Prediction κ ha T X m1 m2 := by
  obtain ⟨m1,h1,u1,l1⟩ := past_moment_exists κ ha T X hX equiv 1
  obtain ⟨m2,h2,u2,l2⟩ := past_moment_exists κ ha T X hX equiv 2
  exact ⟨m1,m2,hT,hX,equiv,h1,h2,u1,u2,l1,l2⟩

theorem prediction_exists (he : Ergodic T κ) (X : Θ → Point) (hX : Measurable X)
    (equiv : ∀ θ, X (T θ) = times a (X θ)) :
    ∃ m1 m2 : Θ → ℝ, Prediction κ ha T X m1 m2 :=
  prediction_of_preserving κ ha T he.toMeasurePreserving X hX equiv

#print axioms past_moment_exists
#print axioms prediction_of_preserving
#print axioms prediction_exists
end PrefixTree
