import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Positivity of the conditional variance

Two projection statements are needed only on the zero-variance event.
First, the prediction error vanishes there. The digit recursion turns this
prediction into an exact predictor of the next value there. The second
projection inequality then makes the zero-variance event forward invariant
modulo null sets. Ergodicity and non-exactness rule it out.
-/

open MeasureTheory Filter
noncomputable section
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ)

theorem zero_variance_agree (Y m V : Θ → ℝ) (hY : Measurable Y) (hm : Measurable m)
    (hV : Measurable V)
    (hfirst : (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal ((Y θ - m θ) ^ 2) ∂κ) =
      ∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (V θ) ∂κ) :
    ∀ᵐ θ ∂κ, V θ = 0 → Y θ = m θ := by
  have hs : MeasurableSet {θ | V θ = 0} := measurableSet_eq_fun hV measurable_const
  have hz : (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (V θ) ∂κ) = 0 := by
    apply (lintegral_eq_zero_iff hV.ennreal_ofReal).mpr
    filter_upwards [ae_restrict_mem hs] with θ hθ
    exact ENNReal.ofReal_eq_zero.mpr (show V θ = 0 from hθ).le
  have hsq : Measurable (fun θ => ENNReal.ofReal ((Y θ - m θ) ^ 2)) :=
    ((hY.sub hm).pow_const 2).ennreal_ofReal
  have he := (lintegral_eq_zero_iff hsq).mp (hfirst.trans hz)
  apply (ae_restrict_iff' hs).mp
  filter_upwards [he] with θ hθ
  have hn : (Y θ - m θ) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hθ
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hn.antisymm (sq_nonneg _)))

theorem zero_variance_forward (τ : Θ → Θ) (hτ : MeasurePreserving τ κ κ) (a : ℕ)
    (Y m V digit : Θ → ℝ) (hV : Measurable V) (hnn : ∀ᵐ θ ∂κ, 0 ≤ V θ)
    (hshift : ∀ᵐ θ ∂κ, Y (τ θ) = (a : ℝ) * Y θ - digit θ)
    (he : ∀ᵐ θ ∂κ, V θ = 0 → Y θ = m θ)
    (hnext : (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (V (τ θ)) ∂κ) ≤
      ∫⁻ θ in {θ | V θ = 0},
        ENNReal.ofReal ((Y (τ θ) - ((a : ℝ) * m θ - digit θ)) ^ 2) ∂κ) :
    ∀ᵐ θ ∂κ, V θ = 0 → V (τ θ) = 0 := by
  have hs : MeasurableSet {θ | V θ = 0} := measurableSet_eq_fun hV measurable_const
  have hz : (∫⁻ θ in {θ | V θ = 0},
      ENNReal.ofReal ((Y (τ θ) - ((a : ℝ) * m θ - digit θ)) ^ 2) ∂κ) = 0 := by
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hshift, ae_restrict_of_ae he]
      with θ hθ hrec hpred
    rw [hrec, hpred hθ, sub_self, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
  have h0 := (hnext.trans_eq hz).antisymm bot_le
  have hr := (lintegral_eq_zero_iff (hV.comp hτ.measurable).ennreal_ofReal).mp h0
  apply (ae_restrict_iff' hs).mp
  filter_upwards [hr, ae_restrict_of_ae (hτ.quasiMeasurePreserving.ae hnn)] with θ hθ hn
  exact (ENNReal.ofReal_eq_zero.mp hθ).antisymm hn

variable [IsProbabilityMeasure κ]

theorem ergodic_positive (τ : Θ → Θ) (hτ : Ergodic τ κ)
    (Y m V : Θ → ℝ) (hV : Measurable V) (hnn : ∀ᵐ θ ∂κ, 0 ≤ V θ)
    (he : ∀ᵐ θ ∂κ, V θ = 0 → Y θ = m θ)
    (hf : ∀ᵐ θ ∂κ, V θ = 0 → V (τ θ) = 0)
    (hne : ¬(Y =ᵐ[κ] m)) : ∀ᵐ θ ∂κ, 0 < V θ := by
  have hs : MeasurableSet {θ | V θ = 0} := measurableSet_eq_fun hV measurable_const
  rcases hτ.ae_empty_or_univ_of_ae_le_preimage hs.nullMeasurableSet hf with h | h
  · filter_upwards [eventuallyEqSet_iff.mp h, hnn] with θ hθ hn
    exact hn.lt_of_ne (fun e => (hθ.mp e.symm).elim)
  · exfalso
    apply hne
    filter_upwards [eventuallyEqSet_iff.mp h, he] with θ hθ hpred
    exact hpred (hθ.mpr (Set.mem_univ θ))

theorem variance_positive (τ : Θ → Θ) (hτ : Ergodic τ κ) (a : ℕ)
    (Y m V digit : Θ → ℝ) (hY : Measurable Y) (hm : Measurable m) (hV : Measurable V)
    (hnn : ∀ᵐ θ ∂κ, 0 ≤ V θ)
    (hshift : ∀ᵐ θ ∂κ, Y (τ θ) = (a : ℝ) * Y θ - digit θ)
    (hfirst : (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal ((Y θ - m θ) ^ 2) ∂κ) =
      ∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (V θ) ∂κ)
    (hnext : (∫⁻ θ in {θ | V θ = 0}, ENNReal.ofReal (V (τ θ)) ∂κ) ≤
      ∫⁻ θ in {θ | V θ = 0},
        ENNReal.ofReal ((Y (τ θ) - ((a : ℝ) * m θ - digit θ)) ^ 2) ∂κ)
    (hne : ¬(Y =ᵐ[κ] m)) : ∀ᵐ θ ∂κ, 0 < V θ := by
  have he := zero_variance_agree κ Y m V hY hm hV hfirst
  have hf := zero_variance_forward κ τ hτ.toMeasurePreserving a Y m V digit hV hnn hshift he hnext
  exact ergodic_positive κ τ hτ Y m V hV hnn he hf hne

#print axioms zero_variance_agree
#print axioms zero_variance_forward
#print axioms ergodic_positive
#print axioms variance_positive
end PrefixTree
