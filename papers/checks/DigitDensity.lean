import DigitCorrelation
import DigitSmoothing

/-!
# Positive density of nonzero digits

A vanishing nonzero-digit frequency forces the one-digit law to be
concentrated at zero. Its entropy then vanishes, contradicting the
positive-rate hypothesis already at block length one.
-/
noncomputable section
open MeasureTheory Filter Finset DigitReversal PrefixTree
namespace ActualDigits

theorem density_pos {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
    (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)
    (hp : DigitReversal.PositiveRate DecimalSmoothing.ten κ T D hD) :
    0 < density κ D := by
  apply (density_unit κ D hD).1.lt_of_ne
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg
    (fun θ => (flag_unit D θ).1) (flag_integrable κ D hD)).mp hz.symm
  have one : ∀ᵐ θ ∂κ, (U T D 1 θ).val = 0 := by
    filter_upwards [he] with θ h
    have hd : (D θ).val = 0 := by
      by_contra e
      change flag D θ = 0 at h
      simp [flag,e] at h
    simp [U_val, hd]
  obtain ⟨c, hc, low⟩ := hp
  have lower := low 1
  rw [Nat.cast_one, one_mul, H] at lower
  have atom (i : Fin (10^1)) (_ : i ∈ univ) :
      -((law DecimalSmoothing.ten κ T D hD 1).p i *
        Real.log ((law DecimalSmoothing.ten κ T D hD 1).p i)) = 0 := by
    have eq : κ.real {θ | U T D 1 θ = i} = κ.real {θ : Θ | 0 = i.val} := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [one] with θ hθ
      simp [Fin.ext_iff,hθ]
    change -(κ.real {θ | U T D 1 θ = i} * Real.log (κ.real {θ | U T D 1 θ = i})) = 0
    rw [eq]
    by_cases h : 0 = i.val <;> simp [h]
  rw [sum_eq_zero atom] at lower
  exact hc.not_ge lower

#print axioms density_pos
end ActualDigits
