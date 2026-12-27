import DigitInteger
import DigitEndpoint

/-!
# The ergodic circle law of reversed digits

The infinite past realizes multiplication by a as a factor of the
inverse transformation. Canonical base-a prefixes agree almost surely
with that past. Translating by n steps gives the integer formed from
the first n forward observations with ascending positional weights.
-/

open CircleDigits CircleRefinement MeasureTheory SymbolicCarries Filter
noncomputable section
namespace DigitReversal

variable {a : ℕ} (ha : 2 ≤ a) {Θ : Type*} [MeasurableSpace Θ]
  (κ : Measure Θ) [IsProbabilityMeasure κ] (T : Θ ≃ᵐ Θ) (hT : Ergodic T κ)
  (D : Θ → Fin a) (hD : Measurable D)
  (hne : ¬(∀ᵐ θ ∂κ, (D θ).val = a-1))

def point (θ : Θ) : Point := imagePoint (past T D θ)

include ha hD in
theorem point_measurable : Measurable (point T D) :=
  (measurable_imagePoint ha).comp (past_measurable T D hD)

include ha in
theorem point_step (θ : Θ) : point T D (T.symm θ) = times a (point T D θ) := by
  rw [point, point, past_shift, shift_factor ha]

include ha hT hD hne in
theorem point_canonical : ∀ᵐ θ ∂κ, encode ha (point T D θ) = past T D θ := by
  apply canonical_ae ha κ T.symm hT.symm (past T D) (past_measurable T D hD) (past_shift T D)
  intro h
  apply hne
  filter_upwards [hT.toMeasurePreserving.quasiMeasurePreserving.ae h] with θ hθ
  rwa [past_first] at hθ

include ha hT hD hne in
theorem prefix_identity (n : ℕ) :
    ∀ᵐ θ ∂κ, cell ha n (point T D ((T^[n]) θ)) = U T D n θ := by
  have hc := point_canonical ha κ T hT D hD hne
  filter_upwards [(hT.toMeasurePreserving.iterate n).quasiMeasurePreserving.ae hc] with θ hθ
  exact congrArg (symbol n) hθ

include ha hT hD hne in
theorem digit_mass (n : ℕ) (i : Fin (a ^ n)) :
    (κ.map (point T D)).real {x | cell ha n x = i} = κ.real {θ | U T D n θ = i} := by
  let A := {x | cell ha n x = i}
  have hm : MeasurableSet A := (measurableSet_singleton i).preimage
    ((continuous_symbol ha n).measurable.comp (measurable_encode ha))
  have hp := point_measurable ha T D hD
  have he := (hT.toMeasurePreserving.iterate n).measureReal_preimage
    (hm.preimage hp).nullMeasurableSet
  change (κ.map (point T D)).real A = _
  rw [measureReal_def, Measure.map_apply hp hm]
  change κ.real ((point T D) ⁻¹' A) = _
  rw [← he, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [prefix_identity ha κ T hT D hD hne n] with θ hθ
  change cell ha n (point T D ((T^[n]) θ)) = i ↔ U T D n θ = i
  rw [hθ]

include ha hT hD hne in
theorem exists_law :
    ∃ ν : Measure Point, IsProbabilityMeasure ν ∧ Ergodic (times a) ν ∧
      ∀ n (i : Fin (a ^ n)), ν.real {x | cell ha n x = i} = κ.real {θ | U T D n θ = i} := by
  have hp := point_measurable ha T D hD
  have hg : MeasurePreserving (point T D) κ (κ.map (point T D)) := ⟨hp, rfl⟩
  refine ⟨κ.map (point T D), (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr
    inferInstance, ?_, digit_mass ha κ T hT D hD hne⟩
  exact hg.ergodic_of_ergodic_semiconj hT.symm (measurable_times a) (point_step ha T D)

#print axioms point_measurable
#print axioms point_step
#print axioms point_canonical
#print axioms prefix_identity
#print axioms digit_mass
#print axioms exists_law
end DigitReversal
