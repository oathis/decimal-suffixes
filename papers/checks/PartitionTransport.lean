import PartitionRate

/-! Finite-partition entropy is unchanged by an invertible measurable
change of coordinates. A measurable factor can only decrease it. -/
open MeasureTheory Finset
noncomputable section
namespace Generator

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {T : Ω → Ω} {S : Ξ → Ξ}

theorem partition_transport {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    (hS : Measurable S) (h : Function.Semiconj f T S)
    {b : ℕ} (g : Ξ → Fin b) (hg : Measurable g) :
    partitionRate μ T (g ∘ f) = partitionRate ν S g := by
  unfold partitionRate
  congr 1
  funext n
  have e (x : Ω) : names T (g ∘ f) n x = names S g n (f x) := by
    funext i
    exact congrArg g (h.iterate_right i.val x)
  have mass (i : Fin n → Fin b) :
      μ.real {x | names T (g ∘ f) n x = i} = ν.real {y | names S g n y = i} := by
    have hb : MeasurableSet {y | names S g n y = i} :=
      (measurableSet_singleton i).preimage (names_meas S g hS hg n)
    rw [← hf.measureReal_preimage hb.nullMeasurableSet]
    simp only [e]
    rfl
  simp only [entropy, mass]

theorem KS_factor {f : Ω → Ξ} (hf : MeasurePreserving f μ ν)
    (hS : Measurable S) (h : Function.Semiconj f T S) : KS ν S ≤ KS μ T := by
  unfold KS
  refine iSup_le fun b => iSup_le fun hb => iSup_le fun g => iSup_le fun hg => ?_
  rw [← partition_transport hf hS h g hg]
  exact partition_le μ T (g ∘ f) hb (hg.comp hf.measurable)

theorem KS_transport (e : Ω ≃ᵐ Ξ) (he : MeasurePreserving e μ ν)
    (hT : Measurable T) (hS : Measurable S) (h : Function.Semiconj e T S) :
    KS μ T = KS ν S := by
  apply le_antisymm _ (KS_factor he hS h)
  apply KS_factor (he.symm e) hT
  intro y
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

#print axioms partition_transport
#print axioms KS_factor
#print axioms KS_transport
end Generator
