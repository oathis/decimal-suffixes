import CountableLaws
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# An extremal invariant marginal passes to almost every component

Here extremality is expressed by proportionality of invariant submeasures.
Only the barycenter, measurability on individual events and invariance
almost everywhere are needed from the family. In particular there is
no assumption about its pointwise marginal distributions.
-/
open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal
noncomputable section
namespace Mixtures
variable {X Y Θ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]
    (κ : Measure Θ) (ν : Θ → Measure Y)

abbrev Kernel : Prop := ∀ s : Set Y, MeasurableSet s → Measurable (fun θ => ν θ s)

def mixture (h : Kernel ν) : Measure Y :=
  Measure.ofMeasurable (fun s _ => ∫⁻ θ, ν θ s ∂κ) (by simp) (by
    intro f hf hd
    simp only [measure_iUnion hd hf]
    exact lintegral_tsum (fun i => (h _ (hf i)).aemeasurable))

theorem apply_mix (h : Kernel ν) {s : Set Y} (hs : MeasurableSet s) :
    mixture κ ν h s = ∫⁻ θ, ν θ s ∂κ :=
  Measure.ofMeasurable_apply _ hs

theorem map_mix (ξ : Θ → Measure X) (h : Kernel ξ) {F : X → Y} (hf : Measurable F) :
    (mixture κ ξ h).map F =
      mixture κ (fun θ => (ξ θ).map F) (by
        intro s hs
        simp only [Measure.map_apply hf hs]
        exact h _ (hf hs)) := by
  ext s hs
  rw [Measure.map_apply hf hs, apply_mix _ _ _ (hf hs), apply_mix _ _ _ hs]
  simp only [Measure.map_apply hf hs]

theorem invariant (h : Kernel ν) {T : Y → Y} (ht : Measurable T)
    (hi : ∀ᵐ θ ∂κ, (ν θ).map T = ν θ) :
    (mixture κ ν h).map T = mixture κ ν h := by
  ext s hs
  rw [Measure.map_apply ht hs, apply_mix _ _ _ (ht hs), apply_mix _ _ _ hs]
  exact lintegral_congr_ae (hi.mono (fun θ he => by
    change ν θ (T ⁻¹' s) = ν θ s
    rw [← Measure.map_apply ht hs, he]))

def Extreme (T : Y → Y) (ρ : Measure Y) :=
  ∀ ξ : Measure Y, ξ ≤ ρ → ξ.map T = ξ → ξ = ξ univ • ρ

variable [IsProbabilityMeasure κ] [∀ θ, IsProbabilityMeasure (ν θ)]
   {ρ : Measure Y} {T : Y → Y}

omit [IsProbabilityMeasure κ] in
theorem restrict_mix (h : Kernel ν) (ht : Measurable T)
    (hi : ∀ᵐ θ ∂κ, (ν θ).map T = ν θ) (he : Extreme T ρ)
    (hb : mixture κ ν h = ρ) (A : Set Θ) :
    mixture (κ.restrict A) ν h = κ A • ρ := by
  have sub : mixture (κ.restrict A) ν h ≤ ρ := by
    rw [← hb]
    apply Measure.le_iff.mpr
    intro s hs
    rw [apply_mix _ _ _ hs, apply_mix _ _ _ hs]
    exact setLIntegral_le_lintegral _ _
  have eq := he _ sub (invariant _ ν h ht (ae_restrict_of_ae hi))
  rw [apply_mix _ _ _ MeasurableSet.univ] at eq
  simpa only [measure_univ, setLIntegral_const, one_mul] using eq

theorem common_ae [CountablyGenerated Y] (h : Kernel ν) (ht : Measurable T)
    (hi : ∀ᵐ θ ∂κ, (ν θ).map T = ν θ) (he : Extreme T ρ)
    (hb : mixture κ ν h = ρ) : ∀ᵐ θ ∂κ, ν θ = ρ := by
  apply CountableLaws.simultaneously
  intro s hs
  change (fun θ => ν θ s) =ᵐ[κ] (fun _ => ρ s)
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h s hs) measurable_const
  intro A _ _
  rw [← apply_mix _ _ h hs, restrict_mix κ ν h ht hi he hb A, smul_apply,
    smul_eq_mul, setLIntegral_const, mul_comm]

#print axioms apply_mix
#print axioms map_mix
#print axioms invariant
#print axioms restrict_mix
#print axioms common_ae
end Mixtures
