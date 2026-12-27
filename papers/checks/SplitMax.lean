import InvariantSplit
import EntropySplit

/-!
# A nonergodic maximizer splits into two distinct maximizers

The components remain on the original digit space, and every measurable
event satisfies the same convex combination identity.
-/

noncomputable section
open MeasureTheory ActualDigits
namespace PathSource

theorem split_max {M : Marking} {μ : Measure Seq} [IsProbabilityMeasure μ] {h : ℝ}
    (hl : legal M μ) (hh : high μ h)
    (max : ∀ ν : Measure Seq, ∀ [IsProbabilityMeasure ν], legal M ν → ∀ r, high ν r → r ≤ h)
    (bad : ¬ Ergodic S μ) :
    ∃ ν ξ : Measure Seq, IsProbabilityMeasure ν ∧ IsProbabilityMeasure ξ ∧
      legal M ν ∧ legal M ξ ∧ high ν h ∧ high ξ h ∧ ν ≠ ξ ∧
      ∃ p : ℝ, 0 < p ∧ p < 1 ∧
        ∀ E, MeasurableSet E → μ.real E = p * ν.real E + (1-p) * ξ.real E := by
  obtain ⟨ν, ξ, pn, px, hn, hx, ne, p, hp, hu, mix⟩ := Split.decompose hl bad
  let _ : IsProbabilityMeasure ν := pn
  let _ : IsProbabilityMeasure ξ := px
  have hq := sub_pos.mpr hu
  refine ⟨ν, ξ, pn, px, hn, hx, ?_, ?_, ne, p, hp, hu, mix⟩
  · exact Split.component hh hn hx (max ξ hx) hp hq (by ring) mix
  · apply Split.component hh hx hn (max ν hn) hq hp (by ring)
    intro E hE
    exact (mix E hE).trans (add_comm _ _)

#print axioms split_max
end PathSource
