import ConvolutionTheorem

/-!
# The convolution theorem with the definitions expanded

The statement below uses only Mathlib objects. The map and the sum both use
fractional parts on the half-open interval. The entropy hypothesis takes the
infimum over all positive lengths, counting entropy in base-a units.
The output indexed by m has m+1 independent summands. The final infimum
uses Borel sets of positive mass and the Hausdorff dimension of their images
in the real line.
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ConvolutionTheorem

theorem explicit_main {a : ℕ} (ha : 2 ≤ a)
    (ν : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure ν]
    (he : Ergodic (fun x : Set.Ico (0 : ℝ) 1 =>
      (⟨Int.fract (a * x.val), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
        Set.Ico (0 : ℝ) 1)) ν)
    (hp : 0 < sInf (Set.range (fun n : ℕ =>
      (∑ i : Fin (a^(n+1)), (fun p : ℝ => -(p * Real.log p) / Real.log a)
        (ν.real {x | ⌊(↑(a^(n+1) : ℕ) : ℝ) * x.val⌋₊ = i.val})) /
          (↑(n+1 : ℕ) : ℝ)))) :
    Tendsto (fun m : ℕ =>
      let σ := (Measure.pi (fun _ : Fin (m+1) => ν)).map
        (fun w => (⟨Int.fract (∑ i, (w i).val), Int.fract_nonneg _, Int.fract_lt_one _⟩ :
          Set.Ico (0 : ℝ) 1))
      sInf {r : ℝ | ∃ E : Set (Set.Ico (0 : ℝ) 1), MeasurableSet E ∧ 0 < σ E ∧
        r = (dimH (Subtype.val '' E : Set ℝ)).toReal}) atTop (𝓝 1) := by
  apply ConvolutionTheorem.main ha ν he
  unfold CircleRefinement.circleRate CylinderSpace.rate CylinderSpace.slope CircleRefinement.circleH
  simpa only [← CircleRefinement.cell_floor ha, Fin.val_inj] using hp

#print axioms explicit_main
end ConvolutionTheorem
