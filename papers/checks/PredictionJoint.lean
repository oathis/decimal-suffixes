import PredictionWindow
import PastRatios

/-! The conditional bound applies to genuine successive digit blocks. -/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real HeavyCells
open scoped Topology
noncomputable section
namespace PredictionCost
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

variable {a : ℕ} (ha : 2 ≤ a)
  (X : Θ → Point) (hX : Measurable X)

omit [IsProbabilityMeasure κ] in
theorem joint_info (j n : ℕ) :
    info κ (fun θ => (cell ha j (X θ), cell ha n ((times a)^[j] (X θ)))) =
      info κ (fun θ => cell ha (j+n) (X θ)) := by
  funext θ
  have e : {z | (cell ha j (X z),cell ha n ((times a)^[j] (X z))) =
      (cell ha j (X θ),cell ha n ((times a)^[j] (X θ)))} =
      {z | cell ha (j+n) (X z) = cell ha (j+n) (X θ)} := by
    ext z
    have eq := split_cell ha (Nat.le_add_right j n) (X z) (X θ)
    rw [show j+n-j=n by omega] at eq
    simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
    exact eq.symm
  simp only [info, prob, e]

include hX in
theorem joint_bound (j n : ℕ) (f : ℕ → ℝ) :
    (∫ θ, info κ (fun z => cell ha (j+n) (X z)) θ ∂κ) ≤
      (∫ θ, info κ (fun z => cell ha j (X z)) θ ∂κ) +
      charge (a^n) * (∫ θ, |((times a)^[j] (X θ)).val - f (cell ha j (X θ)).val| ∂κ) + 6 := by
  let I (θ : Θ) := cell ha j (X θ)
  let Y (θ : Θ) := (times a)^[j] (X θ)
  let J (θ : Θ) := cell ha n (Y θ)
  have hi : Measurable I := circle_meas ha X hX j
  have hy : Measurable Y := ((measurable_times a).iterate j).comp hX
  have hj : Measurable J := circle_meas ha Y hy n
  let w (i : Word a j) := guess (a^n) (f i.val)
  rw [← joint_info]
  apply (conditional κ I J hi hj w (fun _ _ => guess_pos _ _ _) 6
    (fun _ => guess_size _ _)).trans
  refine add_le_add_left (add_le_add_right ?_ _) _
  rw [← integral_const_mul]
  have h1 : Integrable (fun θ => (Y θ).val) κ := by
    simpa only [pow_one] using present_integrable κ Y hy 1
  have h2 : Integrable (fun θ => f (I θ).val) κ :=
    (observe κ I hi (fun i => f i.val)).1
  exact integral_mono ((observe κ (fun θ => (I θ,J θ)) (hi.prodMk hj)
    (fun p => -log (w p.1 p.2))).1) ((h1.sub h2).abs.const_mul _)
    (fun θ => guess_bound ha n (f (I θ).val) (Y θ))

#print axioms joint_info
#print axioms joint_bound
end PredictionCost
