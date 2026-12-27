import CircleProjection

/-!
# Projection of input marginals and joint block laws

The marginal condition is equality to the *canonical* digit law, so
almost every input is canonically represented. Consequently all input
block entropies agree exactly with the corresponding product-partition
entropies on the projected law. No assumption of independent inputs is used.
-/

open MeasureTheory CircleArrays CircleDigits CylinderSpace
noncomputable section
namespace CircleRefinement

variable {a : ℕ}

def circleBlock (ha : 2 ≤ a) (m n : ℕ) (x : Inputs) : Block a m n :=
  fun j => cell ha n (x j.val)

def circleInputH (ha : 2 ≤ a) (μ : Measure Inputs) (m n : ℕ) : ℝ :=
  ∑ j : Block a m n, (fun p : ℝ => -(p * Real.log p) / Real.log a)
    (μ.real {x | circleBlock ha m n x = j})

def circleInputRate (ha : 2 ≤ a) (μ : Measure Inputs) (m : ℕ) := rate (circleInputH ha μ m)

theorem measurable_circleBlock (ha : 2 ≤ a) (m n : ℕ) :
    Measurable (circleBlock ha m n) := by
  apply Measurable.of_eval
  intro j
  exact (continuous_symbol ha n).measurable.comp ((measurable_encode ha).comp
    (measurable_id.eval (a := j.val)))

variable (ν : Measure (Sample a)) (ha : 2 ≤ a)

theorem canonical_ae (ρ : Measure Point)
    (marginals : ∀ i, ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    ∀ᵐ w ∂ν, ∀ i, encode ha (project w.val i) = w.val.1 i := by
  apply ae_all_iff.mpr
  intro i
  have hm : Measurable (fun w : Sample a => w.val.1 i) := measurable_subtypeVal.fst.eval
  have hs := measurableSet_eq_fun ((measurable_encode ha).comp
    (measurable_imagePoint ha)) measurable_id
  apply (ae_map_iff hm.aemeasurable hs).mp
  rw [marginals i]
  apply (ae_map_iff (measurable_encode ha).aemeasurable hs).mpr
  exact Filter.Eventually.of_forall fun x => congrArg (encode ha) (right_inverse ha x)

theorem projected_marginal (i : ℕ) (ρ : Measure Point)
    (h : ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    (ν.map (fun w => project w.val)).map (fun x => x i) = ρ := by
  have hm : Measurable (fun w : Sample a => w.val.1 i) := measurable_subtypeVal.fst.eval
  have hi : Measurable (fun x : Inputs => x i) := measurable_id.eval
  have he : imagePoint ∘ encode ha = id := funext (right_inverse ha)
  have hp : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  rw [Measure.map_map hi hp]
  change ν.map (imagePoint ∘ (fun w : Sample a => w.val.1 i)) = ρ
  rw [← Measure.map_map (measurable_imagePoint ha) hm, h, Measure.map_map
    (measurable_imagePoint ha) (measurable_encode ha), he, Measure.map_id]

include ha in
theorem projected_output (m : ℕ) :
    ν.map (fun w => output m w.val) = (ν.map (fun w => project w.val)).map (sumAt m) := by
  have hp : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  rw [Measure.map_map (measurable_sumAt m) hp]
  exact congrArg (fun f : Sample a → Point => ν.map f)
    (funext fun w => (w.property m).symm)

theorem projected_invariant (inv : ν.map (move ha) = ν) :
    (ν.map (fun w => project w.val)).map (transform a) = ν.map (fun w => project w.val) := by
  have hm : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  have eq : transform a ∘ (fun w : Sample a => project w.val) =
      (fun w => project w.val) ∘ move ha := funext fun w => (project_advance ha w.val).symm
  rw [Measure.map_map (measurable_transform a) hm, eq, ← Measure.map_map hm
    (measurable_move ha), inv]

variable [IsProbabilityMeasure ν]

theorem single_block (i n : ℕ) (ρ : Measure Point)
    (h : ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    singleH ν ha i n = circleH ha ρ n := by
  unfold singleH circleH
  rw [Table.as_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hm : Measurable (fun w : Sample a => w.val.1 i) := measurable_subtypeVal.fst.eval
  have hs := (measurableSet_singleton j).preimage (continuous_symbol ha n).measurable
  have eq := congrArg (fun ξ : Measure (SymbolicCarries.Digits a) => ξ (symbol n ⁻¹' {j})) h
  rw [Measure.map_apply hm hs, Measure.map_apply (measurable_encode ha) hs] at eq
  exact congrArg (fun p : ℝ => -(p * Real.log p) / Real.log a) (congrArg ENNReal.toReal eq)

theorem single_rate (i : ℕ) (ρ : Measure Point)
    (h : ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    rate (singleH ν ha i) = circleRate ha ρ :=
  congrArg rate (funext fun n => single_block ν ha i n ρ h)

theorem input_block (m n : ℕ) (ρ : Measure Point)
    (marginals : ∀ i, ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    inputH ν ha m n = circleInputH ha (ν.map (fun w => project w.val)) m n := by
  unfold inputH coarse circleInputH
  rw [Table.as_sum]
  have h : input m n =ᵐ[ν] circleBlock ha m n ∘ (fun w => project w.val) :=
    (canonical_ae ν ha ρ marginals).mono fun w hw =>
      funext fun i => congrArg (symbol n) (hw i.val).symm
  have hm : Measurable (fun w : Sample a => project w.val) :=
    (measurable_project ha).comp measurable_subtypeVal
  apply Finset.sum_congr rfl
  intro j _
  have hs : MeasurableSet {x | circleBlock ha m n x = j} :=
    (measurableSet_singleton j).preimage (measurable_circleBlock ha m n)
  rw [Measure.real_def, Measure.map_apply hm hs]
  exact congrArg (fun p : ℝ => -(p * Real.log p) / Real.log a)
    (congrArg ENNReal.toReal (measure_congr (h.preimage {j})))

theorem input_rate (m : ℕ) (ρ : Measure Point)
    (marginals : ∀ i, ν.map (fun w => w.val.1 i) = ρ.map (encode ha)) :
    rate (inputH ν ha m) = circleInputRate ha (ν.map (fun w => project w.val)) m :=
  congrArg rate (funext fun n => input_block ν ha m n ρ marginals)

theorem sum_rate (m : ℕ) (inv : ν.map (move ha) = ν) :
    rate (outputH ν ha m) = circleRate ha ((ν.map (fun w => project w.val)).map (sumAt m)) := by
  rw [output_rate ν ha m inv, projected_output ν ha m]

#print axioms canonical_ae
#print axioms projected_marginal
#print axioms projected_output
#print axioms projected_invariant
#print axioms single_block
#print axioms single_rate
#print axioms input_block
#print axioms input_rate
#print axioms sum_rate
end CircleRefinement
