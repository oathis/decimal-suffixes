import ShiftSpace

/-!
# Finite entropy tables on the positive support

Enumeration discards all labels of measure zero. Thus each enumerated
label admits a representative satisfying any prescribed almost sure
condition, including a simultaneous countable family of restrictions.
-/
open MeasureTheory FiniteEntropy Finset Filter
noncomputable section
namespace PositiveTable
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

variable {Θ I J : Type} [MeasurableSpace Θ] [MeasurableSpace I] [MeasurableSpace J]
  (κ : Measure Θ) [IsProbabilityMeasure κ]

structure Table (f : Θ → I) where
  probs : Row
  label : Idx probs → I
  injective : Function.Injective label
  measurable : Measurable f
  weight : ∀ i, v probs i = κ.real {θ | f θ = label i}
  pos : ∀ i, 0 < v probs i
  covers : ∀ y, 0 < κ.real {θ | f θ = y} → ∃ i, label i = y

def enumerate [Finite I] {f : Θ → I} (hf : Measurable f) : Table κ f := by
  let A := {y : I // 0 < κ.real {θ | f θ = y}}
  let _ : Fintype A := Fintype.ofFinite _
  let e := (Fintype.equivFin A).symm
  let weights := fun i => (⟨κ.real {θ | f θ = (e i).val},
    ENNReal.toReal_nonneg, measureReal_le_one⟩ : CylinderSpace.Prob)
  let p := List.ofFn weights
  let E : Idx p ≃ A := (finCongr List.length_ofFn).trans e
  have he (i : Idx p) : v p i = κ.real {θ | f θ = (E i).val} := by
    unfold p v
    rw [List.get_ofFn]
    rfl
  refine ⟨p, fun i => (E i).val, Subtype.val_injective.comp E.injective, hf,
    he, fun i => (he i).symm ▸ (E i).property, ?_⟩
  intro y hy
  obtain ⟨i, hi⟩ := E.surjective ⟨y, hy⟩
  exact ⟨i, congrArg Subtype.val hi⟩

namespace Table

variable {κ} {f : Θ → I} {g : Θ → J} (T : Table κ f)

theorem witness {P : Θ → Prop} (h : ∀ᵐ θ ∂κ, P θ) (i : Idx T.probs) :
    ∃ θ, f θ = T.label i ∧ P θ := by
  by_contra! he
  have hpos := T.pos i
  rw [T.weight] at hpos
  apply (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hpos.ne'
  exact measure_mono_null (fun θ hθ => he θ hθ) (ae_iff.mp h)

variable [Fintype I]

omit [IsProbabilityMeasure κ] in
theorem weighted (F : I → ℝ) :
    (∑ i, v T.probs i * F (T.label i)) = ∑ y, κ.real {θ | f θ = y} * F y := by
  apply Fintype.sum_of_injective T.label T.injective
  · intro y hy
    have he : κ.real {θ | f θ = y} = 0 :=
      le_antisymm (not_lt.mp (fun h => hy (T.covers y h))) measureReal_nonneg
    rw [he, zero_mul]
  · intro i
    rw [T.weight]

omit [IsProbabilityMeasure κ] in
theorem entropy_sum :
    -score T.probs = ∑ y, -(κ.real {θ | f θ = y} * Real.log (κ.real {θ | f θ = y})) := by
  rw [sum_neg_distrib, ← T.weighted (fun y => Real.log (κ.real {θ | f θ = y}))]
  unfold score
  simp only [T.weight]

omit [IsProbabilityMeasure κ] in
theorem entropy {n : ℕ} {u : Θ → Fin n} (B : Table κ u) :
    -score B.probs = PrefixTree.H (fun y => κ.real {θ | u θ = y}) :=
  B.entropy_sum

variable [MeasurableSingletonClass I]

theorem expect (F : I → ℝ) :
    (∑ i, v T.probs i * F (T.label i)) = ∫ θ, F (f θ) ∂κ := by
  rw [T.weighted]
  exact (PredictionCost.observe κ f T.measurable F).2.symm

theorem unit : UnitMass T.probs := by
  unfold UnitMass
  simpa using T.expect (fun _ => 1)

variable [MeasurableSingletonClass J] (U : Table κ g) (d : I → J)

/-- This form allows the projected observation to occur at a different time. -/
theorem projects_law
    (h : ∀ j, κ.real {θ | d (f θ) = j} = κ.real {θ | g θ = j}) :
    ∃ P : Projection T.probs U.probs, ∀ i, U.label (P.f i) = d (T.label i) := by
  classical
  have all (i) : ∃ j, U.label j = d (T.label i) := by
    apply U.covers
    rw [← h]
    have hp := T.pos i
    rw [T.weight] at hp
    exact hp.trans_le (measureReal_mono (fun θ hθ => congrArg d hθ))
  choose F hF using all
  refine ⟨⟨F, ?_⟩, hF⟩
  intro j
  let w (y : I) := if d y = U.label j then (1:ℝ) else 0
  have hm : MeasurableSet {θ | d (f θ) = U.label j} :=
    (measurableSet_singleton _).preimage ((measurable_of_finite d).comp T.measurable)
  rw [U.weight, ← h, ← integral_indicator_one hm, sum_filter]
  have eq : {θ | d (f θ) = U.label j}.indicator (1 : Θ → ℝ) = fun θ => w (f θ) := by
    funext θ
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, w]
  rw [eq, ← T.expect]
  refine sum_congr rfl fun i _ => ?_
  have e : d (T.label i) = U.label j ↔ F i = j := by rw [← hF, U.injective.eq_iff]
  simp [w, e]

theorem projects (h : ∀ᵐ θ ∂κ, g θ = d (f θ)) :
    ∃ P : Projection T.probs U.probs, ∀ i, U.label (P.f i) = d (T.label i) := by
  apply T.projects_law U d
  intro j
  apply measureReal_congr
  filter_upwards [h] with θ he
  simp [he]

theorem projects_shift {S : Θ → Θ} (hS : MeasurePreserving S κ κ)
    (h : ∀ᵐ θ ∂κ, g (S θ) = d (f θ)) :
    ∃ P : Projection T.probs U.probs, ∀ i, U.label (P.f i) = d (T.label i) := by
  apply T.projects_law U d
  intro j
  have hm : MeasurableSet {θ | g θ = j} :=
    (measurableSet_singleton _).preimage U.measurable
  rw [← hS.measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [h] with θ he
  simp [he]

end Table

#print axioms enumerate
#print axioms Table.witness
#print axioms Table.unit
#print axioms Table.expect
#print axioms Table.entropy
#print axioms Table.projects
#print axioms Table.projects_shift
end PositiveTable
