import CircleArrays
import ShannonLimit

/-!
# Finite Shannon refinements from actual probability laws

The table enumerates every symbol attainable on the chosen sample space,
including attainable symbols of probability zero. The sample space for
the application consists of all digit arrays satisfying the sum constraints.
Thus each table has representatives while its indexing can be kept fixed
when the law changes. Nothing about independence or ergodicity is required.
-/

open MeasureTheory FiniteEntropy CircleArrays CircleDigits
noncomputable section
namespace CircleRefinement

variable {Ω Y Z : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

structure Table (f : Ω → Y) where
  probs : Row
  label : Idx probs → Y
  injective : Function.Injective label
  covers : ∀ x, ∃ i, label i = f x
  witness : ∀ i, ∃ x, f x = label i
  measurable : ∀ i, MeasurableSet {x | f x = label i}
  weight : ∀ i, v probs i = μ.real {x | f x = label i}

/-- Enumeration by all attainable values, independent of null sets. -/
def enumerate [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    {f : Ω → Y} (hf : Measurable f) : Table μ f := by
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  let e := (Fintype.equivFin (Set.range f)).symm
  let weights := fun i => (⟨μ.real {x | f x = (e i).val},
    ENNReal.toReal_nonneg, measureReal_le_one⟩ : CylinderSpace.Prob)
  let p := List.ofFn weights
  let E : Idx p ≃ Set.range f := (finCongr List.length_ofFn).trans e
  refine ⟨p, fun i => (E i).val, Subtype.val_injective.comp E.injective,
    ?_, fun i => (E i).property, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := E.surjective ⟨f x, x, rfl⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro i
    exact (measurableSet_singleton _).preimage hf
  · intro i
    unfold p v
    rw [List.get_ofFn]
    rfl

namespace Table

variable {μ} {f : Ω → Y} {g : Ω → Z} (T : Table μ f)

theorem weight_sum (s : Finset (Idx T.probs)) :
    ∑ i ∈ s, v T.probs i = μ.real (⋃ i ∈ s, {x | f x = T.label i}) := by
  have disj : (s : Set (Idx T.probs)).PairwiseDisjoint (fun i => {x | f x = T.label i}) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (T.injective
      ((show f x = T.label i from hi).symm.trans hj))
  rw [Measure.real_def, measure_biUnion_finset disj (fun i _ => T.measurable i),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => T.weight i

theorem unit : UnitMass T.probs := by
  have h : (⋃ i ∈ Finset.univ, {x | f x = T.label i}) = Set.univ := by
    ext x
    obtain ⟨i, hi⟩ := T.covers x
    exact iff_of_true (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ _, hi.symm⟩⟩) trivial
  unfold UnitMass
  rw [T.weight_sum, h, Measure.real_def, measure_univ, ENNReal.toReal_one]

variable (U : Table μ g) (d : Y → Z)

theorem projects (h : ∀ x, d (f x) = g x) :
    ∃ P : Projection T.probs U.probs, ∀ i, U.label (P.f i) = d (T.label i) := by
  have all : ∀ i, ∃ j, U.label j = d (T.label i) := by
    intro i
    obtain ⟨x, hx⟩ := T.witness i
    rw [← hx, h]
    exact U.covers x
  choose F hF using all
  refine ⟨⟨F, ?_⟩, hF⟩
  intro j
  have eq : (⋃ i ∈ Finset.univ.filter (fun i => F i = j), {x | f x = T.label i}) =
      {x | g x = U.label j} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [← hi, hF, ← hx, h]
    · intro hx
      obtain ⟨i, hi⟩ := T.covers x
      exact ⟨i, U.injective (by rw [hF, hi, h, hx]), hi.symm⟩
  rw [T.weight_sum, eq, U.weight]

end Table

abbrev Sample (a : ℕ) := {w : Arrays a // Support w}

variable {a : ℕ}

def sampleLift (ha : 2 ≤ a) (x : Inputs) : Sample a := ⟨lift ha x, support_lift ha x⟩

theorem measurable_sampleLift (ha : 2 ≤ a) : Measurable (sampleLift ha) :=
  (measurable_lift ha).subtype_mk

instance lifted_probability (ha : 2 ≤ a) (ν : Measure Inputs) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (sampleLift ha)) := by
  constructor
  rw [Measure.map_apply (measurable_sampleLift ha) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

abbrev Word (a n : ℕ) := Fin (a^n)
abbrev Block (a m n : ℕ) := Fin (m+1) → Word a n

def symbol (n : ℕ) (d : SymbolicCarries.Digits a) : Word a n :=
  ⟨SymbolicCarries.trunc d n, SymbolicCarries.trunc_lt _ _⟩

def input (m n : ℕ) (w : Sample a) : Block a m n := fun j => symbol n (w.val.1 j.val)
def joint (m n : ℕ) (w : Sample a) : Block a m n × Word a n :=
  (input m n w, symbol n (w.val.2 m))

theorem continuous_symbol (ha : 2 ≤ a) (n : ℕ) :
    Continuous (symbol (a := a) n) := by
  rw [continuous_iff_continuousAt]
  intro d
  unfold ContinuousAt
  rw [nhds_discrete (Word a n), Filter.tendsto_pure]
  exact (prefix_near ha d n).mono fun e he => Fin.ext he

theorem measurable_input (ha : 2 ≤ a) (m n : ℕ) :
    Measurable (input (a := a) m n) := by
  apply Measurable.of_eval
  intro j
  exact (continuous_symbol ha n).measurable.comp
    (measurable_subtypeVal.fst.eval (a := j.val))

theorem measurable_joint (ha : 2 ≤ a) (m n : ℕ) :
    Measurable (joint (a := a) m n) :=
  (measurable_input ha m n).prodMk ((continuous_symbol ha n).measurable.comp
    (measurable_subtypeVal.snd.eval (a := m)))

def unpack {m n : ℕ} (b : Block a m n) : List ℕ := List.ofFn fun i => (b i).val

theorem streams_unpack (ha : 2 ≤ a) (m n : ℕ) (w : Sample a) :
    ((streams m w.val).map (row ha)).map (SymbolicCarries.idx n) = unpack (input m n w) := by
  apply List.ext_getElem
  · simp [streams, unpack]
  · intro i hi hi'
    simp only [streams, List.getElem_map, List.getElem_range, unpack, List.getElem_ofFn]
    rfl

variable (ν : Measure (Sample a)) [IsProbabilityMeasure ν] (ha : 2 ≤ a) (m n : ℕ)

include ha in
/-- Produce the projection, all fiber labels and representative streams
without assuming existence of the refinement or a bound on its cost. -/
theorem refinement (J : Table ν (joint m n)) (I : Table ν (input m n)) :
    Nonempty (ShannonLimit.Refinement a m n J.probs I.probs) := by
  obtain ⟨P, hp⟩ := J.projects I Prod.fst (fun _ => rfl)
  refine ⟨⟨P, J.unit, fun j => unpack (I.label j), ?_, fun i => (J.label i).2.val, ?_, ?_⟩⟩
  · intro j
    exact List.length_ofFn
  · intro i k e
    apply J.injective
    exact Prod.ext ((hp i).symm.trans ((congrArg I.label (congrArg Prod.fst e)).trans (hp k)))
      (Fin.ext (congrArg Prod.snd e))
  · intro i
    obtain ⟨w, hw⟩ := J.witness i
    refine ⟨(streams m w.val).map (row ha), row ha (w.val.2 m), ?_,
      support_sum ha w.property m, ?_⟩
    · rw [streams_unpack, hp, ← hw]
      rfl
    · rw [← hw]
      rfl

def fine : Row := (enumerate ν (measurable_joint ha m n)).probs
def coarse : Row := (enumerate ν (measurable_input ha m n)).probs

theorem entropy_bound :
    let H := CylinderSpace.mass (ShannonTerm.term a)
    H (coarse ν ha m n) ≤ H (fine ν ha m n) ∧
      H (fine ν ha m n) ≤ H (coarse ν ha m n) + Real.log (↑(m+1+2 : ℕ) : ℝ) / Real.log a := by
  obtain ⟨F⟩ := refinement ν ha m n (enumerate ν (measurable_joint ha m n))
    (enumerate ν (measurable_input ha m n))
  exact carry a ha F.drop F.unit (Nat.succ_pos _) (F.size ha)

theorem lift_entropy_bound (law : Measure Inputs) [IsProbabilityMeasure law] :
    let H := CylinderSpace.mass (ShannonTerm.term a)
    let ξ := law.map (sampleLift ha)
    H (coarse ξ ha m n) ≤ H (fine ξ ha m n) ∧
      H (fine ξ ha m n) ≤ H (coarse ξ ha m n) + Real.log (↑(m+1+2 : ℕ) : ℝ) / Real.log a :=
  entropy_bound _ ha m n

#print axioms enumerate
#print axioms Table.unit
#print axioms Table.projects
#print axioms measurable_joint
#print axioms refinement
#print axioms entropy_bound
#print axioms lift_entropy_bound
end CircleRefinement
