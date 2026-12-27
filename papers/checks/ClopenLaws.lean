import CylinderSpace
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Compactness of probability laws through clopen events

On a compact second-countable space with a clopen basis every consistent
table of clopen probabilities extends to a unique Borel probability law.
The finite subcover argument below supplies countable subadditivity.
Coordinates outside the clopen algebra can be ignored. They need not be
given their true values when choosing a representative of a table.
-/
open Set TopologicalSpace MeasureTheory CylinderSpace
open scoped ENNReal
noncomputable section
namespace ClopenLaws

variable {Ω : Type} [TopologicalSpace Ω]

def cl (Ω : Type) [TopologicalSpace Ω] := {U : Set Ω | IsClopen U}

theorem ringCl : IsSetRing (cl Ω) where
  empty_mem := isClopen_empty
  union_mem _ _ h k := IsClopen.union h k
  sdiff_mem _ _ h k := IsClopen.diff h k

theorem piCl : IsPiSystem (cl Ω) := fun _ h _ k _ => IsClopen.inter h k

theorem sigma [CompactSpace Ω] (m : AddContent ℝ≥0∞ (cl Ω)) : m.IsSigmaSubadditive := by
  intro f hf hu
  have compact : IsCompact (⋃ i, f i) := (show IsClopen _ from hu).isClosed.isCompact
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover f (fun i => (show IsClopen _ from hf i).isOpen)
    (Subset.rfl)
  have eq : (⋃ i, f i) = ⋃ i ∈ s, f i :=
    Subset.antisymm hs (iUnion_subset fun i => iUnion_subset fun _ => subset_iUnion f i)
  rw [eq]
  exact (addContent_biUnion_le (m := m) ringCl (fun i _ => hf i)).trans (sum_le_tsum s)

abbrev Chart (Ω : Type) := Cube (Set Ω)
abbrev Pairs (Ω : Type) [TopologicalSpace Ω] :=
  {s : Set Ω × Set Ω // IsClopen s.1 ∧ IsClopen s.2 ∧ Disjoint s.1 s.2}

def valid (x : Chart Ω) := (x ∅).val = 0 ∧ (x univ).val = 1 ∧
  ∀ p : Pairs Ω, (x (p.val.1 ∪ p.val.2)).val = (x p.val.1).val + (x p.val.2).val

omit [TopologicalSpace Ω] in
theorem eval (s : Set Ω) : Continuous (fun x : Chart Ω => (x s).val) :=
  continuous_subtypeVal.comp (continuous_apply s)

theorem closed : IsClosed {x : Chart Ω | valid x} := by
  change IsClosed ({x : Chart Ω | (x ∅).val = 0} ∩ ({x : Chart Ω | (x univ).val = 1} ∩
    {x : Chart Ω | ∀ p : Pairs Ω, (x (p.val.1 ∪ p.val.2)).val =
      (x p.val.1).val + (x p.val.2).val}))
  exact (isClosed_eq (eval _) continuous_const).inter
    ((isClosed_eq (eval _) continuous_const).inter
      (closed_all (fun _ => isClosed_eq (eval _) ((eval _).add (eval _)))))

abbrev ChartLaw (Ω : Type) [TopologicalSpace Ω] := {x : Chart Ω // valid x}

instance compactChart : CompactSpace (ChartLaw Ω) :=
  isCompact_iff_compactSpace.mp closed.isCompact

def content (x : ChartLaw Ω) : AddContent ℝ≥0∞ (cl Ω) :=
  ringCl.addContent_of_union (fun U => ENNReal.ofReal (x.val U).val)
    (by rw [x.property.1, ENNReal.ofReal_zero])
    (by
      intro s t hs ht disj
      have h := x.property.2.2 ⟨(s,t),hs,ht,disj⟩
      change (x.val (s ∪ t)).val = (x.val s).val + (x.val t).val at h
      rw [h, ENNReal.ofReal_add (x.val s).property.1 (x.val t).property.1])

variable [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] [ZeroDimensionalSpace Ω]

theorem generated : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom (cl Ω) :=
  (BorelSpace.measurable_eq (α := Ω)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom

theorem ext {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (h : ∀ U : Set Ω, IsClopen U → μ.real U = ν.real U) [IsFiniteMeasure ν] : μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion (cl Ω) (fun _ => univ) generated piCl
    (iUnion_const _) (fun _ => isClopen_univ) (fun _ => measure_ne_top _ _)
  intro U hU
  have eq := congrArg ENNReal.ofReal (h U hU)
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using eq

variable [CompactSpace Ω]

def law (x : ChartLaw Ω) : Measure Ω :=
  (content x).measure ringCl.isSetSemiring generated.le (sigma _)

theorem on_cl (x : ChartLaw Ω) (s : Set Ω) (hs : IsClopen s) :
    law x s = ENNReal.ofReal (x.val s).val :=
  (content x).measure_eq ringCl.isSetSemiring generated (sigma _) hs

instance law_probability (x : ChartLaw Ω) : IsProbabilityMeasure (law x) :=
  ⟨by rw [on_cl _ _ isClopen_univ, x.property.2.1, ENNReal.ofReal_one]⟩

theorem evaluation (x : ChartLaw Ω) (s : Set Ω) (hs : IsClopen s) :
    (law x).real s = (x.val s).val := by
  rw [Measure.real_def, on_cl x s hs, ENNReal.toReal_ofReal (x.val s).property.1]

theorem continuous_law (s : Set Ω) (hs : IsClopen s) :
    Continuous (fun x : ChartLaw Ω => (law x).real s) := by
  simp only [evaluation _ s hs]
  exact (eval s).comp continuous_subtypeVal

omit [SecondCountableTopology Ω] [ZeroDimensionalSpace Ω] [CompactSpace Ω] in
def represent (μ : Measure Ω) [IsProbabilityMeasure μ] : ChartLaw Ω := by
  let table : Chart Ω := fun U => ⟨μ.real U, ENNReal.toReal_nonneg, measureReal_le_one⟩
  refine ⟨table, ?_, ?_, ?_⟩
  · change μ.real ∅ = 0
    rw [Measure.real_def, measure_empty, ENNReal.toReal_zero]
  · change μ.real univ = 1
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  · rintro ⟨⟨s,t⟩,_,ht,hd⟩
    change μ.real (s ∪ t) = μ.real s + μ.real t
    rw [Measure.real_def, measure_union hd ht.isOpen.measurableSet,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl

theorem realize (μ : Measure Ω) [IsProbabilityMeasure μ] : law (represent μ) = μ := by
  apply ext
  intro s hs
  exact evaluation (represent μ) s hs

#print axioms sigma
#print axioms compactChart
#print axioms law_probability
#print axioms continuous_law
#print axioms realize
end ClopenLaws
