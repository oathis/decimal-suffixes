import ClopenLaws
import CircleContinuity

/-!
# Compact families of stationary laws with prescribed input marginals

The underlying sample space consists of actual arrays satisfying all
circle addition constraints. The compact parametrization via clopen
events covers every Borel probability on that space. Each input
marginal is the zeroth input marginal of the fixed reference law.
-/
open TopologicalSpace MeasureTheory CircleRefinement CircleArrays
open CylinderSpace ClopenLaws
noncomputable section
namespace StationaryLaws
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {Ω Y : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] [SecondCountableTopology Ω] [ZeroDimensionalSpace Ω]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [ZeroDimensionalSpace Y]

theorem closed_map (f : Ω → Y) (hf : Continuous f)
    (τ : ChartLaw Ω → Measure Y) [∀ x, IsFiniteMeasure (τ x)]
    (hc : ∀ U, IsClopen U → Continuous fun x => (τ x).real U) :
    IsClosed {x : ChartLaw Ω | (law x).map f = τ x} := by
  have eq : {x : ChartLaw Ω | (law x).map f = τ x} =
      {x | ∀ U : {s : Set Y // IsClopen s},
        (law x).real (f ⁻¹' U.val) = (τ x).real U.val} := by
    ext x
    constructor
    · intro h U
      change (law x).map f = τ x at h
      rw [← h, Measure.real_def, Measure.real_def, Measure.map_apply hf.measurable
        U.property.isOpen.measurableSet]
    · intro h
      apply ClopenLaws.ext
      intro U hu
      rw [Measure.real_def, Measure.map_apply hf.measurable hu.isOpen.measurableSet]
      exact h ⟨U,hu⟩
  rw [eq]
  apply closed_all
  intro U
  exact isClosed_eq (continuous_law _ (U.property.preimage hf)) (hc _ U.property)

variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure (Sample a)) [IsProbabilityMeasure ρ]

def same (μ : Measure (Sample a)) (i : ℕ) :=
  μ.map (fun w => w.val.1 i) = ρ.map (fun w => w.val.1 0)

def cap (m : ℕ) := (↑(m+1 : ℕ) : ℝ) * rate (singleH ρ ha 0)

def full (μ : Measure (Sample a)) [IsProbabilityMeasure μ] :=
  μ.map (move ha) = μ ∧ (∀ i, same ρ μ i) ∧
    ∀ m, rate (inputH μ ha m) = cap ha ρ m

theorem ceiling (μ : Measure (Sample a)) [IsProbabilityMeasure μ]
    (hm : ∀ i, same ρ μ i) (m : ℕ) :
    rate (inputH μ ha m) ≤ cap ha ρ m := by
  have pos : (0:ℝ) < ↑(m+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have nn : ∀ n, 0 ≤ inputH μ ha m n := fun _ => nonneg_entropy ha _
  have sn : ∀ n, 0 ≤ singleH ρ ha 0 n := fun _ => nonneg_entropy ha _
  rw [cap, ← div_le_iff₀' pos, lower_rate sn]
  intro n
  rw [div_le_iff₀' pos]
  refine ((lower_rate nn).mp le_rfl n).trans ?_
  unfold slope
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (prefix_le μ ha m _ (fun i _ => singleH_eq μ ρ ha i 0 _ (hm i))) (Nat.cast_nonneg _)

section Compact
variable [CompactSpace (Sample a)] [SecondCountableTopology (Sample a)]

theorem closed_stationary :
    IsClosed {x : ChartLaw (Sample a) | (law x).map (move ha) = law x} := by
  have co : Continuous (move ha) :=
    (continuous_advance.comp continuous_subtypeVal).subtype_mk _
  exact closed_map _ co law continuous_law

theorem closed_marginal (i : ℕ) : IsClosed {x : ChartLaw (Sample a) | same ρ (law x) i} := by
  have co : Continuous (fun w : Sample a => w.val.1 i) :=
    (continuous_apply i).comp continuous_subtypeVal.fst
  exact closed_map _ co (fun _ => ρ.map (fun w => w.val.1 0)) (fun _ _ => continuous_const)

theorem closed_rate (m : ℕ) :
    IsClosed {x : ChartLaw (Sample a) | cap ha ρ m ≤ rate (inputH (law x) ha m)} := by
  have eq : {x : ChartLaw (Sample a) | cap ha ρ m ≤ rate (inputH (law x) ha m)} =
      {x : ChartLaw (Sample a) | ∀ n, cap ha ρ m ≤ slope (inputH (law x) ha m) n} := by
    ext x
    exact lower_rate (fun n => nonneg_entropy ha _)
  rw [eq]
  apply closed_all
  intro n
  exact isClosed_le continuous_const
    ((inputH_continuous law continuous_law ha m (n+1)).div_const _)

theorem closed_full : IsClosed {x : ChartLaw (Sample a) | full ha ρ (law x)} := by
  have eq : {x : ChartLaw (Sample a) | full ha ρ (law x)} =
      {x : ChartLaw (Sample a) | (law x).map (move ha) = law x} ∩
      ({x : ChartLaw (Sample a) | ∀ i, same ρ (law x) i} ∩
        {x : ChartLaw (Sample a) | ∀ m, cap ha ρ m ≤ rate (inputH (law x) ha m)}) := by
    ext x
    exact ⟨fun ⟨a₁,a₂,a₃⟩ => ⟨a₁,a₂,fun m => (a₃ m).ge⟩,
      fun ⟨a₁,a₂,a₃⟩ => ⟨a₁,a₂,fun m => le_antisymm (ceiling ha ρ _ a₂ m) (a₃ m)⟩⟩
  rw [eq]
  exact (closed_stationary ha).inter
    ((closed_all (closed_marginal ρ)).inter (closed_all (closed_rate ha ρ)))

abbrev Joining := {x : ChartLaw (Sample a) // full ha ρ (law x)}

theorem compact : CompactSpace (Joining ha ρ) :=
  isCompact_iff_compactSpace.mp (closed_full ha ρ).isCompact

end Compact

#print axioms closed_map
#print axioms ceiling
#print axioms closed_full
#print axioms compact
end StationaryLaws
