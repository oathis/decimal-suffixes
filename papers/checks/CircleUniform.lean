import StationaryLaws

/-!
# A uniform threshold for actual stationary laws on the digit arrays

The pointwise input concerns single probability measures, without any
uniformity in the measure. The threshold is independent of the law.
-/
open TopologicalSpace Filter MeasureTheory CircleRefinement CircleArrays
open CylinderSpace ClopenLaws
open scoped Topology
noncomputable section
namespace StationaryLaws
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure (Sample a)) [IsProbabilityMeasure ρ]

theorem level_iff (μ : Measure (Sample a)) [IsProbabilityMeasure μ]
    (good : full ha ρ μ) (m : ℕ) (t : ℝ) :
    rate (outputH μ ha m) ≤ t ↔
      ∀ n, cap ha ρ m - t ≤ slope (condH μ ha m) n := by
  have infimum := RealBlocks.arith.infimum_of_limit
    (fun i n _ _ => conditional_bound ha m good.1 i n) (cond_limit μ ha m good.1)
  rw [← good.2.2 m]
  exact ⟨fun h n => (sub_le_sub_left h _).trans (infimum.1 n),
    fun h => (sub_le_sub_iff_left _).mp (infimum.2 _ h)⟩

section
variable [CompactSpace (Sample a)] [SecondCountableTopology (Sample a)]

theorem superlevel (m : ℕ) (t : ℝ) :
    IsOpen {x : Joining ha ρ | t < rate (outputH (law x.val) ha m)} := by
  rw [← isClosed_compl_iff]
  have eq : {x : Joining ha ρ | t < rate (outputH (law x.val) ha m)}ᶜ =
      {x : Joining ha ρ | ∀ n, cap ha ρ m - t ≤ slope (condH (law x.val) ha m) n} := by
    ext x
    exact not_lt.trans (level_iff ha ρ _ x.property m t)
  rw [eq]
  apply closed_all
  intro n
  apply isClosed_le continuous_const
  have hj := jointH_continuous (a := a) law continuous_law ha m (n+1)
  have ho := outputH_continuous (a := a) law continuous_law ha m (n+1)
  exact (((hj.sub ho).div_const _).comp continuous_subtypeVal)
end

def Pointwise :=
  ∀ μ : Measure (Sample a), ∀ [IsProbabilityMeasure μ], full ha ρ μ →
    (∀ m, rate (outputH μ ha m) ≤ rate (outputH μ ha (m+1))) ∧
    Tendsto (fun m => rate (outputH μ ha m)) atTop (𝓝 1)

theorem uniform (h : Pointwise ha ρ) (t : ℝ) (ht : t < 1) :
    ∃ N, ∀ m ≥ N, ∀ μ : Measure (Sample a), ∀ [IsProbabilityMeasure μ],
      full ha ρ μ → t < rate (outputH μ ha m) := by
  let : CompactSpace (Sample a) := isCompact_iff_compactSpace.mp (compact_support ha)
  let : SecondCountableTopology (Sample a) :=
    Topology.IsInducing.secondCountableTopology (f := fun w : Sample a => w.val) ⟨rfl⟩
  let : CompactSpace (Joining ha ρ) := compact ha ρ
  obtain ⟨N, bound⟩ := JoiningUniformity.nested_cover_uniform (proofCompact (Joining ha ρ))
    (fun m j => t < rate (outputH (law j.val) ha m))
    (fun m => superlevel ha ρ m t)
    (fun m j hm => hm.trans_le ((h _ j.property).1 m))
    (fun j => ((h _ j.property).2.eventually (lt_mem_nhds ht)).exists)
  refine ⟨N, fun m hm μ hp good => ?_⟩
  have transfer : ∀ x : ChartLaw (Sample a), full ha ρ (law x) →
      t < rate (outputH (law x) ha m) := fun x hx => bound m hm ⟨x,hx⟩
  have replaceLaw : ∀ (ν : Measure (Sample a)) [IsProbabilityMeasure ν],
      ν = μ → (full ha ρ ν → t < rate (outputH ν ha m)) → t < rate (outputH μ ha m) := by
    intro ν hp' e r
    subst ν
    exact r good
  exact replaceLaw _ (realize μ) (transfer (represent μ))

#print axioms level_iff
#print axioms superlevel
#print axioms uniform
end StationaryLaws
