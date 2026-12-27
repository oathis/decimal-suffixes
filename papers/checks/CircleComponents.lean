import CircleJoinings
import MeasureLimit

/-!
# Entropy floors for components of circle laws

The functions below are expressed solely on [0,1), its countable power
and the parameter probability space. A supplied family of input laws
need only satisfy the invariance, marginal and mean identities. We do not
construct an ergodic decomposition or identify a Hausdorff dimension here.
-/
open Filter MeasureTheory CircleRefinement CircleArrays CircleDigits CylinderSpace
open scoped Topology ENNReal
noncomputable section
namespace CircleJoinings
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000
variable {a : ℕ} (ha : 2 ≤ a) (ρ : Measure Point) [IsProbabilityMeasure ρ]
  {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (μ : Θ → Measure Inputs) [∀ θ, IsProbabilityMeasure (μ θ)]

structure Components : Prop where
  inv : ∀ᵐ θ ∂κ, (μ θ).map (transform a) = μ θ
  marginal : ∀ i : ℕ, ∀ᵐ θ ∂κ, (μ θ).map (fun x => x i) = ρ
  mean : ∀ m, (∫⁻ θ, ENNReal.ofReal (circleInputRate ha (μ θ) m) ∂κ) =
    ENNReal.ofReal (target ha ρ m)

theorem full_ae (h : Components ha ρ κ μ) : ∀ᵐ θ ∂κ, Full ha ρ (μ θ) := by
  have allm : ∀ᵐ θ ∂κ, Common ρ (μ θ) := ae_all_iff.mpr h.marginal
  have saturated : ∀ m, ∀ᵐ θ ∂κ, circleInputRate ha (μ θ) m = target ha ρ m := by
    intro m
    apply CylinderSpace.Model.mean_max κ _ _ (h.mean m)
    · intro θ
      rw [← lifted_input]
      have hn : ∀ n, 0 ≤ inputH ((μ θ).map (sampleLift ha)) ha m n :=
        fun _ => nonneg_entropy ha _
      exact (lower_rate hn).mpr (slope_nonneg hn)
    · exact allm.mono fun θ hm => ceiling ha ρ (μ θ) hm m
  exact h.inv.and (allm.and (ae_all_iff.mpr saturated))

def entropyFloor (m : ℕ) := (ae κ).liminf (fun θ => sums ha (μ θ) m)

omit [IsProbabilityMeasure κ] [∀ θ, IsProbabilityMeasure (μ θ)] in
theorem floor_formula (m : ℕ) :
    entropyFloor ha κ μ m = sSup {r : ℝ | ∀ᵐ θ ∂κ, r ≤ sums ha (μ θ) m} := rfl

theorem floor_limit (hyp : Pointwise ha ρ) (h : Components ha ρ κ μ) :
    Tendsto (entropyFloor ha κ μ) atTop (𝓝 1) := by
  have good := full_ae ha ρ κ μ h
  let bounds := fun m => {r : ℝ | ∀ᵐ θ ∂κ, r ≤ sums ha (μ θ) m}
  have atop : ∀ m, ∀ r ∈ bounds m, r ≤ 1 := by
    intro m r hr
    obtain ⟨θ, hθ, ht⟩ := (good.and hr).exists
    obtain ⟨mono, lim⟩ := hyp _ hθ
    exact ht.trans (ComponentLimit.bound_of_monotone_limit mono (limit_iff.mpr lim) m)
  rw [tendsto_order]
  constructor
  · intro t ht
    obtain ⟨b, htb, hb⟩ := exists_between ht
    obtain ⟨N, hN⟩ := uniform ha ρ hyp b hb
    apply eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro m hm
    have mem : b ∈ bounds m := good.mono (fun θ hθ => (hN m hm _ hθ).le)
    rw [floor_formula]
    exact htb.trans_le (le_csSup ⟨1, atop m⟩ mem)
  · intro b hb
    apply Eventually.of_forall
    intro m
    have mem : 0 ∈ bounds m := by
      apply good.mono
      intro θ hθ
      rw [sums, ← lifted_rate (μ θ) ha m hθ.1]
      have hn : ∀ n, 0 ≤ outputH ((μ θ).map (sampleLift ha)) ha m n :=
        fun _ => nonneg_entropy ha _
      exact (lower_rate hn).mpr (slope_nonneg hn)
    rw [floor_formula]
    exact (csSup_le ⟨0, mem⟩ (atop m)).trans_lt hb

/-- The dimension identity is an explicit premise. The index m represents
the sum of m+1 coordinates. -/
theorem dimension_limit (hyp : Pointwise ha ρ) (h : Components ha ρ κ μ)
    (dim : ℕ → ℝ) (formula : ∀ m, dim m = entropyFloor ha κ μ m) :
    Tendsto dim atTop (𝓝 1) := by
  rw [funext formula]
  exact floor_limit ha ρ κ μ hyp h

#print axioms full_ae
#print axioms floor_formula
#print axioms floor_limit
#print axioms dimension_limit
end CircleJoinings
