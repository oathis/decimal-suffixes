import SmoothDynamics
import CodeDimension
import FinitePower

/-!
# Conditional dimension limit, using only finite product measures

The input is a dynamical prediction scheme for the actual cell laws.
The output requires no pointwise information convergence, joining theorem,
ergodic decomposition, entropy formula or infinite product measure.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {a : ℕ} (ha : 2 ≤ a)

open Smoothing
variable (ν : Measure Point) [IsProbabilityMeasure ν]

def words (n : ℕ) : WordLaw a n where
  p i := ν.real {x | cell ha n x = i}
  nn _ := ENNReal.toReal_nonneg
  total := cells_total ha ν n

theorem of_smoothing (inv : MeasurePreserving (times a) ν ν)
    (smooth : ∀ s : ℝ, 0 < s → s < 1 → ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha (words ha ν) s v k) :
    Tendsto (fun m => lowerDim (finitePower ν m)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨d,hd,hd1⟩ := exists_between (max_lt hr zero_lt_one)
    obtain ⟨s,hs,hs1⟩ := exists_between hd1
    obtain ⟨t,ht,hts⟩ := exists_between hs
    have dpos := (le_max_right r 0).trans_lt hd
    obtain ⟨v,_,k,h⟩ := smooth s (dpos.trans hs) hs1
    filter_upwards [eventually_ge_atTop k] with m hm
    have heavy := finite_vanish ha (words ha ν) ν (fun _ _ => rfl)
      (more_copies ha _ h (hm.trans (Nat.le_succ m))) hts
    exact ((le_max_left r 0).trans_lt hd).trans_le
      (stationary_lower ha _ (finite_stationary ν inv m) dpos ht heavy)
  · intro r hr
    exact Eventually.of_forall fun m => (lower_le_one (finitePower ν m)).trans_lt hr

theorem of_dynamics {Θ : Type} [MeasurableSpace Θ] {κ : Measure Θ} [IsProbabilityMeasure κ]
    (inv : MeasurePreserving (times a) ν ν) (A : Dynamics ha (words ha ν) κ) :
    Tendsto (fun m => lowerDim (finitePower ν m)) atTop (𝓝 1) :=
  of_smoothing ha ν inv A.smoothing

#print axioms of_smoothing
#print axioms of_dynamics
end HeavyCells
