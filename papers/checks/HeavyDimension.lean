import HeavyGeometry

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real Smoothing Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

/-! The concentration route to lower Hausdorff dimension. The only external
information-theoretic input below is a.e. existence of a finite information
limit for each output law. No formula for that limit is assumed. -/

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
  (η : Measure Inputs) [IsProbabilityMeasure η] (prod : ProductLaw ν η)
  (P : ∀ n, WordLaw a n)
  (hp : ∀ n x, (P n).p x = ν.real {z | cell ha n z = x})

def SMB : Prop :=
  ∀ m : ℕ, ∃ f : Point → ℝ,
    ∀ᵐ x ∂powerLaw η m, Tendsto (information ha (powerLaw η m) x) atTop (𝓝 (f x))

include prod hp in
theorem lower_of_smooth {m k : ℕ} {s v d : ℝ} (h : Smooth ha P s v k)
    (hm : k ≤ m+1) (hd : 0 < d) (hs : d < s) (smb : SMB ha η) :
    d ≤ lowerDim (powerLaw η m) := by
  obtain ⟨f,lim⟩ := smb m
  obtain ⟨t,ht,hts⟩ := exists_between hs
  have heavy := vanish ha P ν η prod hp (more_copies ha P h hm) hts
  exact lower_of_information ha (powerLaw η m) hd ht f lim
    (information_floor ha (powerLaw η m) heavy f lim)

include prod hp in
/-- The m-th output is the sum of m+1 inputs. The proof uses neither entropy
monotonicity for joinings nor a dimension formula for ergodic decompositions. -/
theorem convolution_limit
    (smooth : ∀ s : ℝ, 0 < s → s < 1 → ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha P s v k)
    (smb : SMB ha η) :
    Tendsto (fun m => lowerDim (powerLaw η m)) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨d,hd,hd1⟩ := exists_between (max_lt hr zero_lt_one)
    obtain ⟨s,hs,hs1⟩ := exists_between hd1
    have dpos := (le_max_right r 0).trans_lt hd
    obtain ⟨v,_,k,h⟩ := smooth s (dpos.trans hs) hs1
    filter_upwards [eventually_ge_atTop k] with m hm
    exact ((le_max_left r 0).trans_lt hd).trans_le
      (lower_of_smooth ha ν η prod P hp h (hm.trans (Nat.le_succ m)) dpos hs smb)
  · intro r hr
    exact Eventually.of_forall fun m => (lower_le_one (powerLaw η m)).trans_lt hr

#print axioms lower_of_smooth
#print axioms convolution_limit
end HeavyCells
