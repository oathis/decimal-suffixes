import ActualObserved
import MissBridge
import MakeHits
import WordLengths

/-! All finite block identities and Fourier data at a single time and scale. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open WordArrays FourierProduct
structure Record (L : DecimalSmoothing.Source) (s : Scale)
    (c v : ℝ) (k m : ℕ) (miss : ℝ) where
  W : BlockTransfer.Words (4*k)
  link : miss = W.table.event W.table.p W.table.miss
  full : W.joint = PrefixTree.H (L (m + ∑ j, windowLen k s.X j)).p
  hist : W.entropy W.history = PrefixTree.H (L m).p
  marginal : ∀ j, W.entropy (W.block j) = PrefixTree.H (L (windowLen k s.X j)).p
  loss : ∀ j, W.loss j = 1 - (L (windowLen k s.X j)).mass ten exponent v
  hits : (s.X:ℝ) ≤ 16 * s.ps.card * (Real.log s.X)^2 →
    Real.exp (4*c*Real.log s.X) ≤ 2*(s.R:ℝ) →
    ∀ h, W.high h = true → Nonempty (Hits L v W h s.X (4*c) (c/16) k)

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)

variable (he : Ergodic T κ) (v : ℝ) (k : ℕ)
  (s : Scale) (w : ℕ) (hw : s.start+s.n ≤ w+1)
  (c : ℝ) (hc : 0 < c) (j : Fin s.n)

local notation "V₁" => window s κ T D hD w hw c
local notation "m₁" => s.start+j.val
local notation "L₁" => law ten κ T D hD

def record (hc : 0 < c) (hl : s.lag+1 = Dyadic.blockLength k s.X) :
    Record L₁ s c v k (m₁) ((V₁).P.E (fun x => (V₁).miss (c/2) x j)) := by
  let F := flags T D s c (m₁) hc
  let a := ell (s.X:ℝ) 2
  let b := ell (s.X:ℝ) 4
  have size_eq : 2*k*(a+b) = s.lag+1 := by
    rw [hl, ← windowLen_sum,windowLen, len_sum]
  let W := words κ T he D hD v k (m₁) a b F
  refine ⟨W, link κ T D hD s w hw c hc j he v k a b size_eq, ?_,
    hist κ T he D hD v k (m₁) a b F, marginal κ T he D hD v k (m₁) a b F,
    oneBlock κ T he D hD v k (m₁) a b F, ?_⟩
  · rw [windowLen_sum, ← hl, ← size_eq]
    exact full κ T he D hD v k (m₁) a b F
  · intro dense cut h hi
    refine ⟨make_hits k (m₁) s c hc (representative T D (m₁) h) hi dense cut W h
      (future (m₁)) ?_ L₁ v (product κ T he D hD v k (m₁) a b F h)⟩
    intro i eq
    subst h
    rfl

#print axioms record
end Assembly
