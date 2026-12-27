import DigitInteger
import ConvolutionTheorem

/-!
# Positive entropy for the digit process in integer order

Entropy is measured in nats. A lower bound at all finite lengths is
equivalent to positive infimum of normalized block entropies.
-/
open CircleDigits CircleRefinement MeasureTheory Filter Finset
open HeavyCells PrefixTree Smoothing PredictionCost
noncomputable section
namespace DigitReversal
set_option maxHeartbeats 1400000

variable {a : ℕ} (ha : 2 ≤ a) {Θ : Type} [MeasurableSpace Θ]
  (κ : Measure Θ) [IsProbabilityMeasure κ] (T : Θ ≃ᵐ Θ) (D : Θ → Fin a)
  (hD : Measurable D)

def law (n : ℕ) : WordLaw a n where
  p i := κ.real {θ | U T D n θ = i}
  nn _ := ENNReal.toReal_nonneg
  total := mass_one κ _ (U_measurable T D ha hD n)

def PositiveRate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (n:ℝ)*c ≤ H (law ha κ T D hD n).p

theorem not_maximal (hp : PositiveRate ha κ T D hD) :
    ¬(∀ᵐ θ ∂κ, (D θ).val = a-1) := by
  intro he
  obtain ⟨c,hc,h⟩ := hp
  have h1 := h 1
  rw [Nat.cast_one, one_mul, H] at h1
  have e : ∀ᵐ θ ∂κ, (U T D 1 θ).val = a-1 := by
    filter_upwards [he] with θ hh
    simp [U_val,hh]
  have z (i : Fin (a^1)) (_ : i ∈ univ) :
      -((law ha κ T D hD 1).p i * Real.log ((law ha κ T D hD 1).p i)) = 0 := by
    have heq : κ.real {θ | U T D 1 θ = i} = κ.real {θ : Θ | a-1 = i.val} := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [e] with θ he'
      simp [Fin.ext_iff,he']
    change -(κ.real {θ | U T D 1 θ = i} * Real.log (κ.real {θ | U T D 1 θ = i})) = 0
    rw [heq]
    by_cases hi : a-1 = i.val <;> simp [hi]
  rw [sum_eq_zero z] at h1
  exact hc.not_ge h1

theorem law_transfer (ν : Measure Point) [IsProbabilityMeasure ν]
    (match_p : ∀ n i, ν.real {x | cell ha n x = i} = κ.real {θ | U T D n θ = i}) :
    words ha ν = law ha κ T D hD := by
  funext n
  have e : (words ha ν n).p = (law ha κ T D hD n).p := funext (match_p n)
  revert e
  generalize words ha ν n = P
  generalize law ha κ T D hD n = Q
  cases P
  cases Q
  simp

theorem rate_transfer (ν : Measure Point) [IsProbabilityMeasure ν]
    (h : words ha ν = law ha κ T D hD) (hp : PositiveRate ha κ T D hD) :
    0 < circleRate ha ν := by
  obtain ⟨c,hc,low⟩ := hp
  rw [← h] at low
  apply lt_of_lt_of_le (div_pos hc (log_positive ha))
  apply (CylinderSpace.lower_rate (CircleJoinings.circle_nonneg ha ν)).mpr
  intro i
  rw [CylinderSpace.slope, div_le_div_iff₀ (log_positive ha)
    (Nat.cast_pos.mpr (Nat.succ_pos i)), mul_comm c, ← nats, nats_eq]
  exact low (i+1)

#print axioms law
#print axioms not_maximal
#print axioms law_transfer
#print axioms rate_transfer
end DigitReversal
