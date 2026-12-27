import CodeSplit

/-!
# Cost of coding a finite observation conditionally

No absolute continuity or positivity is assumed on null cells. A conditional
code of total weight at most C incurs an additive cost of at most C nats.
This weaker form suffices for an entropy-rate contradiction.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real HeavyCells
open scoped Topology
noncomputable section
namespace PredictionCost
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

variable {I J : Type} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

def prob (X : Θ → I) (i : I) := κ.real {θ | X θ = i}
def info (X : Θ → I) (θ : Θ) := -log (prob κ X (X θ))

theorem observe (X : Θ → I) (hX : Measurable X) (F : I → ℝ) :
    Integrable (fun θ => F (X θ)) κ ∧
    (∫ θ, F (X θ) ∂κ) = ∑ i, prob κ X i * F i := by
  classical
  let E (i : I) := {θ | X θ = i}
  have he (i) : MeasurableSet (E i) := (measurableSet_singleton i).preimage hX
  have e : (fun θ => F (X θ)) = fun θ => ∑ i, (E i).indicator (fun _ => F i) θ := by
    funext θ
    simp [E,Set.indicator_apply]
  have hi (i : I) (_ : i ∈ univ) : Integrable ((E i).indicator (fun _ => F i)) κ :=
    (integrable_const _).indicator (he i)
  rw [e]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator (he i), setIntegral_const, smul_eq_mul]
  rfl

theorem info_int (X : Θ → I) (hX : Measurable X) : Integrable (info κ X) κ :=
  (observe κ X hX (fun i => -log (prob κ X i))).1

theorem mass_one (X : Θ → I) (hX : Measurable X) : ∑ i, prob κ X i = 1 := by
  simpa using (observe κ X hX (fun _ => 1)).2.symm

theorem penalty (p q w : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 < w) (hle : q ≤ p) :
    q * (-log q) ≤ q * (-log p - log w) + p*w := by
  rcases hq.eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul, zero_add]
    exact mul_nonneg hp hw.le
  have pp := h.trans_le hle
  have u := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos pp hw) h)) h.le
  rw [log_div (mul_pos pp hw).ne' h.ne', log_mul pp.ne' hw.ne', sub_mul _ 1,
    div_mul_cancel₀ _ h.ne'] at u
  linarith only [u,h]

theorem conditional (X : Θ → I) (Y : Θ → J) (hX : Measurable X) (hY : Measurable Y)
    (w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (C : ℝ) (size : ∀ i, ∑ j, w i j ≤ C) :
    (∫ θ, info κ (fun z => (X z,Y z)) θ ∂κ) ≤
      (∫ θ, info κ X θ ∂κ) + (∫ θ, -log (w (X θ) (Y θ)) ∂κ) + C := by
  let Z (θ : Θ) := (X θ, Y θ)
  have hz : Measurable Z := hX.prodMk hY
  have obs := observe κ Z hz (fun p => -log (prob κ X p.1) - log (w p.1 p.2))
  have e : (∫ θ, -log (prob κ X (X θ)) - log (w (X θ) (Y θ)) ∂κ) =
      (∫ θ, info κ X θ ∂κ) + (∫ θ, -log (w (X θ) (Y θ)) ∂κ) := by
    simp only [sub_eq_add_neg]
    exact integral_add (info_int κ X hX) (observe κ Z hz (fun p => -log (w p.1 p.2))).1
  rw [← e, obs.2]
  have tot : ∑ p : I × J, prob κ X p.1 * w p.1 p.2 ≤ C := by
    rw [Fintype.sum_prod_type]
    have a := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (size i) (show 0 ≤ prob κ X i from ENNReal.toReal_nonneg))
    simpa only [← sum_mul, mass_one κ X hX, one_mul, ← mul_sum] using a
  refine le_trans ?_ (add_le_add_right tot _)
  rw [← sum_add_distrib]
  refine (observe κ Z hz (fun p => -log (prob κ Z p))).2.le.trans ?_
  apply sum_le_sum
  intro p _
  apply penalty _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hw _ _)
  exact measureReal_mono (fun θ h => congrArg Prod.fst (show Z θ = p from h)) (measure_ne_top _ _)

#print axioms observe
#print axioms penalty
#print axioms conditional
end PredictionCost
