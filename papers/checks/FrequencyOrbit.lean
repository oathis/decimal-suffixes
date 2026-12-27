import FrequencyMaximal

/-!
# Empirical frequencies under an ergodic transformation

The upper estimate is applied at countably many thresholds tending
down to the mean. Applying it also to the complementary observable yields
almost-sure convergence for every measurable function valued in [0,1].
Taking threshold indicators gives the frequency input for trimming.
-/

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
variable (τ : Θ → Θ) (hτ : Ergodic τ κ)

include hτ

namespace Frequency

theorem orbit_upper (F : Θ → ℝ) (hf : Measurable F) (hi : Integrable F κ)
    (hnn : ∀ θ, 0 ≤ F θ) :
    ∀ᵐ θ ∂κ, ∀ d : ℝ, (∫ x, F x ∂κ) < d →
      ∀ᶠ n : ℕ in atTop, (∑ j ∈ range n, F ((τ^[j]) θ)) < d * n := by
  let M := ∫ x, F x ∂κ
  let c (m : ℕ) : ℝ := M + 1 / ((m : ℝ) + 1)
  have hc (m : ℕ) : M < c m :=
    lt_add_of_pos_right _ (div_pos zero_lt_one
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  have ht : Tendsto c atTop (𝓝 M) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := M)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hall : ∀ᵐ θ ∂κ, ∀ m, ∃ k : ℕ, ∀ n, peak τ F (c m) n θ ≤ (k : ℝ) :=
    ae_all_iff.mpr (fun m => peak_bounded τ F (c m) κ hτ hf hi hnn (hc m))
  filter_upwards [hall] with θ hθ
  intro d hd
  obtain ⟨m, hm⟩ := ((tendsto_order.mp ht).2 d hd).exists
  obtain ⟨k, hk⟩ := hθ m
  have hlarge : ∀ᶠ n : ℕ in atTop, (k : ℝ) / (d - c m) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge] with n hn
  have h1 := (excess_le τ F (c m) n θ).trans (hk n)
  have h2 := (div_lt_iff₀ (sub_pos.mpr hm)).mp hn
  linarith

theorem orbit_average (F : Θ → ℝ) (hf : Measurable F)
    (hnn : ∀ θ, 0 ≤ F θ) (hle : ∀ θ, F θ ≤ 1) :
    ∀ᵐ θ ∂κ, Tendsto (fun n : ℕ => (∑ j ∈ range n, F ((τ^[j]) θ)) / (n : ℝ))
      atTop (𝓝 (∫ x, F x ∂κ)) := by
  have hi : Integrable F κ := by
    apply Integrable.of_bound hf.aestronglyMeasurable 1
    refine Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn θ)]
    exact hle θ
  let G := fun θ => 1 - F θ
  have hg : Measurable G := measurable_const.sub hf
  have hgi : Integrable G κ := (integrable_const (1 : ℝ)).sub hi
  have hgn (θ : Θ) : 0 ≤ G θ := sub_nonneg.mpr (hle θ)
  have hgmean : (∫ x, G x ∂κ) = 1 - ∫ x, F x ∂κ := by
    unfold G
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  filter_upwards [orbit_upper κ τ hτ F hf hi hnn, orbit_upper κ τ hτ G hg hgi hgn]
    with θ hu hl
  apply tendsto_order.mpr
  constructor
  · intro d hd
    have hb : (∫ x, G x ∂κ) < 1 - d := by rw [hgmean]; exact sub_lt_sub_left hd _
    filter_upwards [hl _ hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    simp only [G, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hn
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hn0 : 0 < (n : ℝ))).mpr
    linarith
  · intro d hd
    filter_upwards [hu _ hd, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn0 : 0 < (n : ℝ))).mpr hn

end Frequency

theorem frequency_of_ergodic (V : ℕ → Θ → ℝ) (hV : Measurable (V 0))
    (orbit : ∀ j, ∀ᵐ θ ∂κ, V j θ = V 0 ((τ^[j]) θ)) : FrequencyLaw κ V := by
  intro t _
  let S := {θ | V 0 θ < t}
  let F : Θ → ℝ := S.indicator 1
  have hs : MeasurableSet S := measurableSet_lt hV measurable_const
  have hf : Measurable F := measurable_const.indicator hs
  have hnn (θ : Θ) : 0 ≤ F θ := by
    rw [show F θ = if V 0 θ < t then 1 else 0 by simp [F, S, Set.indicator_apply]]
    split <;> simp
  have hle (θ : Θ) : F θ ≤ 1 := by
    rw [show F θ = if V 0 θ < t then 1 else 0 by simp [F, S, Set.indicator_apply]]
    split <;> simp
  have hav := Frequency.orbit_average κ τ hτ F hf hnn hle
  have he : (∫ θ, F θ ∂κ) = κ.real S := integral_indicator_one hs
  rw [he] at hav
  filter_upwards [hav, ae_all_iff.mpr orbit] with θ hθ ho
  refine hθ.congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [← sum_boole]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [F, S, Set.indicator_apply, ho j]

#print axioms Frequency.orbit_upper
#print axioms Frequency.orbit_average
#print axioms frequency_of_ergodic

end PrefixTree
