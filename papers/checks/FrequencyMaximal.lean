import TrimmingFrequency
import VariancePositive

/-!
# A one-sided maximal argument for empirical frequencies

The running maximum of shifted partial sums has a one-step recursion.
Its increments pay for crossing a linear threshold. Integrating this
inequality controls the probability of any crossing, uniformly in time.
The event of unbounded excess is forward invariant, so ergodicity rules
it out whenever the threshold exceeds the mean.
-/

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace PrefixTree

namespace Frequency

variable {Θ : Type*}
variable (τ : Θ → Θ) (F : Θ → ℝ) (c : ℝ)

/-- Maximum excess over the linear threshold, including the empty sum. -/
def peak : ℕ → Θ → ℝ
  | 0, _ => 0
  | n + 1, θ => max 0 (F θ - c + peak n (τ θ))

theorem peak_succ (n : ℕ) (θ : Θ) :
    peak τ F c (n+1) θ = max 0 (F θ - c + peak τ F c n (τ θ)) := rfl

theorem peak_nn (n : ℕ) (θ : Θ) : 0 ≤ peak τ F c n θ := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

theorem peak_step (n : ℕ) (θ : Θ) : peak τ F c n θ ≤ peak τ F c (n + 1) θ := by
  induction n generalizing θ with
  | zero => exact peak_nn τ F c 1 θ
  | succ n ih =>
    rw [peak_succ τ F c n, peak_succ τ F c (n+1)]
    exact max_le_max le_rfl (add_le_add_right (ih (τ θ)) _)

theorem excess_le (n : ℕ) (θ : Θ) :
    (∑ j ∈ range n, F ((τ^[j]) θ)) - c * n ≤ peak τ F c n θ := by
  induction n generalizing θ with
  | zero => simp [peak]
  | succ n ih =>
    rw [sum_range_succ', peak, Nat.cast_succ, Function.iterate_zero_apply]
    simp only [Function.iterate_succ_apply]
    exact le_trans (by linarith [ih (τ θ)]) (le_max_right _ _)

def crossing (n : ℕ) : Set Θ := {θ | 0 < peak τ F c (n+1) θ}

theorem peak_measurable [MeasurableSpace Θ] (ht : Measurable τ) (hf : Measurable F) (n : ℕ) :
    Measurable (peak τ F c n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_const.max ((hf.sub measurable_const).add (ih.comp ht))

theorem crossing_incr : Monotone (crossing τ F c) := by
  apply monotone_nat_of_le_succ
  intro n θ hθ
  change 0 < peak τ F c (n+1) θ at hθ
  exact lt_of_lt_of_le hθ (peak_step τ F c (n+1) θ)

theorem charge (hnn : ∀ θ, 0 ≤ F θ) (n : ℕ) (θ : Θ) :
    (crossing τ F c n).indicator (fun _ => c) θ ≤
      F θ + peak τ F c n (τ θ) - peak τ F c n θ := by
  have h := peak_step τ F c n θ
  by_cases hc : θ ∈ crossing τ F c n
  · rw [Set.indicator_of_mem hc]
    change 0 < peak τ F c (n+1) θ at hc
    rw [peak_succ τ F c n] at hc h
    have hp : 0 < F θ - c + peak τ F c n (τ θ) := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
    rw [max_eq_right hp.le] at h
    linarith
  · rw [Set.indicator_of_notMem hc]
    have hm : peak τ F c (n+1) θ ≤ 0 := le_of_not_gt hc
    linarith [hnn θ, peak_nn τ F c n (τ θ)]

def runaway : Set Θ := ⋂ k : ℕ, ⋃ n : ℕ, {θ | (k : ℝ) < peak τ F c n θ}

theorem runaway_measurable [MeasurableSpace Θ] (ht : Measurable τ) (hf : Measurable F) :
    MeasurableSet (runaway τ F c) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (peak_measurable τ F c ht hf n)

theorem runaway_crossing : runaway τ F c ⊆ ⋃ n, crossing τ F c n := by
  intro θ hθ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hθ 0)
  have hp : 0 < peak τ F c n θ := by simpa only [Nat.cast_zero, Set.mem_ofPred_eq] using hn
  exact Set.mem_iUnion.mpr ⟨n, hp.trans_le (peak_step τ F c n θ)⟩

theorem runaway_forward : runaway τ F c ⊆ τ ⁻¹' runaway τ F c := by
  intro θ hθ
  apply Set.mem_iInter.mpr
  intro k
  obtain ⟨l, hl⟩ := exists_nat_gt (F θ - c + (k : ℝ))
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hθ l)
  change (l : ℝ) < peak τ F c n θ at hn
  have h := hn.trans_le (peak_step τ F c n θ)
  rw [peak_succ τ F c n] at h
  have hu := (lt_max_iff.mp h).resolve_left (not_lt.mpr (Nat.cast_nonneg _))
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change (k : ℝ) < peak τ F c n (τ θ)
  linarith

variable [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

theorem peak_integrable (ht : MeasurePreserving τ κ κ) (hi : Integrable F κ) (n : ℕ) :
    Integrable (peak τ F c n) κ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    have h := (ht.integrable_comp ih.aestronglyMeasurable).mpr ih
    exact (integrable_const (0 : ℝ)).sup ((hi.sub (integrable_const c)).add h)

theorem maximal_finite (ht : MeasurePreserving τ κ κ) (hf : Measurable F)
    (hi : Integrable F κ) (hnn : ∀ θ, 0 ≤ F θ) (n : ℕ) :
    κ.real (crossing τ F c n) * c ≤ ∫ θ, F θ ∂κ := by
  have hp := peak_integrable τ F c κ ht hi n
  have hm := peak_measurable τ F c ht.measurable hf
  have hA : MeasurableSet (crossing τ F c n) := measurableSet_lt measurable_const (hm (n+1))
  have hcomp := (ht.integrable_comp hp.aestronglyMeasurable).mpr hp
  have h := integral_mono ((integrable_const c).indicator hA) ((hi.add hcomp).sub hp)
    (charge τ F c hnn n)
  simp only [Pi.sub_apply] at h
  rw [integral_indicator_const _ hA, smul_eq_mul,
    integral_sub (hi.add hcomp) hp] at h
  simp only [Pi.add_apply] at h
  rw [integral_add hi hcomp] at h
  have he := integral_map_of_stronglyMeasurable ht.measurable (hm n).stronglyMeasurable
    (μ := κ)
  rw [ht.map_eq] at he
  simp only [Function.comp_apply] at h
  rwa [← he, add_sub_cancel_right] at h

theorem maximal (ht : MeasurePreserving τ κ κ) (hf : Measurable F)
    (hi : Integrable F κ) (hnn : ∀ θ, 0 ≤ F θ) :
    κ.real (⋃ n, crossing τ F c n) * c ≤ ∫ θ, F θ ∂κ := by
  have htend := tendsto_measure_iUnion_atTop (μ := κ) (crossing_incr τ F c)
  have hr := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  exact le_of_tendsto' (hr.mul_const c) (maximal_finite τ F c κ ht hf hi hnn)

theorem peak_bounded (ht : Ergodic τ κ) (hf : Measurable F) (hi : Integrable F κ)
    (hnn : ∀ θ, 0 ≤ F θ) (hc : (∫ θ, F θ ∂κ) < c) :
    ∀ᵐ θ ∂κ, ∃ k : ℕ, ∀ n, peak τ F c n θ ≤ (k : ℝ) := by
  have hs := runaway_measurable τ F c ht.toMeasurePreserving.measurable hf
  have hforward : runaway τ F c ≤ᵐ[κ] τ ⁻¹' runaway τ F c :=
    Eventually.of_forall fun _ hx => runaway_forward τ F c hx
  rcases ht.ae_empty_or_univ_of_ae_le_preimage hs.nullMeasurableSet hforward with h | h
  · filter_upwards [eventuallyEqSet_iff.mp h] with θ hθ
    by_contra! hbad
    apply (hθ.mp _).elim
    exact Set.mem_iInter.mpr fun k => Set.mem_iUnion.mpr (hbad k)
  · exfalso
    have hu : (⋃ n, crossing τ F c n) =ᵐ[κ] Set.univ := by
      apply eventuallyEqSet_iff.mpr
      filter_upwards [eventuallyEqSet_iff.mp h] with θ hθ
      exact iff_of_true (runaway_crossing τ F c (hθ.mpr (Set.mem_univ θ))) (Set.mem_univ θ)
    have h1 := maximal τ F c κ ht.toMeasurePreserving hf hi hnn
    have he : κ.real (⋃ n, crossing τ F c n) = 1 :=
      (congrArg ENNReal.toReal (measure_congr hu)).trans probReal_univ
    rw [he, one_mul] at h1
    exact hc.not_ge h1

#print axioms excess_le
#print axioms charge
#print axioms runaway_forward
#print axioms maximal_finite
#print axioms maximal
#print axioms peak_bounded
end Frequency
end PrefixTree
