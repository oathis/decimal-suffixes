import Trimming
/-!
# Choosing the variance cutoff

Almost-sure positivity makes small initial variances rare. A pointwise
frequency law at each positive threshold transfers this fact to long
words. The threshold is chosen first, so we never require a common
conull set for all real thresholds.
-/

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

theorem vanishing_events (A : ℕ → Set Θ) (hm : ∀ n, NullMeasurableSet (A n) κ)
    (h : ∀ᵐ θ ∂κ, ∀ᶠ n in atTop, θ ∉ A n) :
    Tendsto (fun n => κ.real (A n)) atTop (𝓝 0) := by
  let U (k : ℕ) := ⋃ n ≥ k, A n
  have hu (k : ℕ) : NullMeasurableSet (U k) κ :=
    NullMeasurableSet.iUnion (fun n => NullMeasurableSet.iUnion (fun _ => hm n))
  have hd : Antitone U := by
    intro k l hkl θ hθ
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hθ
    exact Set.mem_iUnion₂.mpr ⟨n, hkl.trans hn, hx⟩
  have hz : κ (⋂ k, U k) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro θ ht hf
    obtain ⟨k, hk⟩ := eventually_atTop.mp hf
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp ht k)
    exact hk n hn hx
  have ht := tendsto_measure_iInter_atTop hu hd ⟨0, measure_ne_top _ _⟩
  rw [hz] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => measureReal_nonneg) ?_
  intro n
  exact measureReal_mono (s₁ := A n) (s₂ := U n)
    (fun θ hθ => Set.mem_iUnion₂.mpr ⟨n, le_rfl, hθ⟩)

theorem small_threshold (Z : Θ → ℝ) (hm : AEMeasurable Z κ)
    (hp : ∀ᵐ θ ∂κ, 0 < Z θ) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, 0 < v ∧ κ.real {θ | Z θ < 32 * v} < r := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto (fun n => 32 * u n) atTop (𝓝 0) := by
    have h : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero] using h.const_mul (32 : ℝ)
  have hl : Tendsto (fun n => κ.real {θ | Z θ < 32 * u n}) atTop (𝓝 0) := by
    refine vanishing_events κ _ (fun _ => nullMeasurableSet_lt hm aemeasurable_const) ?_
    filter_upwards [hp] with θ hθ
    filter_upwards [(tendsto_order.mp ht).2 (Z θ) hθ] with n hn
    exact not_lt.mpr hn.le
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hl).2 r hr).exists
  exact ⟨u n, div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one), hn⟩

def FrequencyLaw (V : ℕ → Θ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᵐ θ ∂κ,
    Tendsto (fun n : ℕ => (((range n).filter (fun j => V j θ < t)).card : ℝ) / n)
      atTop (𝓝 (κ.real {θ | V 0 θ < t}))

theorem low_frequency {ε : ℝ} (hε : 0 < ε) (V : ℕ → Θ → ℝ)
    (hm : ∀ j, AEMeasurable (V j) κ) (hpos : ∀ᵐ θ ∂κ, 0 < V 0 θ) (birk : FrequencyLaw κ V) :
    ∃ v : ℝ, 0 < v ∧ Tendsto (fun n : ℕ => κ.real {θ | ε * (n : ℝ) / 2 <
      (((range n).filter (fun j => V j θ < 32 * v)).card : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨v, hv, hv'⟩ := small_threshold κ (V 0) (hm 0) hpos (div_pos hε two_pos)
  have hcount (n : ℕ) :
      AEMeasurable (fun θ => (((range n).filter (fun j => V j θ < 32 * v)).card : ℝ)) κ := by
    simp only [← sum_boole]
    apply Finset.aemeasurable_fun_sum
    intro j _
    have hf : Measurable (fun t : ℝ => if t < 32 * v then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    exact hf.comp_aemeasurable (hm j)
  refine ⟨v, hv, vanishing_events κ _ (fun n =>
    nullMeasurableSet_lt aemeasurable_const (hcount n)) ?_⟩
  filter_upwards [birk (32 * v) (mul_pos (by norm_num) hv)] with θ hθ
  filter_upwards [(tendsto_order.mp hθ).2 (ε / 2) hv', eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hl := (div_lt_iff₀ (Nat.cast_pos.mpr hn0 : 0 < (n : ℝ))).mp hn
  exact not_lt.mpr (hl.le.trans_eq (by ring))

theorem exists_retained_tendsto {a : ℕ} (ha : 2 ≤ a) (R : ∀ n, Tree (Fin (a ^ n)) a n)
    {ε : ℝ} (hε : 0 < ε) (word : ∀ n, Θ → Fin (a ^ n))
    (hw : ∀ n, Measurable (word n)) (law : ∀ n x, κ.real {θ | word n θ = x} = (R n).p x)
    (V : ℕ → Θ → ℝ) (hV : ∀ j, Integrable (V j) κ)
    (hpos : ∀ᵐ θ ∂κ, 0 < V 0 θ) (birk : FrequencyLaw κ V)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (err : ∀ n j, j < n → (∫ θ, |V j θ - (R n).var j (word n θ)| ∂κ) ≤
      e j + 4 * (1 / (a : ℝ)) ^ (n - j)) :
    ∃ v : ℝ, 0 < v ∧ Tendsto (fun n => (R n).retained ((R n).keep v ε)) atTop (𝓝 1) := by
  obtain ⟨v, hv, freq⟩ := low_frequency κ hε V (fun j => (hV j).aemeasurable) hpos birk
  exact ⟨v, hv, retained_tendsto κ ha R hv hε word hw law V hV freq e he err⟩

#print axioms vanishing_events
#print axioms small_threshold
#print axioms low_frequency
#print axioms exists_retained_tendsto
end PrefixTree
