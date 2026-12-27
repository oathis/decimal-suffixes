import CodeVisits
import CodeMass

/-!
# From vanishing mass to Hausdorff dimension without an information limit

A positive-mass set of recurrent heavy cells would have few missed
positions with high probability, hence it would be cheaply encodable
at all large depths. The price bound would then contradict vanishing
heavy-cell mass at a slightly larger exponent. Stationarity suffices.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {a : ℕ} (ha : 2 ≤ a)

variable (σ : Measure Point) [IsProbabilityMeasure σ] {d r t u v s : ℝ}

include ha in
theorem slack (h : u < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ B : Set Point, ∀ x : Point,
      miss a B n x ≤ δ * n → threshold a v n ≤ targetWeight a u B L n x := by
  let gap := (v-u) * log a
  have hp : 0 < gap := mul_pos (sub_pos.mpr h) (log_positive ha)
  let δ := (gap/2) / fee a
  have e : fee a * δ = gap/2 := mul_div_cancel₀ _ (fee_pos ha).ne'
  refine ⟨δ,div_pos (half_pos hp) (fee_pos ha),fun L => ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, fee a * L ≤ gap/2 * (n:ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hp)).eventually
      (eventually_ge_atTop _)
  filter_upwards [large] with n hn B x hx
  rw [threshold, targetWeight, exp_le_exp, neg_le_neg_iff]
  have hm := mul_le_mul_of_nonneg_left hx (fee_pos ha).le
  rw [← mul_assoc, e] at hm
  unfold gap at hn hm
  linarith only [hn,hm]

theorem recurrent_null (inv : MeasurePreserving (times a) σ σ)
    (hr : 0 < r) (hs : r < s)
    (h : Tendsto (fun n => σ.real (event ha σ s n)) atTop (𝓝 0)) :
    σ (often ha σ r) = 0 := by
  obtain ⟨t,ht,hts⟩ := exists_between hs
  obtain ⟨u,hu,hus⟩ := exists_between hts
  obtain ⟨v,hv,hvs⟩ := exists_between hus
  obtain ⟨δ,hd,good⟩ := slack ha hv
  obtain ⟨b,hb⟩ := visit_code ha σ ((hr.trans ht).trans hu) hu
  by_contra bad
  let A := often ha σ r
  have pos : 0 < σ.real A := ENNReal.toReal_pos bad (measure_ne_top _ _)
  let ε := (σ.real A / 2) * δ
  obtain ⟨L,hL⟩ := affordable ha σ inv hr ht b (show 0 < ε from mul_pos (half_pos pos) hd)
  let B := uncovered ha σ t b L
  have hB : MeasurableSet B :=
    ((Icc b L).measurableSet_biUnion (fun l _ => event_meas ha σ t l)).compl
  have lim := (h.add (threshold_ratio ha hvs)).add_const (ε/δ)
  have le : σ.real A ≤ 0 + 0 + ε/δ := by
    apply ge_of_tendsto lim
    filter_upwards [good L, eventually_gt_atTop (0 : ℕ)] with n hn hp
    obtain ⟨F,hf,nn,cost,low⟩ := hb L n
    refine (missed a σ A B (often_meas ha σ r) hB hd hL n hp).trans
      (add_le_add_left ?_ _)
    exact code_bound ha σ hf nn cost s v _ fun x hx => (hn B x hx).trans (low x)
  rw [show ε/δ = σ.real A/2 from mul_div_cancel_right₀ _ hd.ne'] at le
  linarith

theorem stationary_lower (inv : MeasurePreserving (times a) σ σ)
    (hd : 0 < d) (hs : d < s)
    (h : Tendsto (fun n => σ.real (event ha σ s n)) atTop (𝓝 0)) :
    d ≤ lowerDim σ := by
  obtain ⟨r,hr,hrs⟩ := exists_between hs
  apply lower_of_light ha σ hd hr
  rw [ae_iff]
  apply measure_mono_null _ (recurrent_null ha σ inv (hd.trans hr) hrs h)
  intro x hx b
  by_contra bad
  apply hx
  refine ⟨b,fun n hn => le_of_not_gt ?_⟩
  exact fun he => bad ⟨n,hn,he.le⟩

#print axioms slack
#print axioms recurrent_null
#print axioms stationary_lower
end HeavyCells
