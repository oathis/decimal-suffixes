import HeavyLimit
import CircleDimension

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real Smoothing Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

/-! One-sided dimension bound from information convergence, proved using the
diameter definition of Hausdorff measure on the actual interval. -/

variable {a : ℕ} (ha : 2 ≤ a) (σ : Measure Point) [IsProbabilityMeasure σ]
  {r d : ℝ} {N n : ℕ}

private theorem adjacent (x y : Point) (h : dist x y ≤ threshold a 1 n) :
    (cell ha n x).val < (cell ha n y).val + 2 := by
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
  rw [Subtype.dist_eq, Real.dist_eq, threshold, one_mul, Real.exp_neg,
    Real.exp_natCast_mul, Real.exp_log hp, ← one_div, le_div_iff₀ (pow_pos hp _)] at h
  have hh := mul_le_mul_of_nonneg_right (le_abs_self (x.val-y.val)) (pow_pos hp n).le
  have u : (a:ℝ)^n*x.val ≤ (a:ℝ)^n*y.val + 1 := by linarith
  rw [cell_floor, cell_floor, Nat.cast_pow]
  rw [Nat.floor_lt (mul_nonneg (pow_pos hp n).le x.property.1), Nat.cast_add, Nat.cast_ofNat]
  linarith [Nat.lt_floor_add_one ((a:ℝ)^n * y.val)]

def light (r : ℝ) (N : ℕ) : Set Point :=
  {x | ∀ n ≥ N, atomMass ha σ n x ≤ threshold a r n}

omit [IsProbabilityMeasure σ] in
theorem light_meas : MeasurableSet (light ha σ r N) := by
  have e : light ha σ r N = ⋂ n ≥ N, {x | atomMass ha σ n x ≤ threshold a r n} := by
    ext x
    simp [light]
  rw [e]
  refine MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ => ?_))
  let F := univ.filter (fun y : Word a n =>
    σ.real {z | cell ha n z = y} ≤ threshold a r n)
  have he : {x | atomMass ha σ n x ≤ threshold a r n} = cell ha n ⁻¹' ↑F := by
    ext x
    simp [F, atomMass]
  rw [he]
  exact F.measurableSet.preimage (meas_cell ha n)

theorem diameter_cover (S : Set Point) (hn : N ≤ n)
    (h : ediam S ≤ ENNReal.ofReal (threshold a 1 n)) :
    σ.real (S ∩ light ha σ r N) ≤ 3 * threshold a r n := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he, Set.empty_inter, Measure.real_def, measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg (by norm_num) (exp_pos _).le
  let i := (cell ha n x).val
  let F : Finset ℕ := {i-1,i,i+1}
  let E (j : ℕ) := {y | (cell ha n y).val = j ∧ y ∈ light ha σ r N}
  have hf : (F.card : ℝ) ≤ 3 := by
    exact_mod_cast (show F.card ≤ 3 from card_le_three)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (exp_pos _).le)
  refine cover σ _ F E _ ?_ ?_
  · intro y hy
    have hyx := (edist_le_ediam_of_mem hy.1 hx).trans h
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (show 0 ≤ threshold a 1 n from (exp_pos _).le)] at hyx
    have h1 := adjacent ha y x hyx
    have h2 := adjacent ha (n := n) x y (by rw [dist_comm]; exact hyx)
    refine ⟨(cell ha n y).val, ?_, rfl, hy.2⟩
    simp only [F,i,mem_insert,mem_singleton]
    omega
  · intro j _
    rcases (E j).eq_empty_or_nonempty with he|⟨y,hy⟩
    · rw [he, Measure.real_def, measure_empty, ENNReal.toReal_zero]
      exact (exp_pos _).le
    have sub : E j ⊆ {z | cell ha n z = cell ha n y} :=
      fun _ hz => Fin.ext (hz.1.trans hy.1.symm)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono sub)).trans (hy.2 n hn)

include ha in
private theorem shrink (hr : 0 < r) :
    Tendsto (threshold a r) atTop (𝓝 0) := by
  have h := threshold_ratio ha hr
  simp only [threshold, zero_mul, neg_zero, exp_zero, div_one] at h
  exact h

include ha in
private theorem room (hr : d < r) :
    ∀ᶠ n in atTop, 3*threshold a r n ≤ (threshold a 1 (n+1))^d := by
  have h := (threshold_ratio ha hr).const_mul 3
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (exp_pos (-(d*log a))))] with n hn
  have e : (threshold a 1 (n+1))^d = exp (-(d*log a)) * threshold a d n := by
    unfold threshold
    rw [Real.rpow_def_of_pos (exp_pos _) d, log_exp, ← exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [e]
  apply (div_le_iff₀ (show 0 < threshold a d n from exp_pos _)).mp
  rw [mul_div_assoc]
  exact hn.le

include ha in
private theorem choose_scale {δ : ℝ} (hp : 0 < δ) (h : δ ≤ threshold a 1 N) :
    ∃ n ≥ N, δ ≤ threshold a 1 n ∧ threshold a 1 (n+1) < δ := by
  have ex : ∃ n, N ≤ n ∧ threshold a 1 n < δ :=
    ((eventually_ge_atTop N).and ((shrink ha zero_lt_one).eventually (gt_mem_nhds hp))).exists
  obtain ⟨h1,h2⟩ := Nat.find_spec ex
  have lt : N < Nat.find ex := lt_of_le_of_ne h1 (by
    intro e
    rw [← e] at h2
    exact h.not_gt h2)
  refine ⟨Nat.find ex - 1, by omega, ?_, ?_⟩
  · exact le_of_not_gt fun bad => Nat.find_min ex (by omega : Nat.find ex-1 < Nat.find ex)
      ⟨by omega, bad⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]

theorem light_dominated (hd : 0 < d) (hr : d < r) (N : ℕ) :
    σ.restrict (light ha σ r N) ≤ μH[d] := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (room ha hr)
  let L := max M N
  have hp : 0 < threshold a 1 L := exp_pos _
  apply Measure.le_hausdorffMeasure d _ _ (ENNReal.ofReal_pos.mpr hp)
  intro S hS
  have ne : ediam S ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  rw [Measure.restrict_apply' (light_meas ha σ),
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.rpow_ne_top_of_nonneg hd.le ne),
    ← ENNReal.toReal_rpow]
  rcases (ENNReal.toReal_nonneg (a := ediam S)).eq_or_lt with he|hp'
  · have hlim := (shrink ha (hd.trans hr)).const_mul 3
    rw [mul_zero] at hlim
    refine le_trans (ge_of_tendsto hlim ?_) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine diameter_cover ha σ S hn ?_
    rw [← ENNReal.ofReal_toReal ne, ← he, ENNReal.ofReal_zero]
    exact zero_le
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    rw [ENNReal.toReal_ofReal hp.le] at h
    obtain ⟨n,hn,hlo,hhi⟩ := choose_scale ha hp' h
    have hn1 := (le_max_left M N).trans hn
    have hn2 := (le_max_right M N).trans hn
    refine (diameter_cover ha σ S hn2 ?_).trans ((hM n hn1).trans
      (Real.rpow_le_rpow (exp_pos _).le hhi.le hd.le))
    rw [← ENNReal.ofReal_toReal ne]
    exact ENNReal.ofReal_le_ofReal hlo

theorem lower_of_light (hd : 0 < d) (hr : d < r)
    (h : ∀ᵐ x ∂σ, ∃ N : ℕ, x ∈ light ha σ r N) :
    d ≤ lowerDim σ := by
  have hnull : ∀ E : Set Point, MeasurableSet E → μH[d] E = 0 → σ E = 0 := by
    intro E hE he
    have e : σ (⋃ N, E ∩ light ha σ r N) = 0 := by
      apply measure_iUnion_null
      intro N
      rw [← Measure.restrict_apply hE]
      exact le_bot_iff.mp ((Measure.le_iff.mp (light_dominated ha σ hd hr N) E hE).trans_eq he)
    have hn := ae_iff.mp h
    apply measure_mono_null _ (show σ ((⋃ N, E ∩ light ha σ r N) ∪
        {x | ¬ ∃ N, x ∈ light ha σ r N}) = 0 from
      le_bot_iff.mp ((measure_union_le _ _).trans_eq (by rw [e, hn, add_zero]; rfl)))
    intro x hx
    by_cases hg : ∃ N, x ∈ light ha σ r N
    · obtain ⟨N,hN⟩ := hg
      exact Or.inl (Set.mem_iUnion.mpr ⟨N,hx,hN⟩)
    · exact Or.inr hg
  apply le_csInf
  · exact ⟨_,Set.univ,MeasurableSet.univ,by simp,rfl⟩
  rintro _ ⟨E,hE,he,rfl⟩
  have pos : μH[d] E ≠ 0 := fun hz => he.ne' (hnull E hE hz)
  let D : ℝ≥0 := ⟨d,hd.le⟩
  have le : (D : ℝ≥0∞) ≤ dimH (Subtype.val '' E : Set ℝ) := by
    rw [isometry_subtypeVal.dimH_image E]
    exact le_dimH_of_hausdorffMeasure_ne_zero pos
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top (dim_bound E)
  exact ENNReal.toReal_mono finite le

theorem lower_of_information (hd : 0 < d) (hr : d < r) (f : Point → ℝ)
    (lim : ∀ᵐ x ∂σ, Tendsto (information ha σ x) atTop (𝓝 (f x)))
    (hf : ∀ᵐ x ∂σ, r ≤ f x) : d ≤ lowerDim σ := by
  obtain ⟨u,hu,hru⟩ := exists_between hr
  apply lower_of_light ha σ hd hu
  filter_upwards [lim, hf, atom_pos ha σ] with x hl hx hp
  have high : ∀ᶠ n in atTop, u < information ha σ x n :=
    hl.eventually (lt_mem_nhds (hru.trans_le hx))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (high.and (eventually_gt_atTop 0))
  refine ⟨N,?_⟩
  intro n hn
  have pos := mul_pos (Nat.cast_pos.mpr (hN n hn).2 : (0:ℝ) < n) (log_positive ha)
  have bnd : u * ((n:ℝ)*log a) < -log (atomMass ha σ n x) :=
    (lt_div_iff₀ pos).mp (hN n hn).1
  exact (log_le_iff_le_exp (hp n)).mp (by linarith)

#print axioms light_dominated
#print axioms lower_of_light
#print axioms lower_of_information
end HeavyCells
