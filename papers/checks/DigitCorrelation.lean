import FrequencyOrbit

/-!
# Cesàro correlations of the actual nonzero digit observable

The orbit theorem for bounded observables is applied starting one step
ahead. A vanishing-event estimate passes from almost-sure convergence
to convergence of the integrated averages. Stationarity identifies each
pair of centered digits at a given lag with the corresponding correlation.
-/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace ActualDigits
variable {Θ : Type*} [MeasurableSpace Θ]

def flag (D : Θ → Fin 10) (θ : Θ) : ℝ := if (D θ).val = 0 then 0 else 1

theorem measurable_flag (D : Θ → Fin 10) (hD : Measurable D) : Measurable (flag D) :=
  (measurable_of_finite (fun i : Fin 10 => if i.val = 0 then (0:ℝ) else 1)).comp hD

omit [MeasurableSpace Θ] in
theorem flag_unit (D : Θ → Fin 10) (θ : Θ) : 0 ≤ flag D θ ∧ flag D θ ≤ 1 := by
  unfold flag
  split <;> simp

variable (κ : Measure Θ) [IsProbabilityMeasure κ]

def density (D : Θ → Fin 10) : ℝ := ∫ θ, flag D θ ∂κ

theorem flag_integrable (D : Θ → Fin 10) (hD : Measurable D) :
    Integrable (flag D) κ := by
  apply Integrable.of_bound (measurable_flag D hD).aestronglyMeasurable 1
  refine Eventually.of_forall fun θ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (flag_unit D θ).1]
  exact (flag_unit D θ).2

theorem density_unit (D : Θ → Fin 10) (hD : Measurable D) :
    0 ≤ density κ D ∧ density κ D ≤ 1 := by
  have h := integral_mono (flag_integrable κ D hD) (integrable_const (1:ℝ))
    (fun θ => (flag_unit D θ).2)
  rw [integral_const, probReal_univ, one_smul] at h
  exact ⟨integral_nonneg (fun θ => (flag_unit D θ).1), h⟩

theorem centered_abs (D : Θ → Fin 10) (hD : Measurable D) (θ : Θ) :
    |flag D θ - density κ D| ≤ 1 := by
  have h := flag_unit D θ
  have d := density_unit κ D hD
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Bounded convergence in the special case of a unit bound and zero
limit, proved directly from the vanishing-event lemma. -/
private theorem unit_limit (F : ℕ → Θ → ℝ) (hF : ∀ n, Measurable (F n))
    (bound : ∀ n θ, |F n θ| ≤ 1)
    (lim : ∀ᵐ θ ∂κ, Tendsto (fun n => F n θ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ, F n θ ∂κ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A (n : ℕ) := {θ | ε / 2 ≤ |F n θ|}
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (continuous_abs.measurable.comp (hF n))
  have eh := div_pos hε two_pos
  have vanish : Tendsto (fun n => κ.real (A n)) atTop (𝓝 0) := by
    apply PrefixTree.vanishing_events κ _ (fun n => (hm n).nullMeasurableSet)
    filter_upwards [lim] with θ h
    have hh := h.abs
    rw [abs_zero] at hh
    filter_upwards [(tendsto_order.mp hh).2 (ε/2) eh] with n hn
    exact not_le.mpr hn
  filter_upwards [(tendsto_order.mp vanish).2 (ε/2) eh] with n hn
  have hi : Integrable (F n) κ := by
    apply Integrable.of_bound (hF n).aestronglyMeasurable 1
    exact Eventually.of_forall fun θ => (Real.norm_eq_abs _).le.trans (bound n θ)
  have hc := (integrable_const (μ:=κ) (1:ℝ)).indicator (hm n)
  rw [dist_zero_right]
  apply (norm_integral_le_integral_norm (F n)).trans_lt
  calc
    _ ≤ ∫ θ, ε/2 + (A n).indicator (fun _ => (1:ℝ)) θ ∂κ := by
      apply integral_mono hi.norm ((integrable_const _).add hc)
      intro θ
      change ‖F n θ‖ ≤ ε/2 + (A n).indicator (fun _ => (1:ℝ)) θ
      rw [Real.norm_eq_abs]
      by_cases e : θ ∈ A n
      · rw [Set.indicator_of_mem e]
        exact (bound n θ).trans (le_add_of_nonneg_left eh.le)
      · rw [Set.indicator_of_notMem e, add_zero]
        exact (lt_of_not_ge e).le
    _ < _ := by
      rw [integral_add (integrable_const _) hc, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ (hm n), smul_eq_mul, mul_one]
      linarith

variable (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)

def corr (j : ℕ) : ℝ :=
  ∫ θ, (flag D θ - density κ D) * (flag D (T^[j+1] θ) - density κ D) ∂κ

private def term (j : ℕ) (θ : Θ) :=
  (flag D θ - density κ D) * (flag D (T^[j+1] θ) - density κ D)

omit [IsProbabilityMeasure κ] in
include hD in
private theorem term_meas (j : ℕ) : Measurable (term κ T D j) := by
  have h := measurable_flag D hD
  exact (h.sub measurable_const).mul ((h.comp (T.measurable.iterate _)).sub measurable_const)

include hD in
private theorem term_bound (j : ℕ) (θ : Θ) : |term κ T D j θ| ≤ 1 := by
  rw [term, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (centered_abs κ D hD _)).trans
    (centered_abs κ D hD _)

omit [IsProbabilityMeasure κ] in
include he hD in
theorem pair (i j : ℕ) :
    (∫ θ, (flag D (T^[i] θ) - density κ D) *
      (flag D (T^[i+(j+1)] θ) - density κ D) ∂κ) = corr κ T D j := by
  have hi := he.toMeasurePreserving.iterate i
  have h := integral_map (μ:=κ) (f:=term κ T D j) hi.measurable.aemeasurable
    (term_meas κ T D hD j).aestronglyMeasurable
  rw [hi.map_eq] at h
  simp only [Nat.add_comm i (j+1), Function.iterate_add_apply T (j+1) i]
  exact h.symm

include he hD in
theorem cesaro :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, corr κ T D j) / (n:ℝ)) atTop (𝓝 0) := by
  let A (n : ℕ) (θ : Θ) := (∑ j ∈ range n, term κ T D j θ) / (n:ℝ)
  have m (n : ℕ) : Measurable (A n) :=
    (Finset.measurable_fun_sum (range n) (fun j _ => term_meas κ T D hD j)).div_const _
  have b (n : ℕ) (θ : Θ) : |A n θ| ≤ 1 := by
    by_cases hn : n = 0
    · simp [A, hn]
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    unfold A
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_card_nsmul (range n) (fun j => |term κ T D j θ|) 1
      (fun j _ => term_bound κ T D hD j θ)
    rwa [card_range, nsmul_eq_mul, mul_one] at h
  have hav := PrefixTree.Frequency.orbit_average κ T he (flag D) (measurable_flag D hD)
    (fun θ => (flag_unit D θ).1) (fun θ => (flag_unit D θ).2)
  have lim : ∀ᵐ θ ∂κ, Tendsto (fun n => A n θ) atTop (𝓝 0) := by
    filter_upwards [he.toMeasurePreserving.quasiMeasurePreserving.ae hav] with θ hh
    have h := (hh.sub_const (density κ D)).const_mul (flag D θ - density κ D)
    rw [show (∫ x, flag D x ∂κ) = density κ D from rfl, sub_self, mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp := (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'
    simp only [A, term, Function.iterate_succ_apply T, ← mul_sum, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, mul_div_assoc, sub_div, mul_div_cancel₀ _ hp]
  apply (unit_limit κ A m b lim).congr'
  refine Eventually.of_forall fun n => ?_
  have hi (j : ℕ) (_ : j ∈ range n) : Integrable (term κ T D j) κ := by
    apply Integrable.of_bound (term_meas κ T D hD j).aestronglyMeasurable 1
    exact Eventually.of_forall fun θ => (Real.norm_eq_abs _).le.trans (term_bound κ T D hD j θ)
  dsimp only [A]
  rw [integral_div, integral_finsetSum _ hi]
  rfl

#print axioms pair
#print axioms cesaro
end ActualDigits
