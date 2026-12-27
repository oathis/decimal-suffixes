import PastRatios

/-!
# Finite quadratic prediction

On every fiber, integrating a squared prediction loss splits it into
the variance and the squared error in predicting the mean. This remains
true for null fibers with the ratio convention.
-/

noncomputable section
open Finset MeasureTheory Filter
namespace PrefixTree.Projection

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (K : Θ → ℕ) (Y : Θ → ℝ)

def var (r : ℕ) := ratio κ K (fun θ => (Y θ)^2) r - (ratio κ K Y r)^2

theorem unit_int (hy : Measurable Y) (hu : ∀ᵐ θ ∂κ, 0 ≤ Y θ ∧ Y θ ≤ 1) :
    Integrable Y κ := by
  apply Integrable.of_bound hy.aestronglyMeasurable 1
  filter_upwards [hu] with θ h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem sq_int (hy : Measurable Y) (hu : ∀ θ, 0 ≤ Y θ ∧ Y θ ≤ 1) :
    Integrable (fun θ => (Y θ)^2) κ :=
  unit_int κ _ (hy.pow_const 2) (Eventually.of_forall fun θ =>
    ⟨sq_nonneg _, pow_le_one₀ (hu θ).1 (hu θ).2⟩)

theorem ratio_unit (hy : Measurable Y) (hu : ∀ θ, 0 ≤ Y θ ∧ Y θ ≤ 1) (r : ℕ) :
    0 ≤ ratio κ K Y r ∧ ratio κ K Y r ≤ 1 := by
  let s := {θ | K θ = r}
  have hi := unit_int κ _ hy (Eventually.of_forall hu)
  have lo : 0 ≤ ∫ θ in s, Y θ ∂κ := integral_nonneg fun θ => (hu θ).1
  have up : (∫ θ in s, Y θ ∂κ) ≤ κ.real s := by
    have h := integral_mono (hi.integrableOn (s:=s)) (integrable_const (1:ℝ))
      (fun θ => (hu θ).2)
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h
  unfold ratio
  by_cases h : κ.real s = 0
  · change 0 ≤ _ / κ.real s ∧ _ / κ.real s ≤ 1
    simp [h]
  exact ⟨div_nonneg lo measureReal_nonneg,
    (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mpr (by rw [one_mul]; exact up)⟩

theorem loss (hy : Measurable Y) (hu : ∀ θ, 0 ≤ Y θ ∧ Y θ ≤ 1) (r : ℕ) (c : ℝ) :
    (∫ θ in {θ | K θ = r}, (Y θ - c)^2 ∂κ) =
      κ.real {θ | K θ = r} * (var κ K Y r + (ratio κ K Y r - c)^2) := by
  let s := {θ | K θ = r}
  have h1 : Integrable (fun θ => 2*c*Y θ) (κ.restrict s) :=
    ((unit_int κ _ hy (Eventually.of_forall hu)).const_mul _).integrableOn
  have h2 : Integrable (fun θ => (Y θ)^2) (κ.restrict s) := (sq_int κ _ hy hu).integrableOn
  have h3 : Integrable (fun θ => (Y θ)^2 - 2*c*Y θ) (κ.restrict s) := h2.sub h1
  calc
    _ = ∫ θ in s, ((Y θ)^2 - 2*c*Y θ) + c^2 ∂κ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    _ = _ := by
      rw [integral_add h3 (integrable_const _), integral_sub h2 h1, integral_const_mul,
        setIntegral_const, smul_eq_mul]
      unfold s var
      rw [← ratio_mass, ← ratio_mass]
      ring

theorem var_unit (hy : Measurable Y) (hu : ∀ θ, 0 ≤ Y θ ∧ Y θ ≤ 1) (r : ℕ) :
    0 ≤ var κ K Y r ∧ var κ K Y r ≤ 1 := by
  refine ⟨?_, (sub_le_self _ (sq_nonneg _)).trans
    (ratio_unit κ K _ (hy.pow_const 2) (fun θ =>
      ⟨sq_nonneg _, pow_le_one₀ (hu θ).1 (hu θ).2⟩) r).2⟩
  by_cases h : κ.real {θ | K θ = r} = 0
  · simp [var, ratio, h]
  have e := loss κ K Y hy hu r (ratio κ K Y r)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at e
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
  rw [mul_zero, ← e]
  exact integral_nonneg (fun _ => sq_nonneg _)

omit [IsProbabilityMeasure κ] in
theorem by_keys (finite : (Set.range K).Finite)
    (fibers : ∀ r, MeasurableSet {θ | K θ = r})
    (F : ℕ → Θ → ℝ) (h : ∀ r, Integrable (F r) κ) :
    Integrable (fun θ => F (K θ) θ) κ ∧
    (∫ θ, F (K θ) θ ∂κ) =
      ∑ r ∈ finite.toFinset, ∫ θ in {θ | K θ = r}, F r θ ∂κ := by
  let G := fun r => {θ | K θ = r}.indicator (F r)
  have eq : (fun θ => F (K θ) θ) = fun θ => ∑ r ∈ finite.toFinset, G r θ := by
    funext θ
    have hm : K θ ∈ finite.toFinset := finite.mem_toFinset.mpr (Set.mem_range_self θ)
    simp only [G, Set.indicator_apply, Set.mem_ofPred_eq, sum_ite_eq, ite_eq_left hm]
  have hg : ∀ r ∈ finite.toFinset, Integrable (G r) κ := fun r _ =>
    (h r).indicator (fibers r)
  rw [eq]
  refine ⟨integrable_finsetSum _ hg, ?_⟩
  rw [integral_finsetSum _ hg]
  exact sum_congr rfl (fun r _ => integral_indicator (fibers r))

theorem project (hy : Measurable Y) (hu : ∀ θ, 0 ≤ Y θ ∧ Y θ ≤ 1)
    (finite : (Set.range K).Finite) (fibers : ∀ r, MeasurableSet {θ | K θ = r})
    (F : ℕ → Prop) [DecidablePred F] (g : ℕ → ℝ) :
    Integrable (fun θ => if F (K θ) then (Y θ - g (K θ))^2 else 0) κ ∧
    Integrable (fun θ => if F (K θ) then var κ K Y (K θ) +
      (ratio κ K Y (K θ) - g (K θ))^2 else 0) κ ∧
    (∫ θ, if F (K θ) then (Y θ - g (K θ))^2 else 0 ∂κ) =
      ∫ θ, if F (K θ) then var κ K Y (K θ) +
        (ratio κ K Y (K θ) - g (K θ))^2 else 0 ∂κ := by
  let A (r : ℕ) (θ : Θ) := if F r then (Y θ - g r)^2 else 0
  let B (r : ℕ) := if F r then var κ K Y r + (ratio κ K Y r - g r)^2 else 0
  have ih (r : ℕ) : Integrable (A r) κ := by
    by_cases hr : F r
    · have hi := unit_int κ _ hy (Eventually.of_forall hu)
      have e : A r = fun θ => (Y θ)^2 - 2*g r*Y θ + (g r)^2 := by
        funext θ
        simp only [A, hr, ite_true]
        ring
      rw [e]
      exact ((sq_int κ _ hy hu).sub (hi.const_mul _)).add (integrable_const _)
    · simpa only [A, hr, ite_false] using (integrable_const (μ:=κ) (0:ℝ))
  obtain ⟨ia,ea⟩ := by_keys κ K finite fibers A ih
  obtain ⟨ib,eb⟩ := by_keys κ K finite fibers (fun r _ => B r) (fun _ => integrable_const _)
  refine ⟨ia,ib,ea.trans (Eq.trans ?_ eb.symm)⟩
  apply sum_congr rfl
  intro r _
  by_cases h : F r
  · simp only [A, B, h, ite_true, setIntegral_const, smul_eq_mul, loss κ K Y hy hu]
  · simp [A, B, h]

#print axioms var_unit
#print axioms project
end PrefixTree.Projection
