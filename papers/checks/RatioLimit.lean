import CanonicalTails
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence of conditional ratios for finite nested observations

Each earlier conditional ratio tests each later one exactly. This gives the
orthogonal square-increment identity. The square costs increase to a finite
limit and the conditional ratios are Cauchy in L¹. Completeness and an
almost-everywhere convergent subsequence give a measurable limit in [0,1].
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

theorem ratio_unit (key : Θ → ℕ) (Y : Θ → ℝ) (hi : Integrable Y κ)
    (hy : ∀ᵐ θ ∂κ, 0 ≤ Y θ ∧ Y θ ≤ 1) (r : ℕ) :
    0 ≤ ratio κ key Y r ∧ ratio κ key Y r ≤ 1 := by
  let A := {θ | key θ = r}
  have hb : ∀ᵐ θ ∂κ.restrict A, 0 ≤ Y θ ∧ Y θ ≤ 1 := ae_restrict_of_ae hy
  have h0 : 0 ≤ ∫ θ in A, Y θ ∂κ := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have h1 : (∫ θ in A, Y θ ∂κ) ≤ κ.real A := by
    have h := integral_mono_ae (μ := κ.restrict A) hi.integrableOn (integrable_const (1 : ℝ))
      (hb.mono fun _ h => h.2)
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h
  refine ⟨div_nonneg h0 measureReal_nonneg, ?_⟩
  change (∫ θ in A, Y θ ∂κ) / κ.real A ≤ 1
  rcases (measureReal_nonneg (μ := κ) (s := A)).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    exact zero_le_one
  exact (div_le_one hn).mpr h1

namespace RatioLimit

variable (F : ℕ → Θ → ℝ)

def cost (j : ℕ) := ∫ θ, F j θ * F j θ ∂κ

variable (hi : ∀ j, Integrable (F j) κ)
  (hu : ∀ j θ, 0 ≤ F j θ ∧ F j θ ≤ 1)
  (test : ∀ i j, i ≤ j → (∫ θ, F i θ * F j θ ∂κ) = cost κ F i)

include hi hu in
omit [IsProbabilityMeasure κ] in
theorem product_integrable (i j : ℕ) :
    Integrable (fun θ => F i θ * F j θ) κ := by
  apply (hi i).mul_bdd (c := 1) (hi j).aestronglyMeasurable
  refine Eventually.of_forall fun θ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hu j θ).1]
  exact (hu j θ).2

include hi hu in
theorem cost_le (j : ℕ) : cost κ F j ≤ 1 := by
  have h := integral_mono (product_integrable κ F hi hu j j) (integrable_const (1 : ℝ))
    (fun θ => (mul_le_of_le_one_right (hu j θ).1 (hu j θ).2).trans (hu j θ).2)
  rwa [integral_const, probReal_univ, one_smul] at h

include hi hu in
omit [IsProbabilityMeasure κ] in
theorem sq_integrable (i j : ℕ) :
    Integrable (fun θ => (F j θ - F i θ) ^ 2) κ := by
  have hd := (hi j).sub (hi i)
  simp only [sq]
  apply hd.mul_bdd (c := 1) hd.aestronglyMeasurable
  refine Eventually.of_forall fun θ => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (hu i θ).1).trans (hu j θ).2,
    (sub_le_self _ (hu j θ).1).trans (hu i θ).2⟩

include hi hu test in
omit [IsProbabilityMeasure κ] in
theorem square_increment (i j : ℕ) (hij : i ≤ j) :
    (∫ θ, (F j θ - F i θ) ^ 2 ∂κ) = cost κ F j - cost κ F i := by
  have h := product_integrable κ F hi hu
  have he : (fun θ => (F j θ - F i θ) ^ 2) =
      fun θ => (F j θ * F j θ + F i θ * F i θ) - 2 * (F i θ * F j θ) := by
    funext θ
    ring
  rw [he]
  have hadd : Integrable (fun θ => F j θ * F j θ + F i θ * F i θ) κ :=
    (h j j).add (h i i)
  rw [integral_sub hadd ((h i j).const_mul 2), integral_add (h j j) (h i i),
    integral_const_mul, test i j hij]
  unfold cost
  ring

include hi hu test in
omit [IsProbabilityMeasure κ] in
theorem cost_incr : Monotone (cost κ F) := by
  intro i j hij
  apply sub_nonneg.mp
  rw [← square_increment κ F hi hu test i j hij]
  exact integral_nonneg (fun _ => sq_nonneg _)

include hi hu test in
theorem cauchy : CauchySeq (fun j => (hi j).toL1 (F j)) := by
  have hb : BddAbove (Set.range (cost κ F)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact cost_le κ F hi hu j
  have hcost := (tendsto_atTop_ciSup (cost_incr κ F hi hu test) hb).cauchySeq
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨i, hclose⟩ := Metric.cauchySeq_iff'.mp hcost (ε ^ 2) (pow_pos hε _)
  refine ⟨i, fun j hij => ?_⟩
  have hs := hclose j hij
  rw [Real.dist_eq] at hs
  have hd : cost κ F j - cost κ F i < ε ^ 2 := lt_of_le_of_lt (le_abs_self _) hs
  have hleft : Integrable (fun θ => 2 * ε * |F j θ - F i θ|) κ :=
    ((hi j).sub (hi i)).abs.const_mul _
  have hright : Integrable (fun θ => (F j θ - F i θ) ^ 2 + ε ^ 2) κ :=
    (sq_integrable κ F hi hu i j).add (integrable_const _)
  have hx := integral_mono hleft hright (by
    intro θ
    have hn := sq_nonneg (|F j θ - F i θ| - ε)
    change 2 * ε * |F j θ - F i θ| ≤ (F j θ - F i θ) ^ 2 + ε ^ 2
    nlinarith only [hn, sq_abs (F j θ - F i θ)])
  rw [integral_const_mul, integral_add (sq_integrable κ F hi hu i j) (integrable_const _),
    integral_const, probReal_univ, one_smul, square_increment κ F hi hu test i j hij] at hx
  have hdist : dist ((hi j).toL1 (F j)) ((hi i).toL1 (F i)) =
      ∫ θ, |F j θ - F i θ| ∂κ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hi j).coeFn_toL1, (hi i).coeFn_toL1] with θ hj hi'
    rw [hj, hi', Real.dist_eq]
  rw [hdist]
  apply lt_of_mul_lt_mul_left _ (mul_pos two_pos hε).le
  linarith only [hd, hx]

include hi hu test in
theorem limit :
    ∃ m : Θ → ℝ, Measurable m ∧ (∀ᵐ θ ∂κ, 0 ≤ m θ ∧ m θ ≤ 1) ∧
      Tendsto (fun j => ∫ θ, |m θ - F j θ| ∂κ) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (cauchy κ F hi hu test)
  refine ⟨m, (Lp.stronglyMeasurable m).measurable, ?_, ?_⟩
  · obtain ⟨u, _, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hm).exists_seq_tendsto_ae
    have hco : ∀ᵐ θ ∂κ, ∀ j, (hi j).toL1 (F j) θ = F j θ :=
      ae_all_iff.mpr (fun j => (hi j).coeFn_toL1)
    filter_upwards [hsub, hco] with θ hθ he
    apply isClosed_Icc.mem_of_tendsto hθ
    exact Eventually.of_forall fun i => by rw [he (u i)]; exact hu _ _
  · refine (tendsto_iff_dist_tendsto_zero.mp hm).congr' (Eventually.of_forall ?_)
    intro j
    dsimp only
    rw [dist_comm, L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hi j).coeFn_toL1] with θ hj
    rw [hj, Real.dist_eq]

end RatioLimit

variable (key : ℕ → Θ → ℕ) (finite : ∀ j, (Set.range (key j)).Finite)
  (fibers : ∀ j r, MeasurableSet {θ | key j θ = r})
  (nested : ∀ i j, i ≤ j → ∀ x y, key j x = key j y → key i x = key i y)
  (Y : Θ → ℝ) (hY : Measurable Y) (hy : ∀ᵐ θ ∂κ, 0 ≤ Y θ ∧ Y θ ≤ 1)

include finite fibers nested in
theorem ratio_cross (hi : Integrable Y κ) (i j : ℕ) (hij : i ≤ j) :
    (∫ θ, ratio κ (key i) Y (key i θ) * ratio κ (key j) Y (key j θ) ∂κ) =
    ∫ θ, ratio κ (key i) Y (key i θ) * ratio κ (key i) Y (key i θ) ∂κ := by
  classical
  let W (r : ℕ) := if h : ∃ θ, key j θ = r then
      ratio κ (key i) Y (key i h.choose) else 0
  have he (θ : Θ) : W (key j θ) = ratio κ (key i) Y (key i θ) := by
    have h : ∃ z, key j z = key j θ := ⟨θ, rfl⟩
    exact (dite_eq_left h).trans (congrArg (ratio κ (key i) Y)
      (nested i j hij _ θ h.choose_spec))
  have h1 := ratio_test κ (key j) (finite j) (fibers j) Y hi W
  simp only [he] at h1
  exact h1.trans (ratio_test κ (key i) (finite i) (fibers i) Y hi (ratio κ (key i) Y)).symm

include finite fibers nested hY hy in
theorem ratio_limit :
    ∃ m : Θ → ℝ, Measurable m ∧ (∀ᵐ θ ∂κ, 0 ≤ m θ ∧ m θ ≤ 1) ∧
      Tendsto (fun j => ∫ θ, |m θ - ratio κ (key j) Y (key j θ)| ∂κ) atTop (𝓝 0) := by
  have hi : Integrable Y κ := by
    apply Integrable.of_bound hY.aestronglyMeasurable 1
    filter_upwards [hy] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact hθ.2
  exact RatioLimit.limit κ (fun j θ => ratio κ (key j) Y (key j θ))
    (fun j => ratio_integrable κ (key j) (finite j) (fibers j) Y)
    (fun j θ => ratio_unit κ (key j) Y hi hy (key j θ))
    (ratio_cross κ key finite fibers nested Y hi)

include finite nested hY hy in
theorem ratio_limit_of_measurable (hm : ∀ j, Measurable (key j)) :
    ∃ m : Θ → ℝ, Measurable m ∧ (∀ᵐ θ ∂κ, 0 ≤ m θ ∧ m θ ≤ 1) ∧
      Tendsto (fun j => ∫ θ, |m θ - ratio κ (key j) Y (key j θ)| ∂κ) atTop (𝓝 0) :=
  ratio_limit κ key finite (fun j r => (measurableSet_singleton r).preimage (hm j))
    nested Y hY hy

#print axioms ratio_cross
#print axioms ratio_limit
#print axioms ratio_limit_of_measurable
#print axioms ratio_unit
#print axioms RatioLimit.square_increment
#print axioms RatioLimit.cauchy
#print axioms RatioLimit.limit
end PrefixTree
