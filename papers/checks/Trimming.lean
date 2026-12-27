import GoodWords
import TrimmedLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Ring.GeomSum

/-!
# Trimming along the finite prefix laws

Weak finite-word positions either come from small limiting variances
or pay a definite approximation error. The total approximation error is
sublinear in expectation by a Cesàro argument and a geometric-series
estimate. Markov's inequality and the finite-word marginal law give
convergence of the retained mass.
-/

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace PrefixTree

theorem Tree.rejection {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n)
    {v ε : ℝ} (hv : 0 < v) (x : X) (W : ℕ → ℝ) (hx : x ∉ R.keep v ε) :
    ε * (n : ℝ) / 2 < (((range n).filter (fun j => W j < 32 * v)).card : ℝ) ∨
      8 * v * ε * n ≤ ∑ j ∈ range n, |W j - R.var j x| := by
  rw [R.mem_keep] at hx
  have hh : 0 < 16 * v := mul_pos (by norm_num) hv
  have cost : 16 * v * (((range n).filter (fun j => R.weak v j x)).card : ℝ) ≤
      16 * v * (((range n).filter (fun j => W j < 32 * v)).card : ℝ) +
        ∑ j ∈ range n, |W j - R.var j x| := by
    rw [← sum_boole, ← sum_boole, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hw : W j < 32 * v <;> by_cases hr : R.var j x < 16 * v <;>
      simp only [weak, decide_eq_true_eq, hr, hw, ↓reduceIte, mul_one, mul_zero] <;>
      linarith [abs_nonneg (W j - R.var j x), le_abs_self (W j - R.var j x)]
  by_cases h : ε * (n : ℝ) / 2 < (((range n).filter (fun j => W j < 32 * v)).card : ℝ)
  · exact Or.inl h
  right
  linarith only [cost, mul_lt_mul_of_pos_left (lt_of_not_ge hx) hh,
    mul_le_mul_of_nonneg_left (le_of_not_gt h) hh.le]

theorem geometric_tail {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, (1 / (a : ℝ)) ^ (n - j) ≤ 2 := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hp := (show 0 < (2 : ℝ) from two_pos).trans_le ha'
  have h := sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (n + 1)
  simp only [Nat.add_sub_cancel] at h
  calc
    _ ≤ ∑ j ∈ range n, (1 / 2 : ℝ) ^ (n - j) := by
        apply sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (div_nonneg zero_le_one hp.le)
          (one_div_le_one_div_of_le two_pos ha') _
    _ ≤ ∑ j ∈ range (n + 1), (1 / 2 : ℝ) ^ (n - j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
        (fun _ _ _ => pow_nonneg (by norm_num) _)
    _ ≤ 2 := by
      rw [h]
      have hg := geom_sum_mul (1 / 2 : ℝ) (n + 1)
      have hn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
      linarith

theorem sum_sublinear {a : ℕ} (ha : 2 ≤ a) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, ∀ n : ℕ,
      ∑ j ∈ range n, (e j + 4 * (1 / (a : ℝ)) ^ (n - j)) ≤ K + δ * n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp he).2 δ hδ)
  refine ⟨(∑ j ∈ range m, |e j|) + 8, fun n => ?_⟩
  have bound : ∑ j ∈ range n, e j ≤ (∑ j ∈ range m, |e j|) + (n : ℝ) * δ := by
    calc
      _ ≤ ∑ j ∈ range n, ((if j < m then |e j| else 0) + δ) := by
        apply sum_le_sum
        intro j _
        split
        · exact (le_abs_self _).trans (le_add_of_nonneg_right hδ.le)
        next hj => exact (hm j (le_of_not_gt hj)).le.trans_eq (zero_add δ).symm
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, card_range, nsmul_eq_mul]
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)) _
  rw [sum_add_distrib, ← mul_sum]
  linarith [geometric_tail ha n]

theorem sublinear_markov {a : ℕ} (ha : 2 ≤ a) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (q : ℕ → ℝ) (h0 : ∀ n, 0 ≤ q n)
    (hq : ∀ n : ℕ, c * n * q n ≤ ∑ j ∈ range n, (e j + 4 * (1 / (a : ℝ)) ^ (n - j))) :
    Tendsto q atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall (fun n => hr.trans_le (h0 n)), ?_⟩
  intro r hr
  have hd : 0 < c * r / 2 := div_pos (mul_pos hc hr) two_pos
  obtain ⟨K, hK⟩ := sum_sublinear ha e he hd
  have hlarge : ∀ᶠ n : ℕ in atTop, K / (c * r / 2) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hp : 0 < c * (n : ℝ) := mul_pos hc (Nat.cast_pos.mpr hn0)
  apply lt_of_mul_lt_mul_left _ hp.le
  exact ((hq n).trans (hK n)).trans_lt (by linarith only [(div_lt_iff₀ hd).mp hn])

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

theorem Tree.retained_probability {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {a n : ℕ} (R : Tree X a n) (w : Θ → X) (hw : Measurable w)
    (law : ∀ x, κ.real {θ | w θ = x} = R.p x) (G : Finset X) :
    1 - R.retained G = κ.real {θ | w θ ∉ G} := by
  let F : X → Set Θ := fun x => {θ | w θ = x}
  have hd : (G : Set X).PairwiseDisjoint F := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun θ hx hy => hxy
      ((show w θ = x from hx).symm.trans hy)
  have hm (x : X) : MeasurableSet (F x) := (measurableSet_singleton x).preimage hw
  have hG : MeasurableSet {θ | w θ ∈ G} := (G.finite_toSet.measurableSet).preimage hw
  have hU : {θ | w θ ∈ G} = ⋃ x ∈ G, F x := by
    ext θ
    simp [F]
  have hP : κ.real {θ | w θ ∈ G} = R.retained G := by
    rw [hU, measureReal_biUnion_finset hd (fun x _ => hm x)]
    exact sum_congr rfl (fun x _ => law x)
  change 1 - R.retained G = κ.real {θ | w θ ∈ G}ᶜ
  rw [measureReal_compl hG, probReal_univ, hP]

theorem Tree.var_integrable {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {a n : ℕ} (R : Tree X a n) (w : Θ → X) (hw : Measurable w)
    (j : ℕ) (hj : j ≤ n) : Integrable (fun θ => R.var j (w θ)) κ := by
  apply Integrable.of_bound ((measurable_of_finite (R.var j)).comp hw).aestronglyMeasurable 1
  refine Eventually.of_forall fun θ => ?_
  change ‖R.var j (w θ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (R.var_nn _ _)]
  exact R.var_le j hj _

omit [IsProbabilityMeasure κ] in
theorem error_probability {a : ℕ} (ha : 2 ≤ a) {c : ℝ} (hc : 0 < c)
    (E : ℕ → ℕ → Θ → ℝ) (hE : ∀ n j, j < n → Integrable (E n j) κ)
    (h0 : ∀ n j θ, 0 ≤ E n j θ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (err : ∀ n j, j < n → (∫ θ, E n j θ ∂κ) ≤ e j + 4 * (1 / (a : ℝ)) ^ (n - j)) :
    Tendsto (fun n : ℕ => κ.real {θ | c * n ≤ ∑ j ∈ range n, E n j θ}) atTop (𝓝 0) := by
  apply sublinear_markov ha e he hc _ (fun _ => measureReal_nonneg)
  intro n
  have hi : ∀ j ∈ range n, Integrable (E n j) κ := fun j hj => hE n j (mem_range.mp hj)
  have hn : 0 ≤ᵐ[κ] (fun θ => ∑ j ∈ range n, E n j θ) :=
    Eventually.of_forall (fun θ => sum_nonneg (fun j _ => h0 n j θ))
  refine (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) _).trans ?_
  rw [integral_finsetSum _ hi]
  exact sum_le_sum fun j hj => err n j (mem_range.mp hj)

theorem retained_tendsto {a : ℕ} (ha : 2 ≤ a) (R : ∀ n, Tree (Fin (a ^ n)) a n)
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (word : ∀ n, Θ → Fin (a ^ n))
    (hw : ∀ n, Measurable (word n)) (law : ∀ n x, κ.real {θ | word n θ = x} = (R n).p x)
    (V : ℕ → Θ → ℝ) (hV : ∀ j, Integrable (V j) κ)
    (freq : Tendsto (fun n : ℕ => κ.real {θ | ε * (n : ℝ) / 2 <
      (((range n).filter (fun j => V j θ < 32 * v)).card : ℝ)}) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (err : ∀ n j, j < n → (∫ θ, |V j θ - (R n).var j (word n θ)| ∂κ) ≤
      e j + 4 * (1 / (a : ℝ)) ^ (n - j)) :
    Tendsto (fun n => (R n).retained ((R n).keep v ε)) atTop (𝓝 1) := by
  let E : ℕ → ℕ → Θ → ℝ := fun n j θ => |V j θ - (R n).var j (word n θ)|
  have hi : ∀ n j, j < n → Integrable (E n j) κ := by
    intro n j hj
    exact ((hV j).sub ((R n).var_integrable κ _ (hw n) j hj.le)).abs
  have hc : 0 < 8 * v * ε := mul_pos (mul_pos (by norm_num) hv) hε
  have hq := error_probability κ ha hc E hi (fun _ _ _ => abs_nonneg _) e he err
  have hu := freq.add hq
  rw [zero_add] at hu
  have hb : Tendsto (fun n => 1 - (R n).retained ((R n).keep v ε)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · exact fun n => sub_nonneg.mpr ((R n).retained_le _)
    intro n
    dsimp only
    rw [(R n).retained_probability κ (word n) (hw n) (law n)]
    refine le_trans ?_ (measureReal_union_le _ _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro θ hθ
    exact (R n).rejection hv (word n θ) (fun j => V j θ) hθ
  simpa only [sub_zero, sub_sub_cancel] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hb

#print axioms Tree.retained_probability
#print axioms Tree.var_integrable
#print axioms error_probability
#print axioms retained_tendsto
#print axioms Tree.rejection
#print axioms geometric_tail
#print axioms sum_sublinear
#print axioms sublinear_markov

end PrefixTree
