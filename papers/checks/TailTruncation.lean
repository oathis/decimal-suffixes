import VarianceError

/-!
# Comparing prefix moments before and after truncation

Given the untruncated conditional moments on the first j observed digits,
we prove the finite-tail error estimates. A signed test depending only on
the observed prefix converts the conditional absolute error into a single
integral against the raw tail error. No lower bound on prefix masses is
required.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace PrefixTree
namespace Tree

variable {a n : ℕ} {X : Type} [Fintype X] (R : Tree X a n)

/-- Conditional mean indexed by the observed prefix rather than a word. -/
def keyed (j : ℕ) (z : X → ℝ) (r : ℕ) :=
  ∑ y, ((if R.key j y = r then R.p y else 0) /
    (∑ x with R.key j x = r, R.p x)) * z y

theorem keyed_apply (j : ℕ) (z : X → ℝ) (x : X) :
    R.keyed j z (R.key j x) = ∑ y, R.cond j x y * z y := rfl

theorem cond_balance (j : ℕ) (x y : X) :
    R.p x * R.cond j x y = R.p y * R.cond j y x := by
  by_cases e : R.key j x = R.key j y
  · rw [cond, cond, ite_eq_left e, ite_eq_left e.symm, R.mass_same j x y e]
    ring
  · simp [cond, e, Ne.symm e]

theorem keyed_test (j : ℕ) (z : X → ℝ) (W : ℕ → ℝ) :
    ∑ x, R.p x * (W (R.key j x) * R.keyed j z (R.key j x)) =
      ∑ x, R.p x * (W (R.key j x) * z x) := by
  simp only [keyed_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  calc
    _ = (∑ x, R.cond j y x) * (R.p y * (W (R.key j y) * z y)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases e : R.key j x = R.key j y
      · rw [e]
        calc
          _ = R.p x * R.cond j x y * (W (R.key j y) * z y) := by ring
          _ = _ := by rw [R.cond_balance j x y]; ring
      · simp [cond, e, Ne.symm e]
    _ = _ := by
      rcases (R.nn y).eq_or_lt with h | h
      · simp [← h]
      rw [R.cond_one j y (h.trans_le (R.p_le_mass j y)), one_mul]

end Tree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

section Laws
variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  (w : Θ → X) (hw : Measurable w)

include hw in
theorem integrable_word (F : X → ℝ) : Integrable (fun θ => F (w θ)) κ := by
  apply Integrable.of_bound ((measurable_of_finite F).comp hw).aestronglyMeasurable
    (∑ x, ‖F x‖)
  exact Eventually.of_forall (fun θ => single_le_sum (f := fun x => ‖F x‖)
    (fun _ _ => norm_nonneg _) (mem_univ (w θ)))

include hw in
theorem word_integral {p : X → ℝ} (law : ∀ x, κ.real {θ | w θ = x} = p x) (F : X → ℝ) :
    (∫ θ, F (w θ) ∂κ) = ∑ x, p x * F x := by
  classical
  let G (x : X) := {θ | w θ = x}
  have hg (x : X) : MeasurableSet (G x) := (measurableSet_singleton x).preimage hw
  let H (x : X) := (G x).indicator (fun _ => F x)
  have hi (x : X) (_ : x ∈ univ) : Integrable (H x) κ :=
    (integrable_const _).indicator (hg x)
  calc
    _ = ∫ θ, ∑ x, H x θ ∂κ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun θ => ?_
      simp [H, Set.indicator, G]
    _ = _ := by
      rw [integral_finsetSum _ hi]
      apply sum_congr rfl
      intro x _
      unfold H
      rw [integral_indicator_const _ (hg x), smul_eq_mul]
      exact congrArg (· * F x) (law x)
end Laws

private theorem sign_mul (x y : ℝ) :
    |x-y| = (if y ≤ x then (1:ℝ) else -1) * x -
      (if y ≤ x then (1:ℝ) else -1) * y := by
  split
  next h => rw [abs_of_nonneg (sub_nonneg.mpr h), one_mul, one_mul]
  next h => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring

/-- Testing against the sign of the conditional discrepancy yields
an L¹ bound with constant one. -/
theorem Tree.truncation {a n j : ℕ} (R : Tree (Fin (a^n)) a n)
    (w : Θ → Fin (a^n)) (hw : Measurable w)
    (law : ∀ x, κ.real {θ | w θ = x} = R.p x)
    (k : Θ → ℕ) (hk : ∀ᵐ θ ∂κ, k θ = R.key j (w θ))
    (Y m : Θ → ℝ) (hm : Integrable m κ) (hY : Measurable Y)
    (hunit : ∀ᵐ θ ∂κ, 0 ≤ Y θ ∧ Y θ ≤ 1)
    (z : Fin (a^n) → ℝ) (f : ℕ → ℝ)
    (test : ∀ W : ℕ → ℝ, (∫ θ, W (k θ) * f (k θ) ∂κ) = ∫ θ, W (k θ) * Y θ ∂κ)
    {c : ℝ} (close : ∀ᵐ θ ∂κ, |Y θ - z (w θ)| ≤ c) :
    (∫ θ, |m θ - R.keyed j z (R.key j (w θ))| ∂κ) ≤
      (∫ θ, |m θ - f (k θ)| ∂κ) + c := by
  let K := R.key j
  let g := R.keyed j z
  let W : ℕ → ℝ := fun r => if g r ≤ f r then 1 else -1
  have wu (r : ℕ) : |W r| = 1 := by unfold W; split <;> simp
  have weighted : Integrable (fun θ => W (K (w θ)) * Y θ) κ := by
    have meas : Measurable (fun θ => W (K (w θ))) :=
      (measurable_of_finite (fun x => W (K x))).comp hw
    apply Integrable.of_bound (meas.mul hY).aestronglyMeasurable 1
    filter_upwards [hunit] with θ h
    change ‖W (K (w θ)) * Y θ‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, wu, one_mul, abs_of_nonneg h.1]
    exact h.2
  have a1 : (∫ θ, W (K (w θ)) * f (K (w θ)) ∂κ) = ∫ θ, W (K (w θ)) * Y θ ∂κ := by
    refine Eq.trans ?_ ((test W).trans ?_)
    · apply integral_congr_ae
      filter_upwards [hk] with θ e
      rw [e]
    · apply integral_congr_ae
      filter_upwards [hk] with θ e
      rw [e]
  have a2 : (∫ θ, W (K (w θ)) * g (K (w θ)) ∂κ) = ∫ θ, W (K (w θ)) * z (w θ) ∂κ := by
    rw [word_integral κ w hw law (fun x => W (K x) * g (K x)),
      word_integral κ w hw law (fun x => W (K x) * z x)]
    exact R.keyed_test j z W
  have close' : (∫ θ, |f (K (w θ)) - g (K (w θ))| ∂κ) ≤ c := by
    have iz := integrable_word κ w hw (fun x => W (K x) * z x)
    calc
      _ = ∫ θ, W (K (w θ)) * f (K (w θ)) - W (K (w θ)) * g (K (w θ)) ∂κ :=
        integral_congr_ae (Eventually.of_forall fun _ => sign_mul _ _)
      _ = ∫ θ, W (K (w θ)) * Y θ - W (K (w θ)) * z (w θ) ∂κ := by
        rw [integral_sub (integrable_word κ w hw (fun x => W (K x) * f (K x)))
          (integrable_word κ w hw (fun x => W (K x) * g (K x))),
          integral_sub weighted iz, a1, a2]
      _ ≤ ∫ _θ, c ∂κ := by
        apply integral_mono_ae (weighted.sub iz) (integrable_const _)
        filter_upwards [close] with θ e
        change W (K (w θ)) * Y θ - W (K (w θ)) * z (w θ) ≤ c
        rw [← mul_sub]
        apply (le_abs_self _).trans
        rw [abs_mul, wu, one_mul]
        exact e
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  have d1 : Integrable (fun θ => |m θ - f (K (w θ))|) κ := (hm.sub (integrable_word κ w hw (fun x => f (K x)))).abs
  have d2 := integrable_word κ w hw (fun x => |f (K x) - g (K x)|)
  have d3 := (hm.sub (integrable_word κ w hw (fun x => g (K x)))).abs
  calc
    _ ≤ ∫ θ, |m θ - f (K (w θ))| + |f (K (w θ)) - g (K (w θ))| ∂κ :=
      integral_mono_ae d3 (d1.add d2) (Eventually.of_forall (fun θ =>
        abs_sub_le (m θ) (f (K (w θ))) (g (K (w θ)))))
    _ ≤ _ := by
      rw [integral_add d1 d2]
      apply add_le_add _ close'
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [hk] with θ e
      rw [e]

/-- Conditional first and second moments of the full tail given j observed
digits. Each L¹ limit involves only j and is independent of the eventual
truncation length n. The identities with arbitrary test functions describe
conditioning on a finite prefix without division by null masses. -/
structure FullMoments {a : ℕ} (ha : 2 ≤ a)
    (p : ∀ n, Fin (a^n) → ℝ) (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
    (word : ∀ n, Θ → Fin (a^n)) (m1 m2 : ℕ → Θ → ℝ) where
  Y : ℕ → Θ → ℝ
  meas : ∀ j, Measurable (Y j)
  unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ Y j θ ∧ Y j θ ≤ 1
  prefix_eq : ∀ n j, j < n → ∀ᵐ θ ∂κ, (word j θ).val =
    (Tree.canonical ha (p n) (nn n) (tot n)).key j (word n θ)
  close : ∀ n j, j < n → ∀ᵐ θ ∂κ, |Y j θ -
    (Tree.canonical ha (p n) (nn n) (tot n)).Z j (word n θ)| ≤ (1 / (a:ℝ))^(n-j)
  f1 : ℕ → ℕ → ℝ
  f2 : ℕ → ℕ → ℝ
  test1 : ∀ j (W : ℕ → ℝ), (∫ θ, W (word j θ).val * f1 j (word j θ).val ∂κ) =
    ∫ θ, W (word j θ).val * Y j θ ∂κ
  test2 : ∀ j (W : ℕ → ℝ), (∫ θ, W (word j θ).val * f2 j (word j θ).val ∂κ) =
    ∫ θ, W (word j θ).val * (Y j θ)^2 ∂κ
  limit1 : Tendsto (fun j => ∫ θ, |m1 j θ - f1 j (word j θ).val| ∂κ) atTop (𝓝 0)
  limit2 : Tendsto (fun j => ∫ θ, |m2 j θ - f2 j (word j θ).val| ∂κ) atTop (𝓝 0)

namespace FullMoments
variable {κ} {a : ℕ} {ha : 2 ≤ a}
  {p : ∀ n, Fin (a^n) → ℝ} {nn : ∀ n x, 0 ≤ p n x} {tot : ∀ n, ∑ x, p n x = 1}
  {word : ∀ n, Θ → Fin (a^n)} {m1 m2 : ℕ → Θ → ℝ}
  (M : FullMoments κ ha p nn tot word m1 m2)
  (hw : ∀ n, Measurable (word n)) (law : ∀ n x, κ.real {θ | word n θ = x} = p n x)

include M hw law in
theorem errors (h1 : ∀ j, Measurable (m1 j))
    (unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ m1 j θ ∧ m1 j θ ≤ 1) (h2 : ∀ j, Integrable (m2 j) κ) :
    ∃ e1 e2 : ℕ → ℝ, Tendsto e1 atTop (𝓝 0) ∧ Tendsto e2 atTop (𝓝 0) ∧
    (∀ n j, j < n → (∫ θ, |m1 j θ -
      (Tree.canonical ha (p n) (nn n) (tot n)).first j (word n θ)| ∂κ) ≤
      e1 j + (1 / (a:ℝ))^(n-j)) ∧
    (∀ n j, j < n → (∫ θ, |m2 j θ -
      (Tree.canonical ha (p n) (nn n) (tot n)).second j (word n θ)| ∂κ) ≤
      e2 j + 2*(1 / (a:ℝ))^(n-j)) := by
  let R (n : ℕ) := Tree.canonical ha (p n) (nn n) (tot n)
  refine ⟨_, _, M.limit1, M.limit2, ?_, ?_⟩
  · intro n j hj
    have im : Integrable (m1 j) κ := by
      apply Integrable.of_bound (h1 j).aestronglyMeasurable 1
      filter_upwards [unit j] with θ h
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    exact (R n).truncation κ (word n) (hw n) (law n) (fun θ => (word j θ).val)
      (M.prefix_eq n j hj) (M.Y j) (m1 j) im (M.meas j) (M.unit j)
      ((R n).Z j) (M.f1 j) (M.test1 j) (M.close n j hj)
  · intro n j hj
    have yu : ∀ᵐ θ ∂κ, 0 ≤ (M.Y j θ)^2 ∧ (M.Y j θ)^2 ≤ 1 := by
      filter_upwards [M.unit j] with θ h
      exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩
    have sqdiff : ∀ᵐ θ ∂κ, |(M.Y j θ)^2 - ((R n).Z j (word n θ))^2| ≤
        2*(1 / (a:ℝ))^(n-j) := by
      filter_upwards [M.unit j, M.close n j hj] with θ hy hc
      have hz := Tree.canonical_Z_unit ha (p n) (nn n) (tot n) j hj.le (word n θ)
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hy.1 hz.1)]
      exact mul_le_mul (by linarith only [hy.2, hz.2]) hc (abs_nonneg _) two_pos.le
    exact (R n).truncation κ (word n) (hw n) (law n) (fun θ => (word j θ).val)
      (M.prefix_eq n j hj) (fun θ => (M.Y j θ)^2) (m2 j) (h2 j)
      ((M.meas j).pow_const (2:ℕ)) yu (fun x => ((R n).Z j x)^2)
      (M.f2 j) (M.test2 j) sqdiff

include M hw law in
theorem retained {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (h1 : ∀ j, Measurable (m1 j))
    (unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ m1 j θ ∧ m1 j θ ≤ 1) (h2 : ∀ j, Integrable (m2 j) κ)
    (freq : Tendsto (fun n : ℕ => κ.real {θ | ε * (n : ℝ) / 2 <
      (((range n).filter (fun j => m2 j θ - (m1 j θ)^2 < 32 * v)).card : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n => (Tree.canonical ha (p n) (nn n) (tot n)).retained
      ((Tree.canonical ha (p n) (nn n) (tot n)).keep v ε)) atTop (𝓝 1) := by
  obtain ⟨e1,e2,he1,he2,err1,err2⟩ := M.errors hw law h1 unit h2
  exact retained_tendsto_moments κ ha p nn tot hv hε word hw law m1 m2 h1 unit h2 freq
    e1 e2 he1 he2 err1 err2

#print axioms Tree.keyed_test
#print axioms Tree.truncation
#print axioms errors
#print axioms retained
end FullMoments
end PrefixTree
