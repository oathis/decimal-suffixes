import CanonicalWords
import Trimming

/-!
# Finite tail moments and the approximation of the variance

The tail observation removes the common prefix and measures the remainder
in units of the current cell. Its conditional moments give the prefix
variance exactly, including on zero-mass fibers. First and second moment
errors then control the integrated variance error and hence retention.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace PrefixTree
namespace Tree

variable {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n)

/-- Normalized digit tail after the prefix of length j. -/
def Z (j : ℕ) (x : X) : ℝ :=
  (a:ℝ)^j * (R.Y x - (R.key j x : ℝ) / (a:ℝ)^j)

def first (j : ℕ) (x : X) := ∑ y, R.cond j x y * R.Z j y

def second (j : ℕ) (x : X) := ∑ y, R.cond j x y * (R.Z j y)^2

theorem first_scaled (j : ℕ) (x : X) (hp : 0 < R.mass j x) :
    R.first j x = (a:ℝ)^j * (R.mean j x - (R.key j x : ℝ) / (a:ℝ)^j) := by
  let c := (R.key j x : ℝ) / (a:ℝ)^j
  calc
    _ = (a:ℝ)^j * ((∑ y, R.cond j x y * R.Y y) - (∑ y, R.cond j x y) * c) := by
      rw [sum_mul, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases h : R.cond j x y = 0
      · simp [h]
      rw [Z, (R.cond_support j x y h).1]
      unfold c
      ring
    _ = _ := by rw [R.cond_one j x hp, one_mul, mean, ite_eq_left hp]

theorem var_moments (j : ℕ) (x : X) :
    R.var j x = R.second j x - (R.first j x)^2 := by
  rcases (R.mass_nn j x).eq_or_lt with h | h
  · simp [var, first, second, cond, ← h]
  have reduce : R.var j x = ∑ y, (R.cond j x y * (R.Z j y)^2 -
      2 * R.first j x * (R.cond j x y * R.Z j y) + R.cond j x y * (R.first j x)^2) := by
    apply sum_congr rfl
    intro y _
    by_cases hy : R.cond j x y = 0
    · simp [hy]
    have e : (a:ℝ)^j * (R.Y y - R.mean j x) = R.Z j y - R.first j x := by
      rw [Z, R.first_scaled j x h, (R.cond_support j x y hy).1]
      ring
    rw [e]
    ring
  rw [reduce, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, R.cond_one j x h]
  change R.second j x - 2 * R.first j x * R.first j x + 1 * (R.first j x)^2 = _
  ring

variable (ha : 2 ≤ a) (p : Fin (a^n) → ℝ) (nn : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1)

theorem canonical_Z (j : ℕ) (hj : j ≤ n) (x : Fin (a^n)) :
    (canonical ha p nn tot).Z j x =
      ((x.val % a^(n-j) : ℕ) : ℝ) / (a:ℝ)^(n-j) := by
  have hp : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  have hjp := pow_pos hp j
  have hr := pow_pos hp (n-j)
  have mul : (a:ℝ)^n = (a:ℝ)^j * (a:ℝ)^(n-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  change (a:ℝ)^j * ((x.val:ℝ)/(a:ℝ)^n - ((x.val / a^(n-j) : ℕ) : ℝ)/(a:ℝ)^j) = _
  rw [mul_sub, mul_div_cancel₀ _ hjp.ne', mul, ← mul_div_assoc,
    mul_div_mul_left _ _ hjp.ne', sub_eq_iff_eq_add, div_eq_iff hr.ne',
    add_mul, div_mul_cancel₀ _ hr.ne', mul_comm _ ((a:ℝ)^(n-j))]
  exact_mod_cast (Nat.mod_add_div x.val (a^(n-j))).symm

theorem canonical_Z_unit (j : ℕ) (hj : j ≤ n) (x : Fin (a^n)) :
    0 ≤ (canonical ha p nn tot).Z j x ∧ (canonical ha p nn tot).Z j x ≤ 1 := by
  rw [canonical_Z ha p nn tot j hj]
  have hp : 0 < a := by omega
  have hr : 0 < (a:ℝ)^(n-j) := pow_pos (Nat.cast_pos.mpr hp) _
  refine ⟨div_nonneg (Nat.cast_nonneg _) hr.le, (div_le_iff₀ hr).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (Nat.mod_lt x.val (pow_pos hp (n-j))).le

theorem first_unit (j : ℕ) (x : X) (unit : ∀ y, 0 ≤ R.Z j y ∧ R.Z j y ≤ 1) :
    0 ≤ R.first j x ∧ R.first j x ≤ 1 := by
  exact ⟨sum_nonneg (fun y _ => mul_nonneg (R.cond_nn _ _ _) (unit y).1),
    (sum_le_sum (fun y _ => mul_le_of_le_one_right
      (R.cond_nn j x y) (unit y).2)).trans (R.cond_le_one _ _)⟩

theorem second_unit (j : ℕ) (x : X) (unit : ∀ y, 0 ≤ R.Z j y ∧ R.Z j y ≤ 1) :
    0 ≤ R.second j x ∧ R.second j x ≤ 1 := by
  exact ⟨sum_nonneg (fun _ _ => mul_nonneg (R.cond_nn _ _ _) (sq_nonneg _)),
    (sum_le_sum (fun y _ => mul_le_of_le_one_right (R.cond_nn j x y)
      (pow_le_one₀ (unit y).1 (unit y).2))).trans (R.cond_le_one _ _)⟩

end Tree

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

private theorem integrable_unit (f : Θ → ℝ) (hf : Measurable f)
    (unit : ∀ᵐ θ ∂κ, 0 ≤ f θ ∧ f θ ≤ 1) : Integrable f κ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards [unit] with θ h
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem integrable_variance (m1 m2 : Θ → ℝ) (h1 : Measurable m1)
    (unit : ∀ᵐ θ ∂κ, 0 ≤ m1 θ ∧ m1 θ ≤ 1) (h2 : Integrable m2 κ) :
    Integrable (fun θ => m2 θ - (m1 θ)^2) κ := by
  apply h2.sub (integrable_unit κ _ (h1.pow_const (2:ℕ)) _)
  filter_upwards [unit] with θ h
  exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩

theorem moment_difference {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (s t : ℝ) :
    |(s - x^2) - (t - y^2)| ≤ |s-t| + 2*|x-y| := by
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hx.2, hy.2]) (abs_nonneg _)

/-- The first moment costs twice its approximation error. The second
moment contributes its error once. -/
theorem variance_error {a n : ℕ} (ha : 2 ≤ a) (p : Fin (a^n) → ℝ)
    (nn : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1) (word : Θ → Fin (a^n))
    (hw : Measurable word) (j : ℕ) (hj : j < n) (m1 m2 : Θ → ℝ)
    (h1 : Measurable m1) (unit : ∀ᵐ θ ∂κ, 0 ≤ m1 θ ∧ m1 θ ≤ 1)
    (h2 : Integrable m2 κ) {e1 e2 : ℝ}
    (err1 : (∫ θ, |m1 θ - (Tree.canonical ha p nn tot).first j (word θ)| ∂κ) ≤
      e1 + (1 / (a:ℝ))^(n-j))
    (err2 : (∫ θ, |m2 θ - (Tree.canonical ha p nn tot).second j (word θ)| ∂κ) ≤
      e2 + 2*(1 / (a:ℝ))^(n-j)) :
    (∫ θ, |(m2 θ - (m1 θ)^2) - (Tree.canonical ha p nn tot).var j (word θ)| ∂κ) ≤
      (e2 + 2*e1) + 4*(1 / (a:ℝ))^(n-j) := by
  let R := Tree.canonical ha p nn tot
  have z := Tree.canonical_Z_unit ha p nn tot j hj.le
  have f1 : Integrable (fun θ => R.first j (word θ)) κ :=
    integrable_unit κ _ ((measurable_of_finite (R.first j)).comp hw)
      (Eventually.of_forall (fun θ => R.first_unit j (word θ) z))
  have f2 : Integrable (fun θ => R.second j (word θ)) κ :=
    integrable_unit κ _ ((measurable_of_finite (R.second j)).comp hw)
      (Eventually.of_forall (fun θ => R.second_unit j (word θ) z))
  have d1 : Integrable (fun θ => |m1 θ - R.first j (word θ)|) κ :=
    ((integrable_unit κ m1 h1 unit).sub f1).abs
  have d2 : Integrable (fun θ => |m2 θ - R.second j (word θ)|) κ := (h2.sub f2).abs
  have v := ((integrable_variance κ m1 m2 h1 unit h2).sub
    (R.var_integrable κ word hw j hj.le)).abs
  calc
    _ ≤ ∫ θ, |m2 θ - R.second j (word θ)| + 2*|m1 θ - R.first j (word θ)| ∂κ := by
      apply integral_mono_ae v (d2.add (d1.const_mul 2))
      filter_upwards [unit] with θ h
      change |(m2 θ - (m1 θ)^2) - R.var j (word θ)| ≤ _
      rw [R.var_moments]
      exact moment_difference h (R.first_unit j (word θ) z) _ _
    _ ≤ _ := by
      rw [integral_add d2 (d1.const_mul 2), integral_const_mul]
      exact (add_le_add err2 (mul_le_mul_of_nonneg_left err1 two_pos.le)).trans_eq (by ring)

/-- Retention for canonical word laws from the first two moment errors
and the limiting frequency estimate. -/
theorem retained_tendsto_moments {a : ℕ} (ha : 2 ≤ a)
    (p : ∀ n, Fin (a^n) → ℝ) (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
    {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (word : ∀ n, Θ → Fin (a^n))
    (hw : ∀ n, Measurable (word n)) (law : ∀ n x, κ.real {θ | word n θ = x} = p n x)
    (m1 m2 : ℕ → Θ → ℝ) (h1 : ∀ j, Measurable (m1 j))
    (unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ m1 j θ ∧ m1 j θ ≤ 1) (h2 : ∀ j, Integrable (m2 j) κ)
    (freq : Tendsto (fun n : ℕ => κ.real {θ | ε * (n : ℝ) / 2 <
      (((range n).filter (fun j => m2 j θ - (m1 j θ)^2 < 32 * v)).card : ℝ)}) atTop (𝓝 0))
    (e1 e2 : ℕ → ℝ) (he1 : Tendsto e1 atTop (𝓝 0)) (he2 : Tendsto e2 atTop (𝓝 0))
    (err1 : ∀ n j, j < n → (∫ θ, |m1 j θ -
      (Tree.canonical ha (p n) (nn n) (tot n)).first j (word n θ)| ∂κ) ≤
      e1 j + (1 / (a:ℝ))^(n-j))
    (err2 : ∀ n j, j < n → (∫ θ, |m2 j θ -
      (Tree.canonical ha (p n) (nn n) (tot n)).second j (word n θ)| ∂κ) ≤
      e2 j + 2*(1 / (a:ℝ))^(n-j)) :
    Tendsto (fun n => (Tree.canonical ha (p n) (nn n) (tot n)).retained
      ((Tree.canonical ha (p n) (nn n) (tot n)).keep v ε)) atTop (𝓝 1) := by
  let R (n : ℕ) := Tree.canonical ha (p n) (nn n) (tot n)
  have he : Tendsto (fun j => e2 j + 2*e1 j) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using he2.add (he1.const_mul 2)
  apply retained_tendsto κ ha R hv hε word hw law (fun j θ => m2 j θ - (m1 j θ)^2)
    (fun j => integrable_variance κ _ _ (h1 j) (unit j) (h2 j)) freq _ he
  intro n j hj
  exact variance_error κ ha (p n) (nn n) (tot n) (word n) (hw n) j hj
    (m1 j) (m2 j) (h1 j) (unit j) (h2 j) (err1 n j hj) (err2 n j hj)

#print axioms Tree.var_moments
#print axioms Tree.canonical_Z
#print axioms variance_error
#print axioms retained_tendsto_moments
end PrefixTree
