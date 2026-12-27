import TailTruncation

/-!
# Prefix and truncation estimates from the floor decomposition

If the base-a expansion at each depth is an integer word plus a fractional
tail in [0,1), the two finite truncation hypotheses follow exactly. The
strict upper endpoint rules out a second coding at cylinder boundaries.
-/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace PrefixTree

theorem Tree.floor_tail {a n : ℕ} (ha : 2 ≤ a)
    (p : Fin (a^n) → ℝ) (nn : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1)
    (j : ℕ) (hj : j ≤ n) (x : Fin (a^n)) (y : Fin (a^j))
    {u v : ℝ} (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1)
    (e : ((y.val:ℝ) + u) * (a:ℝ)^(n-j) = (x.val:ℝ) + v) :
    y.val = (canonical ha p nn tot).key j x ∧
      |u - (canonical ha p nn tot).Z j x| ≤ (1 / (a:ℝ))^(n-j) := by
  have hq : 0 < (a:ℝ)^(n-j) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have lo : (y.val:ℝ) * (a:ℝ)^(n-j) < (x.val:ℝ) + 1 := by
    linarith only [mul_nonneg hu.1 hq.le, hv.2, e]
  have hi : (x.val:ℝ) < ((y.val:ℝ) + 1) * (a:ℝ)^(n-j) := by
    linarith only [mul_lt_mul_of_pos_right hu.2 hq, hv.1, e]
  have quotient : x.val / a^(n-j) = y.val := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.lt_add_one_iff.mp
      exact_mod_cast lo
    · exact_mod_cast hi
  refine ⟨quotient.symm, ?_⟩
  have hx := Nat.mod_add_div x.val (a^(n-j))
  rw [quotient] at hx
  have he : ((x.val % a^(n-j) : ℕ) : ℝ) + (a:ℝ)^(n-j) * y.val = x.val := by
    exact_mod_cast hx
  have tail : u - (canonical ha p nn tot).Z j x = v / (a:ℝ)^(n-j) := by
    rw [canonical_Z ha p nn tot j hj, eq_div_iff hq.ne', sub_mul, div_mul_cancel₀ _ hq.ne']
    linarith only [he, e]
  rw [tail, abs_of_nonneg (div_nonneg hv.1 hq.le), div_pow, one_pow]
  exact div_le_div_of_nonneg_right hv.2.le hq.le

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ)
  {a : ℕ} (ha : 2 ≤ a) (p : ∀ n, Fin (a^n) → ℝ)
  (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
  (word : ∀ n, Θ → Fin (a^n)) (Y : ℕ → Θ → ℝ)

theorem prefix_tail (unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ Y j θ ∧ Y j θ < 1)
    (digits : ∀ j, ∀ᵐ θ ∂κ, (a:ℝ)^j * Y 0 θ = ((word j θ).val:ℝ) + Y j θ)
    (n j : ℕ) (hj : j < n) :
    ∀ᵐ θ ∂κ, (word j θ).val = (Tree.canonical ha (p n) (nn n) (tot n)).key j (word n θ) ∧
      |Y j θ - (Tree.canonical ha (p n) (nn n) (tot n)).Z j (word n θ)| ≤
        (1/(a:ℝ))^(n-j) := by
  filter_upwards [unit j, unit n, digits j, digits n] with θ hu hv ej en
  refine Tree.floor_tail ha _ _ _ j hj.le _ _ hu hv ?_
  rw [← ej, ← en, mul_right_comm, ← pow_add, Nat.add_sub_of_le hj.le]

/-- Construct all finite error hypotheses from the digit decomposition,
prefix tests for the two moments, and their two L¹ limits. -/
def FullMoments.ofDigits (m1 m2 : ℕ → Θ → ℝ)
    (meas : ∀ j, Measurable (Y j))
    (unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ Y j θ ∧ Y j θ < 1)
    (digits : ∀ j, ∀ᵐ θ ∂κ, (a:ℝ)^j * Y 0 θ = ((word j θ).val:ℝ) + Y j θ)
    (f1 f2 : ℕ → ℕ → ℝ)
    (test1 : ∀ j (W : ℕ → ℝ), (∫ θ, W (word j θ).val * f1 j (word j θ).val ∂κ) =
      ∫ θ, W (word j θ).val * Y j θ ∂κ)
    (test2 : ∀ j (W : ℕ → ℝ), (∫ θ, W (word j θ).val * f2 j (word j θ).val ∂κ) =
      ∫ θ, W (word j θ).val * (Y j θ)^2 ∂κ)
    (limit1 : Tendsto (fun j => ∫ θ, |m1 j θ - f1 j (word j θ).val| ∂κ) atTop (𝓝 0))
    (limit2 : Tendsto (fun j => ∫ θ, |m2 j θ - f2 j (word j θ).val| ∂κ) atTop (𝓝 0)) :
    FullMoments κ ha p nn tot word m1 m2 where
  Y := Y
  meas := meas
  unit := fun j => (unit j).mono (fun _ h => ⟨h.1, h.2.le⟩)
  prefix_eq := fun n j hj =>
    (prefix_tail κ ha p nn tot word Y unit digits n j hj).mono (fun _ h => h.1)
  close := fun n j hj =>
    (prefix_tail κ ha p nn tot word Y unit digits n j hj).mono (fun _ h => h.2)
  f1 := f1
  f2 := f2
  test1 := test1
  test2 := test2
  limit1 := limit1
  limit2 := limit2

#print axioms Tree.floor_tail
#print axioms prefix_tail
#print axioms FullMoments.ofDigits
end PrefixTree
