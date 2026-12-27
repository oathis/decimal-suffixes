import SmoothOffsets

/-!
# From a conditional bound on a prefix to the weighted step

Summing over the observed keys avoids choosing a representative with
positive mass. The hypothesis and conclusion use unnormalized sums,
so null fibers need no special convention for conditional probabilities.
-/

noncomputable section
open Finset
namespace SmoothOffsets

private theorem weighted_core {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (key : Ω → Y) (p Q0 Q1 : Ω → ℝ) (bad : Ω → Bool) (F : Bool → ℝ)
    (hF : ∀ z, 0 < F z)
    (hb : ∀ x y, key x = key y → bad x = bad y)
    (hQ : ∀ x y, key x = key y → p y ≠ 0 → Q0 x = Q0 y)
    (local_est : ∀ x, (∑ y with key y = key x, p y * Q1 y) ≤
      (∑ y with key y = key x, p y) * (F (bad x) * Q0 x))
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x)
    (hw : ∀ x y, key x = key y → W x = W y) :
    (∑ y, p y * W y * Q1 y / F (bad y)) ≤ ∑ y, p y * W y * Q0 y := by
  have maps : ∀ x ∈ univ, key x ∈ univ.image key := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro a ha
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  calc
    _ = ((∑ y with key y = key x, p y * Q1 y) * W x) / F (bad x) := by
      rw [div_eq_mul_inv, sum_mul, sum_mul]
      apply sum_congr rfl
      intro y hy
      have h := (mem_filter.mp hy).2
      rw [hb y x h, hw y x h, div_eq_mul_inv]
      ring
    _ ≤ (∑ y with key y = key x, p y) * (W x * Q0 x) := by
      apply (div_le_iff₀ (hF _)).mpr
      apply (mul_le_mul_of_nonneg_right (local_est x) (hW x)).trans
      exact le_of_eq (by ring)
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro y hy
      have h := (mem_filter.mp hy).2
      by_cases h0 : p y = 0
      · simp [h0]
      rw [hQ x y h.symm h0, hw y x h, mul_assoc]

theorem weighted {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (key : Ω → Y) (p Q0 Q1 : Ω → ℝ) (bad : Ω → Bool) (F : Bool → ℝ)
    (hF : ∀ z, 0 < F z)
    (hb : ∀ x y, key x = key y → bad x = bad y)
    (hQ : ∀ x y, key x = key y → Q0 x = Q0 y)
    (local_est : ∀ x, (∑ y with key y = key x, p y * Q1 y) ≤
      (∑ y with key y = key x, p y) * (F (bad x) * Q0 x))
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x)
    (hw : ∀ x y, key x = key y → W x = W y) :
    (∑ y, p y * W y * Q1 y / F (bad y)) ≤ ∑ y, p y * W y * Q0 y :=
  weighted_core key p Q0 Q1 bad F hF hb (fun x y e _ => hQ x y e) local_est W hW hw

/-- Support version. A fiber of zero mass contributes zero independently
of the chosen values of Q0 there. -/
theorem weighted_support {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (key : Ω → Y) (p Q0 Q1 : Ω → ℝ) (bad : Ω → Bool) (F : Bool → ℝ)
    (hF : ∀ z, 0 < F z)
    (hb : ∀ x y, key x = key y → bad x = bad y)
    (hQ : ∀ x y, key x = key y → 0 < p y → Q0 x = Q0 y)
    (p_nn : ∀ y, 0 ≤ p y)
    (local_est : ∀ x, (∑ y with key y = key x, p y * Q1 y) ≤
      (∑ y with key y = key x, p y) * (F (bad x) * Q0 x))
    (W : Ω → ℝ) (hW : ∀ x, 0 ≤ W x)
    (hw : ∀ x y, key x = key y → W x = W y) :
    (∑ y, p y * W y * Q1 y / F (bad y)) ≤ ∑ y, p y * W y * Q0 y :=
  weighted_core key p Q0 Q1 bad F hF hb
    (fun x y e h => hQ x y e (lt_of_le_of_ne (p_nn y) (Ne.symm h))) local_est W hW hw

#print axioms weighted
#print axioms weighted_support
end SmoothOffsets
