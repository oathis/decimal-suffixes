import FiniteEntropy

/-!
# Subadditivity for finite joint entropy

Two deterministic projections of the same probability row determine its
atom whenever the pair of projections is injective. The product of their
marginal laws then gives reference weights of total mass at most one.
Zero atoms are allowed, and independence is not assumed.
-/

open CylinderSpace Finset

namespace FiniteEntropy

variable {p q r : Row}

/-- Pulling the product measure back through an injection counts each
pair of marginal atoms at most once. -/
theorem product_mass_le_one (P : Projection p q) (Q : Projection p r)
    (hp : UnitMass p) (hinj : Function.Injective (fun i => (P.f i, Q.f i))) :
    ∑ i, v q (P.f i) * v r (Q.f i) ≤ 1 := by
  let w : Idx q × Idx r → ℝ := fun z => v q z.1 * v r z.2
  let f := fun i => (P.f i, Q.f i)
  calc
    _ = ∑ z ∈ univ.image f, w z :=
      (sum_image (f := w) (g := f) (s := univ) hinj.injOn).symm
    _ ≤ ∑ z, w z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun z _ _ => mul_nonneg (nn q z.1) (nn r z.2))
    _ = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [w, ← mul_sum, show ∑ j, v r j = 1 from Q.unit hp, mul_one]
      exact P.unit hp

/-- The expected log of the product splits into the two marginal scores.
For an atom of zero joint mass the weighted terms vanish without calling
the logarithm multiplication rule at zero. -/
theorem product_log_sum (P : Projection p q) (Q : Projection p r) :
    ∑ i, v p i * Real.log (v q (P.f i) * v r (Q.f i)) = score q + score r := by
  rw [← P.log_sum, ← Q.log_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (nn p i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul, zero_mul, zero_add]
  · rw [Real.log_mul (h.trans_le (P.below i)).ne' (h.trans_le (Q.below i)).ne', mul_add]

theorem pair_score (P : Projection p q) (Q : Projection p r)
    (hp : UnitMass p) (hinj : Function.Injective (fun i => (P.f i, Q.f i))) :
    score q + score r ≤ score p := by
  rw [← product_log_sum P Q]
  exact gibbs hp (fun i => v q (P.f i) * v r (Q.f i))
    (fun i => mul_nonneg (nn q _) (nn r _))
    (fun i h => mul_pos (h.trans_le (P.below i)) (h.trans_le (Q.below i)))
    (product_mass_le_one P Q hp hinj)

/-- The base-a entropy of a joint observable is bounded by the sum of
the entropies of the two projections that jointly determine it. -/
theorem pair (a : ℕ) (ha : 2 ≤ a) {p q r : Row}
    (P : Projection p q) (Q : Projection p r) (hp : UnitMass p)
    (hinj : Function.Injective (fun i => (P.f i, Q.f i))) :
    let term := fun x : Prob => -(x.val * Real.log x.val) / Real.log a
    mass term p ≤ mass term q + mass term r := by
  dsimp only
  have ha' : 0 < Real.log a := Real.log_pos (by exact_mod_cast (show 1 < a from ha))
  rw [mass_score, mass_score, mass_score, ← add_div]
  apply div_le_div_of_nonneg_right _ ha'.le
  simpa only [neg_add] using neg_le_neg (pair_score P Q hp hinj)

#print axioms product_mass_le_one
#print axioms product_log_sum
#print axioms pair_score
#print axioms pair

end FiniteEntropy
