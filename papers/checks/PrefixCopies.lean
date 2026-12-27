import PrefixTree
import SmoothStep

/-!
# Conditioning a finite product law on a tuple of prefixes

The unnormalized restriction is the product of the prefix masses times
the product of the individual conditional weights. This identity holds
even if some of the prefixes have probability zero.
-/
open Real Finset
noncomputable section
namespace PrefixTree.Tree
variable {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n) {k : ℕ}

def joint (w : Fin k → X) := ∏ i, R.p (w i)
def keys (j : ℕ) (w : Fin k → X) := fun i => R.key j (w i)
def weight (j : ℕ) (w : Fin k → X) := ∏ i, R.mass j (w i)
def conds (j : ℕ) (w y : Fin k → X) := ∏ i, R.cond j (w i) (y i)

theorem joint_nn (w : Fin k → X) : 0 ≤ R.joint w :=
  prod_nonneg fun _ _ => R.nn _

theorem joint_total (k : ℕ) : ∑ w : Fin k → X, R.joint w = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [R.total]

theorem mass_mul_cond (j : ℕ) (x y : X) :
    R.mass j x * R.cond j x y = if R.key j y = R.key j x then R.p y else 0 := by
  unfold cond
  by_cases h : R.key j y = R.key j x
  · rw [ite_eq_left h]
    rcases (R.mass_nn j x).eq_or_lt with h0|h0
    · have z : R.p y = 0 := le_antisymm
        ((R.p_le_mass j y).trans_eq ((R.mass_same j y x h).trans h0.symm)) (R.nn y)
      simp [z]
    · exact mul_div_cancel₀ _ h0.ne'
  · simp [h]

theorem on_fiber (j : ℕ) (w y : Fin k → X) :
    R.weight j w * R.conds j w y = if R.keys j y = R.keys j w then R.joint y else 0 := by
  unfold weight conds
  rw [← prod_mul_distrib]
  simp only [R.mass_mul_cond]
  split
  next h =>
    exact prod_congr rfl (fun i _ => ite_eq_left (show R.key j (y i) = R.key j (w i)
      from congrFun h i))
  next h =>
    have ne : ∃ i, R.key j (y i) ≠ R.key j (w i) := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := ne
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem condition (j : ℕ) (w : Fin k → X) (f : (Fin k → X) → ℝ) :
    (∑ y with R.keys j y = R.keys j w, R.joint y * f y) =
      R.weight j w * ∑ y, R.conds j w y * f y := by
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc, R.on_fiber]
  split <;> simp

theorem total_fiber (j : ℕ) (w : Fin k → X) :
    (∑ y with R.keys j y = R.keys j w, R.joint y) = R.weight j w := by
  have eq : (∑ y with R.keys j y = R.keys j w, R.joint y) =
      ∑ y : Fin k → X, ∏ i, (if R.key j (y i) = R.key j (w i) then R.p (y i) else 0) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    rw [← R.on_fiber]
    unfold weight conds
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => R.mass_mul_cond j (w i) (y i))
  rw [eq, ← Fintype.prod_sum (fun (i : Fin k) (y : X) => if R.key j y = R.key j (w i) then R.p y else 0)]
  unfold weight mass
  simp only [sum_filter]

theorem weight_nn (j : ℕ) (w : Fin k → X) : 0 ≤ R.weight j w :=
  prod_nonneg fun _ _ => R.mass_nn _ _

theorem each_pos (j : ℕ) (w : Fin k → X) (h : 0 < R.weight j w) (i : Fin k) :
    0 < R.mass j (w i) := by
  exact lt_of_le_of_ne (R.mass_nn _ _) (fun e => h.ne'
    (prod_eq_zero (mem_univ i) e.symm))

theorem mean_agree (j : ℕ) (x y : X) (hk : R.key j x = R.key j y) (hy : 0 < R.p y) :
    R.mean j x = R.mean j y := by
  have hm := hy.trans_le (R.p_le_mass j y)
  rw [mean, mean, R.mass_same j x y hk, ite_eq_left hm, ite_eq_left hm, R.cond_same j x y hk]

#print axioms joint_total
#print axioms mass_mul_cond
#print axioms on_fiber
#print axioms condition
#print axioms total_fiber
#print axioms each_pos
#print axioms mean_agree
end PrefixTree.Tree
