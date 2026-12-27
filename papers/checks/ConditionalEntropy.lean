import FiniteEntropy

/-!
# Conditional subadditivity on finite tables

The fine block p projects onto two adjacent fine blocks q and r.
The coarse versions of these three blocks are s, u and t. All seven maps
are deterministic and push the indicated probability tables forward.
A pair of fine blocks determines the whole fine block. Marginals of the
coarse block agree with coarsening the corresponding fine blocks.
-/

open CylinderSpace Finset
noncomputable section
namespace FiniteEntropy
variable {p q r s u t : Row}

namespace Projection

def kernel (P : Projection p q) (j : Idx q) (i : Idx p) : ℝ :=
  if P.f i = j then v p i / v q j else 0

theorem kernel_nn (P : Projection p q) (j : Idx q) (i : Idx p) : 0 ≤ P.kernel j i := by
  unfold kernel
  split
  · exact div_nonneg (nn _ _) (nn _ _)
  · exact le_refl _

theorem kernel_sum (P : Projection p q) (j : Idx q) : ∑ i, P.kernel j i ≤ 1 := by
  unfold kernel
  rw [← sum_filter]
  simp only [div_eq_mul_inv, ← sum_mul, P.push]
  by_cases h : v q j = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]

def thenProj (P : Projection p q) (U : Projection q s) : Projection p s where
  f := fun i => U.f (P.f i)
  push := by
    intro j
    rw [sum_filter, ← U.push j, sum_filter]
    simpa only [mul_ite, mul_one, mul_zero] using
      P.integrate (fun i => if U.f i = j then 1 else 0)

end Projection

structure Split (p s q u r t : Row) where
  x : Projection p q
  y : Projection p r
  z : Projection p s
  left : Projection q u
  right : Projection r t
  l : Projection s u
  h : Projection s t
  comm₁ : ∀ i, left.f (x.f i) = l.f (z.f i)
  comm₂ : ∀ i, right.f (y.f i) = h.f (z.f i)
  inj : Function.Injective (fun i => (x.f i, y.f i))

namespace Split
variable (S : Split p s q u r t)

def weight (a : Idx s × Idx q × Idx r) :=
  v s a.1 * (S.left.kernel (S.l.f a.1) a.2.1 * S.right.kernel (S.h.f a.1) a.2.2)

theorem nonneg (a : Idx s × Idx q × Idx r) : 0 ≤ S.weight a :=
  mul_nonneg (nn _ _) (mul_nonneg (S.left.kernel_nn _ _) (S.right.kernel_nn _ _))

def traceMap (i : Idx p) := (S.z.f i, S.x.f i, S.y.f i)

theorem traceInj : Function.Injective S.traceMap :=
  fun _ _ h => S.inj (congrArg Prod.snd h)

theorem weight_sum (hp : UnitMass p) :
    ∑ i, S.weight (S.traceMap i) ≤ 1 := by
  calc
    _ = ∑ j ∈ univ.image S.traceMap, S.weight j :=
      (sum_image S.traceInj.injOn).symm
    _ ≤ ∑ j ∈ (univ : Finset (Idx s)) ×ˢ (univ : Finset (Idx q)) ×ˢ
        (univ : Finset (Idx r)), S.weight j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i _
        simp
      · exact fun i _ _ => S.nonneg i
    _ ≤ ∑ j, v s j := by
      rw [sum_product]
      apply sum_le_sum
      intro j _
      rw [sum_product]
      unfold weight
      simp only [← mul_sum, ← sum_mul]
      have l := S.left.kernel_sum (S.l.f j)
      have h := S.right.kernel_sum (S.h.f j)
      apply mul_le_of_le_one_right (nn _ _)
      exact (mul_le_of_le_one_right (sum_nonneg fun i _ => S.left.kernel_nn _ _) h).trans l
    _ = 1 := S.z.unit hp

theorem weight_at (i : Idx p) : S.weight (S.traceMap i) =
    v s (S.z.f i) * ((v q (S.x.f i) / v u (S.left.f (S.x.f i))) *
      (v r (S.y.f i) / v t (S.right.f (S.y.f i)))) := by
  simp only [weight, traceMap, Projection.kernel, ← S.comm₁, ← S.comm₂, ite_true]

theorem positive (i : Idx p) (hi : 0 < v p i) : 0 < S.weight (S.traceMap i) := by
  have l := hi.trans_le (S.x.below i)
  have r' := hi.trans_le (S.y.below i)
  rw [S.weight_at]
  exact mul_pos (hi.trans_le (S.z.below i)) (mul_pos
    (div_pos l (l.trans_le (S.left.below _))) (div_pos r' (r'.trans_le (S.right.below _))))

theorem cross :
    ∑ i, v p i * Real.log (S.weight (S.traceMap i)) =
      score s + ((score q - score u) + (score r - score t)) := by
  rw [← S.z.log_sum, ← (S.x.thenProj S.left).log_sum,
      ← (S.y.thenProj S.right).log_sum, ← S.x.log_sum, ← S.y.log_sum,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases (nn p i).eq_or_lt with hi|hi
  · simp only [← hi, zero_mul, sub_self, add_zero]
  · have l := hi.trans_le (S.x.below i)
    have r' := hi.trans_le (S.y.below i)
    have l' := l.trans_le (S.left.below _)
    have r'' := r'.trans_le (S.right.below _)
    rw [S.weight_at, Real.log_mul (hi.trans_le (S.z.below i)).ne'
          (mul_pos (div_pos l l') (div_pos r' r'')).ne',
        Real.log_mul (div_pos l l').ne' (div_pos r' r'').ne',
        Real.log_div l.ne' l'.ne', Real.log_div r'.ne' r''.ne', mul_add, mul_add,
        mul_sub, mul_sub]
    rfl

include S in
theorem conditional (a : ℕ) (ha : 2 ≤ a) (hp : UnitMass p) :
    let term := fun x : Prob => -(x.val * Real.log x.val) / Real.log a
    mass term p - mass term s ≤
      (mass term q - mass term u) + (mass term r - mass term t) := by
  have h := gibbs hp (fun i => S.weight (S.traceMap i)) (fun i => S.nonneg _)
    S.positive (S.weight_sum hp)
  rw [S.cross] at h
  dsimp only
  simp only [mass_score, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (Nat.one_lt_cast.mpr ha)).le

#print axioms Projection.kernel_sum
#print axioms weight_sum
#print axioms cross
#print axioms conditional
end Split
end FiniteEntropy
