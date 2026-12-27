import PrefixTree

/-!
# Conditional variance along a finite prefix tree

Reversibility of conditional resampling inside a finer fiber gives the
tower identity. Orthogonality to fiber-constant functions then gives an
exact variance split into the squared increment and a squared residual.
The diameter assumption bounds this residual at the finer scale.
-/

open Finset
noncomputable section
namespace PrefixTree.Tree

variable {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n)

theorem mean_diam (j : ℕ) (hj : j ≤ n) (k l : ℕ) (hk : j ≤ k) (hl : j ≤ l)
    (y z : X) (h : R.key j y = R.key j z) :
    |(a : ℝ) ^ j * (R.mean k y - R.mean l z)| ≤ 1 := by
  apply R.mean_ball l z
  intro w hw
  rw [abs_mul, abs_sub_comm, ← abs_mul]
  apply R.mean_ball k y
  intro t ht
  apply R.narrow j hj
  exact (R.nested j l hl w z hw).trans (h.symm.trans (R.nested j k hk t y ht).symm)

theorem width (j b : ℕ) (x : X) (hj : j ≤ n) (y z : X) :
    |R.delta j b x y - R.delta j b x z| ≤ 1 := by
  have h : j ≤ j + b := Nat.le_add_right _ _
  unfold delta
  split
  next hy =>
    split
    next hz =>
      rw [← mul_sub, sub_sub_sub_cancel_right]
      exact R.mean_diam j hj _ _ h h y z (hy.trans hz.symm)
    next =>
      rw [sub_zero]
      exact R.mean_diam j hj _ _ h le_rfl y x hy
  next =>
    split
    next hz =>
      rw [zero_sub, abs_neg]
      exact R.mean_diam j hj _ _ h le_rfl z x hz
    next => simp

/-- Detailed balance of resampling at depth k under a depth-j conditional law. -/
theorem balance (j k : ℕ) (hjk : j ≤ k) (x y z : X) :
    R.cond j x y * R.cond k y z = R.cond j x z * R.cond k z y := by
  by_cases hk : R.key k z = R.key k y
  · have hj := R.nested j k hjk z y hk
    unfold cond
    rw [ite_eq_left hk, ite_eq_left hk.symm, R.mass_same k z y hk, hj]
    split <;> ring
  · simp [cond, hk, Ne.symm hk]

theorem tower (j k : ℕ) (hjk : j ≤ k) (x : X) (F : X → ℝ) :
    ∑ y, R.cond j x y * (∑ z, R.cond k y z * F z) = ∑ z, R.cond j x z * F z := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [R.balance j k hjk x _ z, mul_assoc]
  rw [← mul_sum, ← sum_mul]
  by_cases hz : R.cond j x z = 0
  · simp [hz]
  have hp := (R.cond_support j x z hz).2.trans_le (R.p_le_mass k z)
  rw [R.cond_one k z hp, one_mul]

theorem orthogonal (j k : ℕ) (hjk : j ≤ k) (x : X) (F : X → ℝ)
    (hF : ∀ y z, R.key k y = R.key k z → 0 < R.mass k y → F y = F z) :
    ∑ y, R.cond j x y * (F y * (R.Y y - R.mean k y)) = 0 := by
  rw [← R.tower j k hjk x (fun y => F y * (R.Y y - R.mean k y))]
  apply sum_eq_zero
  intro y _
  by_cases hy : R.cond j x y = 0
  · rw [hy, zero_mul]
  have hp := (R.cond_support j x y hy).2.trans_le (R.p_le_mass k y)
  have he : ∑ z, R.cond k y z * (F z * (R.Y z - R.mean k z)) =
      F y * (∑ z, R.cond k y z * (R.Y z - R.mean k y)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases hz : R.cond k y z = 0
    · simp [hz]
    have hk := (R.cond_support k y z hz).1.symm
    rw [← hF y z hk hp, ← R.mean_same k y z hk hp, mul_left_comm]
  rw [he]
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, R.cond_one k y hp, one_mul, mean, ite_eq_left hp, sub_self]

theorem residual_zero (j k : ℕ) (hjk : j ≤ k) (x : X) :
    ∑ y, R.cond j x y * (R.Y y - R.mean k y) = 0 := by
  simpa only [one_mul] using R.orthogonal j k hjk x (fun _ => 1) (fun _ _ _ _ => rfl)

theorem center (j b : ℕ) (x : X) : ∑ y, R.cond j x y * R.delta j b x y = 0 := by
  calc
    _ = (a : ℝ) ^ j * ((∑ y, R.cond j x y * (R.Y y - R.mean j y)) -
        ∑ y, R.cond j x y * (R.Y y - R.mean (j + b) y)) := by
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hy : R.cond j x y = 0
      · simp [hy]
      obtain ⟨hk, hp⟩ := R.cond_support j x y hy
      rw [delta, ite_eq_left hk, R.mean_same j y x hk (hp.trans_le (R.p_le_mass j y))]
      ring
    _ = 0 := by
      rw [R.residual_zero j j le_rfl, R.residual_zero j (j+b) (Nat.le_add_right _ _)]
      ring

/-- Remaining uncertainty after b more digits, measured in units of the parent. -/
def residual (j b : ℕ) (y : X) : ℝ :=
  (a : ℝ) ^ j * (R.Y y - R.mean (j + b) y)

theorem delta_same (j b : ℕ) (x y z : X) (h : R.key (j+b) y = R.key (j+b) z)
    (hp : 0 < R.mass (j+b) y) : R.delta j b x y = R.delta j b x z := by
  rw [delta, delta, R.nested j (j+b) (Nat.le_add_right _ _) y z h,
    R.mean_same (j+b) y z h hp]

theorem variance_eq (j b : ℕ) (x : X) :
    R.var j x = (∑ y, R.cond j x y * (R.delta j b x y) ^ 2) +
      ∑ y, R.cond j x y * (R.residual j b y) ^ 2 := by
  have ho := R.orthogonal j (j + b) (Nat.le_add_right _ _) x
    (fun y => 2 * (a : ℝ) ^ j * R.delta j b x y)
    (fun y z h hp => by rw [R.delta_same j b x y z h hp])
  unfold var
  rw [← sum_add_distrib, ← add_zero (∑ y, (R.cond j x y * _ + _)), ← ho, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : R.cond j x y = 0
  · simp [hy]
  rw [delta, ite_eq_left (R.cond_support j x y hy).1, residual]
  ring

theorem residual_bound (ha : 2 ≤ a) (j b : ℕ) (hjb : j + b ≤ n) (y : X) :
    |R.residual j b y| ≤ 1 / (a : ℝ) ^ b := by
  have hb : 0 < (a : ℝ) ^ b := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have e := R.error (j + b) hjb y
  rw [pow_add, mul_right_comm, ← residual, abs_mul, abs_of_pos hb] at e
  exact (le_div_iff₀ hb).mpr e

theorem variance (ha : 2 ≤ a) (j b : ℕ) (x : X) (hjb : j + b ≤ n) :
    R.var j x ≤ (∑ y, R.cond j x y * (R.delta j b x y) ^ 2) +
      (1 / (a : ℝ) ^ b) ^ 2 := by
  rw [R.variance_eq j b x]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) (R.cond_le_one j x))
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (R.cond_nn j x y)
  exact sq_le_sq.mpr ((R.residual_bound ha j b hjb y).trans (le_abs_self _))

#print axioms width
#print axioms balance
#print axioms tower
#print axioms orthogonal
#print axioms center
#print axioms variance_eq
#print axioms residual_bound
#print axioms variance

end PrefixTree.Tree
