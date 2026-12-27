import IndependentSteps

/-!
# Scaled displacement and the point potential

The potential is evaluated at all prefix lengths. At an exact hit
it is bounded below uniformly in the word length. Its evolution on
each positive fiber is the one used in the Fourier estimate.
-/
open Real Finset Smoothing
noncomputable section
namespace PrefixTree.Tree
set_option maxHeartbeats 900000

variable {X : Type} [Fintype X] {a n b : ℕ} {s v : ℝ} (R : Tree X a n)
local notation "T" => (a^b : ℕ)
local notation "W" => (Fin (T^2) → X)

def disp (b : ℕ) (r : ℝ) (j : ℕ) (w : Fin ((a^b)^2) → X) :=
  ((a:ℝ)^j * ((∑ i, R.mean j (w i)) - r)) / (↑(a^b : ℕ) : ℝ)

def potential (b : ℕ) (r : ℝ) (j : ℕ) (w : Fin ((a^b)^2) → X) :=
  exp (-|R.disp b r j w|)

theorem potential_agree (r : ℝ) (j : ℕ) (x y : W) (he : R.keys j x = R.keys j y)
    (hp : 0 < R.joint y) : R.potential b r j x = R.potential b r j y := by
  have e (i : Fin (T^2)) : R.mean j (x i) = R.mean j (y i) :=
    R.mean_agree j _ _ (congrFun he i)
      (lt_of_le_of_ne (R.nn _) (fun h => hp.ne' (prod_eq_zero (mem_univ i) h.symm)))
  simp only [potential, disp, e]

theorem floor_value (h : Ready a b s v) (r : ℝ) (j : ℕ) (hj : j ≤ n) (w : W)
    (hit : ∑ i, R.Y (w i) = r) :
    exp (-(T:ℝ)) ≤ R.potential b r j w := by
  have pos : 0 < (T:ℝ) := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le h.large)
  rw [potential, exp_le_exp, neg_le_neg_iff, disp, abs_div, abs_of_pos pos,
    div_le_iff₀ pos, ← hit, ← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (i : Fin (T^2)) : |(a:ℝ)^j * (R.mean j (w i) - R.Y (w i))| ≤ 1 := by
    rw [← neg_sub, mul_neg, abs_neg]
    exact R.error j hj _
  apply (sum_le_sum (s:=univ) (fun i _ => each i)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, sq]

theorem evolves (h : Ready a b s v) (r : ℝ) (j : ℕ) (hj : j+b ≤ n)
    (w : W) (hw : 0 < R.weight j w) (y : W) (eq : R.keys j y = R.keys j w) :
    R.disp b r (j+b) y = (T:ℝ) * (R.disp b r j w + (R.system h j hj w hw).D y) := by
  have pos : 0 < (T:ℝ) := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le h.large)
  have e (i : Fin (T^2)) : R.delta j b (w i) (y i) =
      (a:ℝ)^j * (R.mean (j+b) (y i) - R.mean j (w i)) :=
    ite_eq_left (show R.key j (y i) = R.key j (w i) from congrFun eq i)
  have d : (R.system h j hj w hw).D y =
      (a:ℝ)^j * ((∑ i, R.mean (j+b) (y i)) - ∑ i, R.mean j (w i)) / (T:ℝ) := by
    change (∑ i, R.delta j b (w i) (y i) / (T:ℝ)) = _
    simp only [e, ← sum_div, ← mul_sum, sum_sub_distrib]
  rw [d, disp, disp, ← add_div, mul_div_cancel₀ _ pos.ne', div_eq_iff pos.ne',
    Nat.cast_pow, pow_add]
  ring

theorem weighted_potential (h : Ready a b s v) (r : ℝ) (j : ℕ) (hj : j+b ≤ n)
    (w : W) (hw : 0 < R.weight j w) :
    let S := R.system h j hj w hw
    ∑ y, R.conds j w y * R.potential b r (j+b) y =
      Decay.factor S.prob S.D (T:ℝ) (R.disp b r j w) := by
  dsimp only
  unfold Decay.factor
  apply sum_congr rfl
  intro y _
  change R.conds j w y * _ = R.conds j w y * _
  by_cases e : R.keys j y = R.keys j w
  · rw [potential, R.evolves h r j hj w hw y e, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  · have z := R.on_fiber j w y
    rw [ite_eq_right e] at z
    rw [(mul_eq_zero.mp z).resolve_left hw.ne', zero_mul, zero_mul]

#print axioms potential_agree
#print axioms floor_value
#print axioms evolves
#print axioms weighted_potential
end PrefixTree.Tree
