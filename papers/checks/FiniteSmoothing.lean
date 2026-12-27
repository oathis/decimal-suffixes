import PrefixPotential
import SmoothAnalytic
import SmoothOffsetFibers
import TrimmedLaw

/-!
# Smoothing on finite prefix trees, before and after trimming

Every local and multi-step estimate for the point event is derived here.
The only hypothesis about the retained words in the normalized statement
is positivity of their mass. Their definition uses the actual variances.
-/
open Finset Real Smoothing
open scoped Classical
noncomputable section
namespace PrefixTree.Tree
set_option maxHeartbeats 1400000
variable {X : Type} [Fintype X] {a n b : ℕ} {s v : ℝ} (R : Tree X a n)
local notation "T" => (a^b : ℕ)
local notation "W" => (Fin (T^2) → X)

theorem local_bound (h : Ready a b s v) (r : ℝ) (j : ℕ) (hj : j+b ≤ n)
    (w : W) :
    (∑ y with R.keys j y = R.keys j w, R.joint y * R.potential b r (j+b) y) ≤
      (∑ y with R.keys j y = R.keys j w, R.joint y) *
        (SmoothOffsets.factor (gain s) toll (log a) b (R.bad v j w) * R.potential b r j w) := by
  rw [R.condition j w (R.potential b r (j+b)), R.total_fiber]
  rcases (R.weight_nn j w).eq_or_lt with e|hw
  · rw [← e, zero_mul, zero_mul]
  apply mul_le_mul_of_nonneg_left _ hw.le
  rw [R.weighted_potential h r j hj w hw]
  exact estimate h X (R.system h j hj w hw) (R.bad v j w)
    (R.system_variance h j hj w hw) (R.disp b r j w)

def process (h : Ready a b s v) (size : 3*b ≤ n) (r : ℝ) : SmoothOffsets.Data W where
  n := n
  b := b
  hb := h.pos
  size := size
  g := gain s
  d := toll
  L := log a
  g_nn := gain_nn h.target
  d_nn := by unfold toll; norm_num
  L_pos := log_base h.base
  p := R.joint
  p_nn := R.joint_nn
  p_one := R.joint_total _
  Q := R.potential b r
  Q_nn := fun _ _ => (exp_pos _).le
  Q_le := fun _ _ => exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  bad := R.bad v
  same j x y := R.keys j x = R.keys j y
  predictable i j hij x y hxy := R.predictable v i j hij x y (congrFun hxy)
  step j hj := SmoothOffsets.weighted_support (R.keys j) R.joint (R.potential b r j)
    (R.potential b r (j+b)) (R.bad v j) (SmoothOffsets.factor (gain s) toll (log a) b)
    (fun _ => exp_pos _) (fun x y e => R.predictable v j j le_rfl x y (congrFun e))
    (R.potential_agree r j) R.joint_nn (R.local_bound h r j hj)

theorem raw_bound (h : Ready a b s v) (size : 3*b ≤ n) (r : ℝ) :
    (∑ w : W with (∑ i, R.Y (w i)) = r ∧ ∀ i, w i ∈ R.keep v (eps s), R.joint w)
      ≤ (b:ℝ) * exp ((T:ℝ) - rate s * ((n:ℝ) - 2*b) * log a) := by
  let E := univ.filter (fun w : W => (∑ i, R.Y (w i)) = r ∧ ∀ i, w i ∈ R.keep v (eps s))
  have ep : 0 ≤ eps s := (div_pos (room h.gap) (by norm_num : (0:ℝ) < 3)).le
  have pos : 0 < T := (by decide : 0 < 2).trans_le h.large
  exact (R.process h size r).bound E (B := T) ep (h.target.trans (rate_gt h.gap)).le
    (fun w hw => R.few v (eps s) (pow_pos pos 2) w (mem_filter.mp hw).2.2)
    (fun w hw j hj => R.floor_value h r j hj w (mem_filter.mp hw).2.1)

theorem trimmed_bound (h : Ready a b s v) (size : 3*b ≤ n) (r : ℝ)
    (p : 0 < R.retained (R.keep v (eps s))) :
    (∑ w : W with (∑ i, R.Y (w i)) = r, R.trimJoint (R.keep v (eps s)) w)
      ≤ (b:ℝ) * exp ((T:ℝ) - rate s * ((n:ℝ) - 2*b) * log a) /
        (R.retained (R.keep v (eps s)))^(T^2) := by
  rw [R.trim_event]
  exact div_le_div_of_nonneg_right (R.raw_bound h size r) (pow_pos p _).le

#print axioms local_bound
#print axioms process
#print axioms raw_bound
#print axioms trimmed_bound
end PrefixTree.Tree
