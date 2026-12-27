import VisitScales

/-!
# Literal block lengths and survival thresholds imply the visit estimates

The selected index function and its density guarantee come from Section 3.
This file takes the digit and averaging identities from the experiment.
There are no asymptotic growth premises for the chosen time or prime scales.
-/
open Filter Real SieveConclusion
open scoped Topology
noncomputable section
namespace VisitBounds
namespace Dyadic

def blockLength (k X : ℕ) : ℕ :=
  2*k*(⌈2*Real.log X / Real.log 10⌉₊+⌈4*Real.log X / Real.log 10⌉₊)

theorem slots_cast {j : ℕ} (hj : 0 < j) :
    (↑(2^j/2 + 1 : ℕ) : ℝ) = (2:ℝ)^j/2 + 1 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ, mul_div_cancel_right₀ _ two_ne_zero]

theorem length_le {C : ℝ} (hC : 0 < C) (k : ℕ) :
    ∀ᶠ j in atTop, blockLength k (X C j) ≤ 12*k*j := by
  have strict : Real.log 2 < Real.log 10 :=
    Real.log_lt_log zero_lt_two (by norm_num)
  filter_upwards [(lograte hC).eventually_lt_const strict, eventually_gt_atTop (0:ℕ)]
    with j h hj
  have l := (div_lt_iff₀ (Nat.cast_pos.mpr hj)).mp h
  have bound (t : ℕ) : ⌈(t : ℝ) * Real.log (X C j) / Real.log 10⌉₊ ≤ t*j := by
    rw [Nat.ceil_le, Nat.cast_mul, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<10)),
      mul_assoc, mul_comm (j:ℝ)]
    exact mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _)
  have two := bound 2
  have four := bound 4
  rw [Nat.cast_ofNat] at two four
  exact (Nat.mul_le_mul_left (2*k) (Nat.add_le_add two four)).trans
    (le_of_eq (show 2*k*(2*j+4*j) = 12*k*j by ring))

end Dyadic

/-- The prescribed tables and their exact indexing. The density input
in integer form is the selection condition N/X ≥ 1/j². -/
structure Arrangement (D : Experiments ℝ) where
  f : ℕ → ℕ
  strict : StrictMono f
  late : ∀ i, i < f i
  k : ℕ
  frames : ∀ i, Frame (D.atScale i)
  x : ∀ i, (frames i).scale.X = Dyadic.X D.params.C (f i)
  slots : ∀ i, (frames i).scale.n = 2^(f i)/2 + 1
  length : ∀ i, (frames i).scale.lag+1 = Dyadic.blockLength k (frames i).scale.X
  threshold : ∀ i, (frames i).scale.R = Dyadic.threshold D.params.C (4*D.params.c) (f i)
  dense : ∀ i, (frames i).scale.X ≤ (f i)^2 * (frames i).scale.ps.card

namespace Arrangement
variable {D : Experiments ℝ} (H : Arrangement D)

def toData : Data D where
  frames := H.frames
  grow := by
    apply ((Dyadic.X_top D.params.CPos).comp H.strict.tendsto_atTop).congr'
    exact Eventually.of_forall (fun i => congrArg Nat.cast (H.x i).symm)
  mesh := by
    apply ((Dyadic.mesh D.params.CPos).comp H.strict.tendsto_atTop).congr'
    apply Eventually.of_forall
    intro i
    have hi : 0 < H.f i := (Nat.zero_le i).trans_lt (H.late i)
    simp only [Function.comp_apply, Scale.spacing, H.slots, Dyadic.slots_cast hi, H.x]
  K := 12*H.k
  sparse := by
    have beta : 0 < 4*D.params.c := mul_pos (by norm_num) D.params.cPos
    have a := H.strict.tendsto_atTop.eventually (Dyadic.threshold_large D.params.CPos beta)
    have b := H.strict.tendsto_atTop.eventually (Dyadic.length_le D.params.CPos H.k)
    filter_upwards [a, b] with i hi hj
    refine ⟨H.f i, H.late i, ?_, H.dense i, ?_⟩
    · rw [H.length, H.x]
      exact hj
    · rw [H.threshold]
      exact hi

include H in
theorem first : D.FirstVisits := H.toData.first

include H in
theorem repeated : D.Repetitions := H.toData.repeated

#print axioms Dyadic.slots_cast
#print axioms Dyadic.length_le
#print axioms toData
#print axioms first
#print axioms repeated

end Arrangement
end VisitBounds
