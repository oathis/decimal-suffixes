import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Relative decreases above a fixed baseline

The products telescope exactly. The finite comparison of an absolute
drop with the sum of the relative drops proves the divergence criterion
without taking logarithms of any individual factor.
-/
open Finset Filter
open scoped Topology
noncomputable section
namespace RelativeDecrease

variable (r : ℕ → ℝ) (anti : Antitone r) (gt : ∀ i, 1 < r i)

def δ (i : ℕ) := (r i - r (i+1)) / (r i - 1)

include anti gt in
theorem bounds (i : ℕ) : 0 ≤ δ r i ∧ δ r i < 1 := by
  have hi := sub_pos.mpr (gt i)
  exact ⟨div_nonneg (sub_nonneg.mpr (anti (Nat.le_succ _))) hi.le,
    (div_lt_one hi).mpr (sub_lt_sub_left (gt (i+1)) _)⟩

include gt in
theorem factor (i : ℕ) : 1 - δ r i = (r (i+1) - 1) / (r i - 1) := by
  rw [δ, sub_div' (sub_pos.mpr (gt i)).ne']
  ring

include gt in
theorem telescope_from (m n : ℕ) :
    ∏ i ∈ range n, (1 - δ r (m+i)) = (r (m+n) - 1) / (r m - 1) := by
  induction n with
  | zero => simp [div_self (sub_pos.mpr (gt m)).ne']
  | succ n ih =>
    rw [prod_range_succ, ih, factor r gt, ← Nat.add_assoc]
    have hn := (sub_pos.mpr (gt (m+n))).ne'
    have hm := (sub_pos.mpr (gt m)).ne'
    field_simp

include gt in
theorem telescope (n : ℕ) :
    ∏ i ∈ range n, (1 - δ r i) = (r n - 1) / (r 0 - 1) := by
  simpa only [Nat.zero_add] using telescope_from r gt 0 n

include gt in
theorem product_limit (lim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∏ i ∈ range n, (1 - δ r i)) atTop (𝓝 0) := by
  simp only [telescope r gt]
  simpa using (lim.sub_const 1).div_const (r 0 - 1)

include anti gt in
theorem compare_tail (m n : ℕ) :
    let S := ∑ i ∈ range n, δ r (m+i)
    S * (r (m+n) - 1) ≤ r m - r (m+n) ∧
    r m - r (m+n) ≤ S * (r m - 1) := by
  dsimp only
  have e : (∑ i ∈ range n, δ r (m+i) * (r (m+i)-1)) = r m - r (m+n) := by
    simp only [δ, div_mul_cancel₀ _ (sub_pos.mpr (gt _)).ne']
    have h := sum_range_sub (fun i => r (m+i)) n
    simp only [Nat.add_zero, ← Nat.add_assoc, sum_sub_distrib] at h
    rw [sum_sub_distrib]
    linarith only [h]
  rw [← e, sum_mul, sum_mul]
  constructor
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (sub_le_sub (anti (Nat.add_le_add_left (mem_range.mp hi).le m)) (le_refl _)) (bounds r anti gt _).1
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sub_le_sub (anti (Nat.le_add_right m i)) (le_refl _)) (bounds r anti gt _).1

include anti gt in
theorem not_summable (lim : Tendsto r atTop (𝓝 1)) : ¬ Summable (δ r) := by
  intro hs
  have sums := hs.tendsto_sum_tsum_nat
  obtain ⟨m, hm⟩ := (sums.eventually_const_lt
    (sub_lt_self (∑' i, δ r i) (by norm_num : (0:ℝ) < 1))).exists
  have t : Tendsto (fun n : ℕ => m+n) atTop atTop := by
    simpa only [Nat.add_comm m] using tendsto_add_atTop_nat m
  have e : r m - 1 ≤ ((∑' i, δ r i) - ∑ i ∈ range m, δ r i) * (r m - 1) := by
    apply le_of_tendsto_of_tendsto' ((lim.comp t).const_sub (r m))
      (((sums.comp t).sub_const (∑ i ∈ range m, δ r i)).mul_const (r m - 1))
    intro n
    simp only [Function.comp_apply, sum_range_add, add_sub_cancel_left]
    exact (compare_tail r anti gt m n).2
  exact (mul_lt_of_lt_one_left (sub_pos.mpr (gt m)) (by linarith only [hm])).not_ge e

include anti gt in
theorem limit_iff : Tendsto r atTop (𝓝 1) ↔ ¬ Summable (δ r) := by
  refine ⟨not_summable r anti gt, fun h => ?_⟩
  have hb : BddBelow (Set.range r) := ⟨1, by rintro _ ⟨i,rfl⟩; exact (gt i).le⟩
  have hl : 1 ≤ ⨅ i, r i := le_ciInf fun i => (gt i).le
  rcases hl.eq_or_lt with e|e
  · rw [e]
    exact tendsto_atTop_ciInf anti hb
  exfalso
  apply h
  refine summable_of_sum_range_le (c := (r 0 - 1) / ((⨅ i, r i) - 1))
    (fun i => (bounds r anti gt i).1) fun n => ?_
  rw [le_div_iff₀ (sub_pos.mpr e)]
  have c := (compare_tail r anti gt 0 n).1
  simp only [Nat.zero_add] at c
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (ciInf_le hb n) (le_refl _))
    (sum_nonneg fun _ _ => (bounds r anti gt _).1)) (c.trans (sub_le_sub_left (gt n).le _))

include anti gt in
theorem sums_diverge (lim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∑ i ∈ range n, δ r i) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => (bounds r anti gt i).1)).mp (not_summable r anti gt lim)

#print axioms bounds
#print axioms telescope_from
#print axioms telescope
#print axioms product_limit
#print axioms compare_tail
#print axioms not_summable
#print axioms limit_iff
#print axioms sums_diverge
end RelativeDecrease
