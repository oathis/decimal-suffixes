import GeneratorPredict
import CellBlocks
import ApproxCells

/-!
# Finite measurable partitions cannot have higher rate than the digits

Choose a digit length m for predicting a single observation. An (n+m)-cell
then predicts n observations, without any independence assumption.
Compare to long multiples of each fixed cell length l and let the
prediction cost per letter tend to zero.
-/
open MeasureTheory CircleDigits CircleRefinement HeavyCells CylinderSpace Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Generator
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {a b : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
  (inv : MeasurePreserving (times a) ν ν)

theorem choose_cost (hb : 0 < b) {u : ℝ} (hu : 0 < u) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      -Real.log (1-δ) + ε * Real.log ((b:ℝ)/δ) ≤ u := by
  let δ := 1 - Real.exp (-(u/2))
  have hd : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have ht : δ < 1 := sub_lt_self _ (Real.exp_pos _)
  have hl : 0 < Real.log ((b:ℝ)/δ) :=
    Real.log_pos ((one_lt_div hd).mpr (ht.trans_le (Nat.one_le_cast.mpr hb)))
  refine ⟨δ,(u/2)/Real.log ((b:ℝ)/δ),hd,ht,by positivity,?_⟩
  rw [div_mul_cancel₀ _ hl.ne', show 1-δ = _ from sub_sub_cancel _ _, Real.log_exp]
  linarith

include inv in
theorem finite_cost (hb : 0 < b) (g : Point → Fin b) (hg : Measurable g) {u : ℝ} (hu : 0 < u) :
    ∃ m, ∀ n : ℕ, 0 < n → (n:ℝ)*(partitionRate ν (times a) g-u) ≤
      circleH ha ν (n+m) * Real.log a := by
  obtain ⟨δ,ε,hd,ht,he,price⟩ := choose_cost hb hu
  obtain ⟨m,d,good⟩ := predict ha hb ν g hg ε he
  refine ⟨m, fun n hn => ?_⟩
  have h := predict_entropy ν (names (times a) g n) (names_meas _ _ inv.measurable hg n)
    (cell ha (n+m)) (meas_cell ha _) (part ha d n) hd ht he.le hb
    (error ha ν inv g hg d good n)
  rw [cell_entropy] at h
  linarith only [h, mul_le_mul_of_nonneg_left price (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
    partition_lower ν (times a) g n hn]

include inv in
theorem bound_cost (v : ℝ) (m : ℕ) (cost : ∀ n : ℕ, 0 < n →
    (n:ℝ)*v ≤ circleH ha ν (n+m) * Real.log a) :
    v ≤ circleRate ha ν * Real.log a := by
  have lp := Real.log_pos (Nat.one_lt_cast.mpr ha : (1:ℝ)<a)
  apply (div_le_iff₀ lp).mp
  apply (lower_rate (circle_nonneg ha ν)).mpr
  intro i
  unfold CylinderSpace.slope
  let l := i+1
  have hl : 0 < l := Nat.succ_pos _
  rw [div_le_div_iff₀ lp (Nat.cast_pos.mpr hl)]
  by_contra! h
  have gap : 0 < v * (l:ℝ) - circleH ha ν l * Real.log a := sub_pos.mpr h
  obtain ⟨t,ht⟩ := exists_nat_gt (max (m:ℝ) ((m:ℝ)*v/(v*l-circleH ha ν l * Real.log a)))
  obtain ⟨great,price⟩ := max_lt_iff.mp ht
  have big : m < t := Nat.cast_lt.mp great
  have tp : 0 < t := (Nat.zero_le m).trans_lt big
  have near : m < t*l := big.trans_le (Nat.le_mul_of_pos_right _ hl)
  have hc := cost (t*l-m) (by omega)
  rw [Nat.sub_add_cancel near.le,Nat.cast_sub near.le,Nat.cast_mul] at hc
  have mul' := mul_le_mul_of_nonneg_right (multiple ha ν inv l t tp) lp.le
  linarith only [(div_lt_iff₀ gap).mp price,hc,mul']

include inv in
theorem upper : KS ν (times a) ≤ ENNReal.ofReal (circleRate ha ν * Real.log a) := by
  unfold KS
  refine iSup_le fun b => iSup_le fun hb => iSup_le fun g => iSup_le fun hg => ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  let u := (partitionRate ν (times a) g - circleRate ha ν * Real.log a)/2
  have hu : 0 < u := half_pos (sub_pos.mpr h)
  obtain ⟨m,cost⟩ := finite_cost ha ν inv hb g hg hu
  have last := bound_cost ha ν inv _ m cost
  unfold u at last
  linarith only [last,h]

#print axioms choose_cost
#print axioms finite_cost
#print axioms bound_cost
#print axioms upper
end Generator
