import PartitionRate

/-! Consecutive digit cells are a stationary subadditive block system. -/
open MeasureTheory CircleDigits CircleRefinement HeavyCells CylinderSpace Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Generator
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
  (inv : MeasurePreserving (times a) ν ν)

theorem advance (x : Point) (i k : ℕ) :
    encode ha ((times a)^[i] x) k = encode ha x (k+i) := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', encode_times]
    exact (ih (k+1)).trans (congrArg _ (by omega))

omit [IsProbabilityMeasure ν] in
theorem cell_entropy (n : ℕ) :
    entropy ν (cell ha n) = circleH ha ν n * Real.log a := by
  have p : 0 < Real.log a := Real.log_pos (Nat.one_lt_cast.mpr ha)
  unfold circleH entropy
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  exact (div_mul_cancel₀ _ p.ne').symm

theorem circle_nonneg (n : ℕ) : 0 ≤ circleH ha ν n := by
  have p := entropy_nn ν (cell ha n)
  rw [cell_entropy] at p
  exact nonneg_of_mul_nonneg_left p (Real.log_pos (Nat.one_lt_cast.mpr ha))

include inv in
theorem block_sub (i n : ℕ) :
    circleH ha ν (i+n) ≤ circleH ha ν i + circleH ha ν n := by
  have sep : Separates (cell ha) ((times a)^[i]) i n :=
    fun x y => split_symbol ha i n (advance ha x i) (advance ha y i)
  obtain ⟨P, _⟩ := halves (fun l => enumerate ν (meas_cell ha l))
    _ i n (inv.iterate i).measurable (inv.iterate i).map_eq sep
  have h := P.bound ha
  rw [Table.as_sum,Table.as_sum,Table.as_sum] at h
  exact h

include inv in
theorem multiple (l t : ℕ) (ht : 0 < t) :
    circleH ha ν (t*l) ≤ (t:ℝ)*circleH ha ν l := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t = 0
    · simp [z]
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (block_sub ha ν inv (t*l) l).trans (add_le_add_left (ih (Nat.pos_of_ne_zero z)) _)

def part {b m : ℕ} (d : Fin (a^m) → Fin b) (n : ℕ) (z : Fin (a^(n+m))) (j : Fin n) : Fin b := by
  classical
  exact if h : ∃ x, cell ha (n+m) x = z then d (cell ha m ((times a)^[j.val] h.choose))
    else d ⟨0,by positivity⟩

theorem part_cell {b m : ℕ} (d : Fin (a^m) → Fin b) (n : ℕ) (x : Point) (j : Fin n) :
    part ha d n (cell ha (n+m) x) j = d (cell ha m ((times a)^[j.val] x)) := by
  have e : ∃ y, cell ha (n+m) y = cell ha (n+m) x := ⟨x,rfl⟩
  rw [part, dite_eq_left e]
  apply congrArg d
  apply (symbol_eq ha m _ _).mpr
  intro k hk
  rw [advance,advance]
  exact (symbol_eq ha (n+m) _ _).mp e.choose_spec (k+j.val) (by omega)

omit [IsProbabilityMeasure ν] in
include inv in
theorem error {b m : ℕ} (g : Point → Fin b) (hg : Measurable g)
    (d : Fin (a^m) → Fin b) {ε : ℝ}
    (e : ν.real {x | g x ≠ d (cell ha m x)} ≤ ε) (n : ℕ) (i : Fin n) :
    ν.real {x | names (times a) g n x i ≠ part ha d n (cell ha (n+m) x) i} ≤ ε := by
  simp only [part_cell,names]
  have h : MeasurableSet {x | g x ≠ d (cell ha m x)} :=
    (measurableSet_eq_fun hg ((measurable_of_finite d).comp (meas_cell ha m))).compl
  exact ((inv.iterate i.val).measureReal_preimage h.nullMeasurableSet).le.trans e

#print axioms advance
#print axioms cell_entropy
#print axioms circle_nonneg
#print axioms block_sub
#print axioms multiple
#print axioms part_cell
#print axioms error
end Generator
