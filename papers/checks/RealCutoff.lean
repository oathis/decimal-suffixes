import RealCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! The size cutoff is strict, including at integer powers of ten.
Counting each integer by its unique positive decimal width recovers
the cumulative count exactly at those powers. -/
noncomputable section
open Real Filter Topology Finset
namespace DecimalTransfer

def qualifies (n y : ℕ) : Prop :=
  10^(n-1) ≤ y ∧ y < 10^n ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n → Nat.Prime (y % 10^j)

def below (x : ℝ) : ℕ := by
  classical
  exact ((range ⌈x⌉₊).filter fun y => ∃ n : ℕ, 0 < n ∧ qualifies n y).card

theorem below_mono : Monotone below := by
  classical
  intro x z hx
  unfold below
  apply card_le_card
  exact filter_subset_filter _ (range_mono (Nat.ceil_mono hx))

private def width_set (i : ℕ) : Finset ℕ := by
  classical
  exact (range (10^(i+1))).filter (qualifies (i+1))

private theorem width_iff (i y : ℕ) :
    y ∈ width_set i ↔ qualifies (i+1) y := by
  classical
  rw [width_set, mem_filter, mem_range]
  exact and_iff_right_of_imp (fun h => h.2.1)

private theorem width_card (i : ℕ) : (width_set i).card = decimalCount (i+1) := by
  classical
  unfold decimalCount
  apply congrArg Finset.card
  ext y
  rw [width_iff, mem_filter, mem_range, qualifies]
  exact and_left_comm

private theorem width_unique {i j y : ℕ} (hi : qualifies (i+1) y)
    (hj : qualifies (j+1) y) : i = j := by
  have sep {a b : ℕ} (u : qualifies (a+1) y) (v : qualifies (b+1) y)
      (l : a < b) : False :=
    u.2.1.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) l).trans v.1)
  exact le_antisymm (le_of_not_gt (sep hj hi)) (le_of_not_gt (sep hi hj))

theorem below_pow (n : ℕ) : below ((10:ℝ)^n) = cumulativeCount n := by
  classical
  have eq : ((range ⌈(10:ℝ)^n⌉₊).filter fun y => ∃ j : ℕ, 0 < j ∧ qualifies j y) =
      (range n).biUnion width_set := by
    rw [show (10:ℝ)^n = ↑((10:ℕ)^n) by push_cast; rfl, Nat.ceil_natCast]
    ext y
    rw [mem_filter, mem_range, mem_biUnion]
    constructor
    · rintro ⟨hy,j,hj,h⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      refine ⟨j,mem_range.mpr ?_,(width_iff j y).mpr h⟩
      exact lt_of_not_ge (fun he =>
        hy.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) he).trans h.1))
    · rintro ⟨j,hj,h⟩
      have q := (width_iff j y).mp h
      exact ⟨q.2.1.trans_le (Nat.pow_le_pow_right (by decide) (mem_range.mp hj)),
        j+1, Nat.succ_pos _, q⟩
  have dis : (↑(range n) : Set ℕ).PairwiseDisjoint width_set := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro y hy hz
    exact ne (width_unique ((width_iff i y).mp hy) ((width_iff j y).mp hz))
  rw [below, eq, card_biUnion dis, cumulativeCount]
  simp only [width_card]

private def cutoff (x : ℝ) := ⌈log x / log 10⌉₊

private theorem cut_bounds (x : ℝ) (hx : 10 ≤ x) :
    (below x ≤ cumulativeCount (cutoff x)) ∧ 0 < (cutoff x : ℝ) ∧
    (cutoff x : ℝ) / log x ≤ 2 / log 10 := by
  have p : 0 < log 10 := log_pos (by norm_num)
  have q := log_le_log (by norm_num : (0:ℝ) < 10) hx
  have r := p.trans_le q
  have ge : 1 ≤ log x / log 10 := (one_le_div p).mpr q
  have le : log x / log 10 ≤ (cutoff x : ℝ) := Nat.le_ceil _
  refine ⟨?_,zero_lt_one.trans_le (ge.trans le),?_⟩
  · rw [← below_pow]
    apply below_mono
    apply (log_le_log_iff ((by norm_num : (0:ℝ) < 10).trans_le hx) (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ p).mp le
  · apply (div_le_iff₀ r).mpr
    have ub := Nat.ceil_lt_add_one (zero_le_one.trans ge)
    unfold cutoff
    calc
      _ ≤ log x / log 10 + 1 := ub.le
      _ ≤ log x / log 10 + log x / log 10 := add_le_add le_rfl ge
      _ = 2 / log 10 * log x := by ring

theorem log_below (h : Tendsto
    (fun n : ℕ => log (1 + (cumulativeCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => log (1 + (below x : ℝ)) / log x) atTop (𝓝 0) := by
  have p : 0 < log 10 := log_pos (by norm_num)
  have hc : Tendsto cutoff atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_log_atTop.atTop_div_const p)
  have upper := (h.comp hc).mul_const (2 / log 10)
  rw [zero_mul] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_ge_atTop (10:ℝ)] with x hx
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (log_nonneg ((by norm_num : (1:ℝ) ≤ 10).trans hx))
  · filter_upwards [eventually_ge_atTop (10:ℝ)] with x hx
    have pos := log_pos ((by norm_num : (1:ℝ) < 10).trans_le hx)
    obtain ⟨le, cp, ratio⟩ := cut_bounds x hx
    have a := log_le_log (by positivity : (0:ℝ) < 1 + (below x : ℝ))
      (add_le_add le_rfl (Nat.cast_le.mpr le))
    apply (div_le_div_of_nonneg_right a pos.le).trans
    have nn : 0 ≤ log (1+(cumulativeCount (cutoff x) : ℝ)) / (cutoff x : ℝ) :=
      div_nonneg (log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))) cp.le
    have z := mul_le_mul_of_nonneg_left ratio nn
    rw [← mul_div_assoc, div_mul_cancel₀ _ cp.ne'] at z
    exact z

#print axioms below_pow
#print axioms log_below
end DecimalTransfer
