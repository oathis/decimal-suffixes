import CircleInput
import CarryCells


open CircleDigits CircleArrays CircleRefinement MeasureTheory
open Finset
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! For actual points of the half-open unit interval, passing to the sum modulo one
changes the integer prefix sum by one of at most (m+1)^2 wrap and carry pairs. -/

variable {a : ℕ} (ha : 2 ≤ a)

private theorem scale_bounds (n : ℕ) (x : Point) :
    ((cell ha n x).val : ℝ) ≤ (↑(a^n : ℕ) : ℝ) * x.val ∧
    (↑(a^n : ℕ) : ℝ) * x.val < ((cell ha n x).val : ℝ) + 1 := by
  rw [cell_floor]
  exact ⟨Nat.floor_le (mul_nonneg (power_pos ha n).le x.property.1), Nat.lt_floor_add_one _⟩

theorem carry (m n : ℕ) (x : Inputs) :
    (∑ i, (circleBlock ha m n x i).val) ∈
      CarryCells.candidates (m+1) (a^n) (cell ha n (sumAt m x)).val := by
  let s := ∑ i : Fin (m+1), (x i.val).val
  let z := ∑ i, (circleBlock ha m n x i).val
  let y := (cell ha n (sumAt m x)).val
  let N := a^n
  let w := ⌊s⌋₊
  have hs : 0 ≤ s := sum_nonneg fun i _ => (x i.val).property.1
  have hsum : (sumAt m x).val = Int.fract s := by
    unfold sumAt sumPoint s
    rw [List.map_map, Fin.sum_univ_eq_sum_range (fun i => (x i).val),
        ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    rfl
  have hw : w < m+1 := by
    rw [show w = ⌊s⌋₊ from rfl, Nat.floor_lt hs]
    exact (sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => (x i.val).property.2)).trans_eq (by simp)
  have hw' : (w : ℝ) + (sumAt m x).val = s := by
    have he : ⌊s⌋ = (w : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨Nat.floor_le hs, Nat.lt_floor_add_one _⟩
    rw [hsum, ← Int.cast_natCast, ← he, Int.floor_add_fract]
  have hl : (z:ℝ) ≤ (N:ℝ)*s := by
    unfold z s
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => (scale_bounds ha n (x i.val)).1
  have hu : (N:ℝ)*s < (z:ℝ) + ↑(m+1 : ℕ) := by
    unfold z s
    rw [Nat.cast_sum, mul_sum]
    have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (m+1)))
      (fun i _ => (scale_bounds ha n (x i.val)).2)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one] at h
    exact h
  have he : ⌊(N:ℝ)*s⌋₊ = y + N*w := by
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hs), Nat.cast_add, Nat.cast_mul]
    have hy : (y:ℝ) ≤ (N:ℝ)*(sumAt m x).val ∧
        (N:ℝ)*(sumAt m x).val < (y:ℝ)+1 := scale_bounds ha n (sumAt m x)
    rw [← hw', mul_add]
    constructor <;> linarith
  have hz : z ≤ y + N*w := by
    rw [← he]
    exact Nat.le_floor hl
  have ht : y + N*w < z + (m+1) := by
    rw [← he, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hs), Nat.cast_add]
    exact hu
  refine List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hw, ?_⟩
  refine List.mem_map.mpr ⟨y + N*w - z, List.mem_range.mpr (by omega), ?_⟩
  change y + N*w - (y + N*w - z) = z
  omega

#print axioms carry
end HeavyCells
