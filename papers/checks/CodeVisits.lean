import CodeBudget
import CodeTree
import MissMeasure

/-! At length n we can spend one heavy ticket and continue on the tail.
At a missed position we pay for one unrestricted digit. The final L
positions are covered by the uniform distribution. -/

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {a : ℕ} (ha : 2 ≤ a)

variable (σ : Measure Point) [IsProbabilityMeasure σ] {t u : ℝ}

def targetWeight (a : ℕ) (u : ℝ) (B : Set Point) (L n : ℕ) (x : Point) :=
  exp (-(u * ((n:ℝ) * log a) + fee a * (miss a B n x + L)))

include ha in
theorem target_last (hu : 0 < u) (B : Set Point) (L : ℕ) (n : ℕ) (hn : n ≤ L) (x : Point) :
    targetWeight a u B L n x ≤ threshold a 1 n := by
  rw [targetWeight, threshold, exp_le_exp, neg_le_neg_iff, one_mul, mul_comm (n:ℝ)]
  have h : (n:ℝ) ≤ miss a B n x + L := le_add_of_nonneg_of_le (miss_nonneg a B n x)
    (Nat.cast_le.mpr hn)
  exact le_add_of_nonneg_of_le (mul_nonneg hu.le (mul_nonneg (log_positive ha).le
    (Nat.cast_nonneg n))) (mul_le_mul (fee_base ha) h (Nat.cast_nonneg _) (fee_pos ha).le)

theorem target_split (B : Set Point) (L n l : ℕ) (hl : l ≤ n) (x : Point) :
    targetWeight a u B L n x =
      exp (-(u * ((l:ℝ) * log a) + fee a * miss a B l x)) *
        targetWeight a u B L (n-l) ((times a)^[l] x) := by
  have e := miss_add a B l (n-l) x
  rw [Nat.add_sub_of_le hl] at e
  rw [targetWeight, targetWeight, e, ← exp_add, Nat.cast_sub hl]
  congr 1
  ring

def uncovered (t : ℝ) (b L : ℕ) := (⋃ l ∈ Icc b L, event ha σ t l)ᶜ

omit [IsProbabilityMeasure σ] in
theorem target_step (hu : 0 < u) (t : ℝ) (b L : ℕ) (hb : 2 ≤ b)
    (n : ℕ) (hn : L < n) (x : Point) :
    ∃ l ∈ insert 1 (Icc b L), targetWeight a u (uncovered ha σ t b L) L n x ≤
      ticket ha σ t u l x *
        targetWeight a u (uncovered ha σ t b L) L (n-l) ((times a)^[l] x) := by
  let B := uncovered ha σ t b L
  by_cases hx : x ∈ B
  · refine ⟨1,mem_insert_self _ _,?_⟩
    rw [target_split B L n 1 (by omega), miss_one a B x hx, ticket_one]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [exp_le_exp, Nat.cast_one, one_mul, mul_one]
    linarith [mul_pos hu (log_positive ha)]
  · have e : x ∈ ⋃ l ∈ Icc b L, event ha σ t l := not_not.mp hx
    obtain ⟨l,hl,hx⟩ := Set.mem_iUnion₂.mp e
    obtain ⟨lo,hi⟩ := mem_Icc.mp hl
    refine ⟨l, mem_insert_of_mem hl, ?_⟩
    rw [target_split B L n l (hi.trans hn.le)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply le_trans _ (ticket_heavy ha σ t u (hb.trans lo) hx)
    rw [threshold, exp_le_exp, neg_le_neg_iff]
    exact le_add_of_nonneg_right (mul_nonneg (fee_pos ha).le (miss_nonneg a B l x))

theorem visit_code (hu : 0 < u) (h : t < u) :
    ∃ b : ℕ, ∀ L n : ℕ,
      ∃ F : Point → ℝ, LocalAt ha n F ∧ (∀ x, 0 ≤ F x) ∧ price ha n F ≤ 1 ∧
        ∀ x, targetWeight a u (uncovered ha σ t b L) L n x ≤ F x := by
  obtain ⟨b,hb,pr⟩ := budget ha σ h
  refine ⟨b, fun L n => code_tree ha (insert 1 (Icc b L)) L (ticket ha σ t u) _ ?_
    (ticket_nn ha σ t u) (ticket_local ha σ t u) (pr L) (target_last ha hu _ L)
    (target_step ha σ hu t b L hb) n⟩
  intro l hl
  simp only [mem_insert, mem_Icc] at hl
  omega

#print axioms target_last
#print axioms target_split
#print axioms target_step
#print axioms visit_code
end HeavyCells
