import CodeSplit

/-!
# Prefix-code budget for a family of heavy lengths

A single-digit fallback costs half the budget over all a digits.
For admissible longer lengths, the total price at length l is a
geometrically decreasing ratio of thresholds. Its tail fits into the
remaining half simultaneously for every finite maximum length.
-/

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells

variable {a : ℕ} (ha : 2 ≤ a) (σ : Measure Point) [IsProbabilityMeasure σ]

def fee (a : ℕ) : ℝ := Real.log (2 * (a : ℝ))

include ha in
theorem fee_base : log (a : ℝ) ≤ fee a := by
  have hp : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  exact log_le_log hp (by linarith)

include ha in
theorem fee_pos : 0 < fee a := (log_positive ha).trans_le (fee_base ha)

def ticket (t u : ℝ) (l : ℕ) (x : Point) : ℝ :=
  if l = 1 then exp (-fee a) else threshold a u l / threshold a t l * atomMass ha σ l x

omit [IsProbabilityMeasure σ] in
theorem ticket_one (t u : ℝ) (x : Point) : ticket ha σ t u 1 x = exp (-fee a) :=
  ite_eq_left rfl

omit [IsProbabilityMeasure σ] in
theorem ticket_nn (t u : ℝ) (l : ℕ) (x : Point) : 0 ≤ ticket ha σ t u l x := by
  unfold ticket
  split
  · exact (exp_pos _).le
  · exact mul_nonneg (div_nonneg (exp_pos _).le (exp_pos _).le) ENNReal.toReal_nonneg

omit [IsProbabilityMeasure σ] in
theorem ticket_local (t u : ℝ) (l : ℕ) : LocalAt ha l (ticket ha σ t u l) := by
  intro x y h
  unfold ticket atomMass
  rw [h]

omit [IsProbabilityMeasure σ] in
theorem ticket_heavy (t u : ℝ) {l : ℕ} (hl : 2 ≤ l) {x : Point} (hx : x ∈ event ha σ t l) :
    threshold a u l ≤ ticket ha σ t u l x := by
  rw [ticket, ite_eq_right (by omega : l ≠ 1)]
  have ht : 0 < threshold a t l := exp_pos _
  calc
    _ = threshold a u l / threshold a t l * threshold a t l :=
      (div_mul_cancel₀ _ ht.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (div_nonneg (exp_pos _).le ht.le)

omit [IsProbabilityMeasure σ] in
theorem price_one (t u : ℝ) : price ha 1 (ticket ha σ t u 1) = 1 / 2 := by
  have hp : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [price, ticket_one, sum_const, card_univ, Fintype.card_fin, pow_one,
    nsmul_eq_mul, fee, exp_neg, exp_log (mul_pos two_pos hp), ← div_eq_mul_inv]
  rw [← mul_div_mul_right (1 : ℝ) 2 hp.ne', one_mul]

theorem price_long (t u : ℝ) {l : ℕ} (hl : 2 ≤ l) :
    price ha l (ticket ha σ t u l) = threshold a u l / threshold a t l := by
  simp only [price, ticket, ite_eq_right (by omega : l ≠ 1), ← mul_sum]
  exact congrArg (fun z => threshold a u l / threshold a t l * z)
    (price_mass ha σ l) |>.trans (mul_one _)

include ha in
theorem budget_tail {t u : ℝ} (h : t < u) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ L : ℕ, ∑ l ∈ Finset.Icc b L, threshold a u l / threshold a t l ≤
      (1 / 2 : ℝ) := by
  let q := exp (-((u-t) * log (a : ℝ)))
  let R (l : ℕ) := threshold a u l / threshold a t l
  have hq : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (sub_pos.mpr h) (log_positive ha))))
  have step (l : ℕ) : R (l+1) = R l * q := by
    unfold R threshold q
    rw [← exp_sub, ← exp_sub, ← exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have lim : Tendsto R atTop (𝓝 0) := threshold_ratio ha h
  obtain ⟨b, hb, hsmall⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_order.mp lim).2 ((1 / 2 : ℝ) * (1 - q)) (mul_pos (by norm_num) hq))).exists
  refine ⟨b, hb, fun L => ?_⟩
  by_cases hL : b ≤ L
  · have eq : Finset.Icc b L = Finset.Ico b (L+1) := by
      ext l
      rw [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [eq]
    have tel := sum_Ico_sub R (hL.trans (Nat.le_succ L))
    simp only [step, sum_sub_distrib, ← sum_mul] at tel
    have hn : 0 < R L * q :=
      mul_pos (div_pos (exp_pos _) (exp_pos _)) (exp_pos _)
    change ∑ l ∈ Finset.Ico b (L+1), R l ≤ (1 / 2 : ℝ)
    apply le_of_mul_le_mul_right _ hq
    linarith only [tel, hn, hsmall]
  · rw [Finset.Icc_eq_empty hL, sum_empty]
    norm_num

theorem budget {t u : ℝ} (h : t < u) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ L : ℕ,
      (∑ l ∈ insert 1 (Finset.Icc b L), price ha l (ticket ha σ t u l)) ≤ 1 := by
  obtain ⟨b, hb, ht⟩ := budget_tail ha h
  refine ⟨b, hb, fun L => ?_⟩
  have h1 : 1 ∉ Finset.Icc b L := fun h1 => by have := (Finset.mem_Icc.mp h1).1; omega
  rw [sum_insert h1, price_one]
  have eq : ∑ l ∈ Finset.Icc b L, price ha l (ticket ha σ t u l) =
      ∑ l ∈ Finset.Icc b L, threshold a u l / threshold a t l :=
    sum_congr rfl (fun _ hl => price_long ha σ t u (hb.trans (Finset.mem_Icc.mp hl).1))
  rw [eq]
  linarith [ht L]

#print axioms fee_pos
#print axioms fee_base
#print axioms ticket_one
#print axioms ticket_nn
#print axioms ticket_local
#print axioms ticket_heavy
#print axioms price_one
#print axioms price_long
#print axioms budget_tail
#print axioms budget

end HeavyCells
