import CodeSplit

/-!
# A variable-length code with a bounded remainder

Each possible initial piece has weights on its cells, with combined
weight at most one. Summing over all decodings gives a distribution
of total mass at most one. The target may depend on the entire point.
Only the resulting majorant has to be constant on depth-n cells.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {a : ℕ} (ha : 2 ≤ a)


theorem uniform_price (n : ℕ) : price ha n (fun _ => threshold a 1 n) = 1 := by
  have ap : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [price, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    threshold, one_mul, exp_neg, exp_natCast_mul, exp_log ap]
  exact mul_inv_cancel₀ (pow_pos ap n).ne'

theorem code_tree (S : Finset ℕ) (L : ℕ) (T D : ℕ → Point → ℝ)
    (sizes : ∀ l ∈ S, 0 < l ∧ l ≤ L+1)
    (nt : ∀ l x, 0 ≤ T l x)
    (ltc : ∀ l, LocalAt ha l (T l))
    (cost : (∑ l ∈ S, price ha l (T l)) ≤ 1)
    (last : ∀ n ≤ L, ∀ x, D n x ≤ threshold a 1 n)
    (step : ∀ n, L < n → ∀ x, ∃ l ∈ S, D n x ≤ T l x * D (n-l) ((times a)^[l] x))
    (n : ℕ) :
    ∃ F : Point → ℝ, LocalAt ha n F ∧ (∀ x, 0 ≤ F x) ∧ price ha n F ≤ 1 ∧
      ∀ x, D n x ≤ F x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ L
    · exact ⟨_, fun _ _ _ => rfl, fun _ => (exp_pos _).le, (uniform_price ha n).le, last n h⟩
    have hl (l) (hs : l ∈ S) : l ≤ n := (sizes l hs).2.trans (by omega)
    have P (l : ℕ) : ∃ G : Point → ℝ, l ∈ S →
        LocalAt ha (n-l) G ∧ (∀ x, 0 ≤ G x) ∧ price ha (n-l) G ≤ 1 ∧ ∀ x, D (n-l) x ≤ G x := by
      by_cases hs : l ∈ S
      · obtain ⟨G,hG⟩ := ih (n-l) (Nat.sub_lt (by omega) (sizes l hs).1)
        exact ⟨G,fun _ => hG⟩
      · exact ⟨fun _ => 0, fun hm => (hs hm).elim⟩
    choose G hG using P
    let R (l : ℕ) (x : Point) := T l x * G l ((times a)^[l] x)
    have pos (x : Point) (l) (hs : l ∈ S) : 0 ≤ R l x :=
      mul_nonneg (nt l x) ((hG l hs).2.1 _)
    refine ⟨fun x => ∑ l ∈ S, R l x, ?_, fun x => sum_nonneg (pos x), ?_, ?_⟩
    · intro x y he
      exact sum_congr rfl (fun l hs => split_local ha (hl l hs) (ltc l) (hG l hs).1 x y he)
    · unfold price
      rw [sum_comm]
      refine le_trans (sum_le_sum ?_) cost
      intro l hs
      change price ha n (R l) ≤ _
      rw [show price ha n (R l) = _ from price_split ha (hl l hs) (ltc l) (hG l hs).1]
      exact mul_le_of_le_one_right (sum_nonneg fun _ _ => nt _ _) (hG l hs).2.2.1
    · intro x
      obtain ⟨l,hs,up⟩ := step n (by omega) x
      exact up.trans ((mul_le_mul_of_nonneg_left ((hG l hs).2.2.2 _) (nt _ _)).trans
        (single_le_sum (pos x) hs))

#print axioms uniform_price
#print axioms code_tree
end HeavyCells
