import Mathlib.Data.Nat.Prime.Basic
import Visits
import Residues
import SieveConclusion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two visit budgets on actual decimal digit strings

The prefix residue labels the excluded offset up to a fixed sign change,
which preserves all equalities, pool sizes and first-hit times. Each time
slot w ends at w+lag+1. The nonzero test is at digit w+lag.
-/
open Filter Finset DecimalVisits DecimalAudit SieveConclusion
open scoped Topology
noncomputable section
namespace VisitBounds

/-- The finite harmonic budget used in the terminal average. -/
theorem harmonic (p n : ℕ) (hn : 0 < n) :
    (H p n : ℝ) ≤ (p : ℝ) * (1 + Real.log n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [H, weight]
    have hn' : 0 < n := Nat.pos_of_ne_zero h
    have a : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    have b : (0 : ℝ) < ↑(n+1 : ℕ) := Nat.cast_pos.mpr hn
    have step := Real.one_sub_inv_le_log_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne', inv_div] at step
    have t : 1 - (n : ℝ) / (↑(n+1 : ℕ) : ℝ) = 1 / (↑(n+1 : ℕ) : ℝ) := by
      rw [eq_div_iff b.ne', sub_mul, div_mul_cancel₀ _ b.ne', one_mul, Nat.cast_add,
          Nat.cast_one, add_sub_cancel_left]
    rw [t] at step
    rw [H, Rat.cast_add, weight, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have u := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α := ℝ) p)
    rw [← mul_div_assoc, mul_one] at u
    linarith [ih hn']

theorem sum_cast (f : ℕ → ℚ) (w n : ℕ) :
    ∑ i ∈ range n, (f (w+i) : ℝ) = (sumFrom f w n : ℝ) := by
  induction n with
  | zero => simp [sumFrom]
  | succ n ih => rw [sum_range_succ, sumFrom, Rat.cast_add, ih]

def label (D : ℕ → ℕ) (p : ℕ) (hp : 0 < p) (w : ℕ) : Fin p :=
  ⟨block D 0 w % p, Nat.mod_lt _ hp⟩

def allowed (D : ℕ → ℕ) (R lag p : ℕ) (hp : 0 < p) (w : ℕ) : Bool :=
  decide (0 < D (w+lag) ∧ R ≤ m (label D p hp) w)

def fresh (D : ℕ → ℕ) (R lag w p : ℕ) : ℝ :=
  if hp : 0 < p then (charge (label D p hp) (allowed D R lag p hp) lag w : ℝ)
  else 0

def old (D : ℕ → ℕ) (R lag w p : ℕ) : ℝ :=
  if hp : 0 < p then
    let x := label D p hp
    let t := w+lag+1
    if allowed D R lag p hp w ∧ x t ∈ pool x (w+1) ∧ x t ∉ pool x t
    then (p : ℝ) / m x w else 0
  else 0

structure Scale where
  X : ℕ
  R : ℕ
  lag : ℕ
  start : ℕ
  n : ℕ
  ps : Finset ℕ
  hX : 1 < X
  hR : 0 < R
  hn : 0 < n
  hN : 0 < ps.card
  prime : ∀ p ∈ ps, Nat.Prime p
  cop : ∀ p ∈ ps, Nat.Coprime p 10
  low : ∀ p ∈ ps, X ≤ p
  high : ∀ p ∈ ps, p ≤ 2*X

namespace Scale
variable (S : Scale)

def budget : ℝ := 2 * (S.X : ℝ) * (1 + Real.log (2 * S.X))

theorem fresh_one (D : ℕ → ℕ) {p : ℕ} (hp : p ∈ S.ps) :
    ∑ i ∈ range S.n, fresh D S.R S.lag (S.start+i) p ≤ S.budget := by
  have pos := (S.prime p hp).pos
  have po : (0 : ℝ) < p := Nat.cast_pos.mpr pos
  have le : (p : ℝ) ≤ 2 * S.X := by exact_mod_cast S.high p hp
  simp only [fresh, dite_eq_left pos]
  rw [sum_cast]
  refine (Rat.cast_le.mpr (first_visit_bound _ _ _ _ _)).trans ?_
  exact (harmonic p p pos).trans (mul_le_mul le
    (add_le_add_right (Real.log_le_log po le) _)
    (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (po.le.trans le))

theorem fresh_average (D : ℕ → ℕ) :
    (∑ i ∈ range S.n, (∑ p ∈ S.ps, fresh D S.R S.lag (S.start+i) p) / S.ps.card)
        / S.n ≤ S.budget / S.n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have h := sum_le_sum (fun p hp => S.fresh_one D hp)
  rw [sum_const, nsmul_eq_mul, mul_comm] at h
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (Nat.cast_pos.mpr S.hN)).mpr h

end Scale

theorem cop_prod {p : ℕ} (l : List ℕ) (h : ∀ q ∈ l, Nat.Coprime p q) :
    Nat.Coprime p l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (ih (fun r hr => h r (by simp [hr])))

theorem prime_sep (l : List ℕ) (h : l.Nodup) (prime : ∀ p ∈ l, Nat.Prime p) :
    separate l := by
  induction l with
  | nil => exact True.intro
  | cons p l ih =>
    obtain ⟨out, distinct⟩ := List.nodup_cons.mp h
    have other := fun q (hq : q ∈ l) => prime q (List.mem_cons_of_mem p hq)
    refine ⟨cop_prod l ?_, ih distinct other⟩
    intro q hq
    apply (Nat.coprime_primes (prime p (by simp)) (other q hq)).mpr
    exact fun he => out (he.symm ▸ hq)

namespace Scale
variable (S : Scale) (D : ℕ → ℕ)

def Hit (w i p : ℕ) : Prop :=
  block D 0 (w+S.lag+1) % p = block D 0 (w+1+i) % p

instance (w i p : ℕ) : Decidable (S.Hit D w i p) := by unfold Hit; infer_instance

/-- Coarser than L log 10 / log X, but enough for polynomially sparse
scales. If at least 4L primes collide then 2^(4L) < 10^L. -/
theorem hits (digits : ∀ i, D i < 10)
    {w i : ℕ} (last : 0 < D (w+S.lag)) (hi : i ∈ range S.lag) :
    (S.ps.filter (S.Hit D w i)).card ≤ 4 * (S.lag+1) := by
  let l := (S.ps.filter (S.Hit D w i)).toList
  have useP (p) (h : p ∈ l) : p ∈ S.ps ∧ S.Hit D w i p :=
    mem_filter.mp (mem_toList.mp h)
  have sep := prime_sep l (nodup_toList _) (fun p h => S.prime p (useP p h).1)
  have iL := mem_range.mp hi
  have cap := DecimalAudit.repeat_bound D digits (w+1+i) (S.lag-1-i) S.X
    (by rw [show w+1+i+(S.lag-1-i) = w+S.lag by omega]; exact last)
    l sep (fun p h => S.low p (useP p h).1) (fun p h => S.cop p (useP p h).1)
    (by
      intro p h
      rw [show w+1+i+(S.lag-1-i+1) = w+S.lag+1 by omega]
      exact (useP p h).2)
  have small : S.X ^ l.length < S.X ^ (4 * (S.lag+1)) := by
    apply lt_of_lt_of_le cap
    rw [pow_mul]
    have base : 10 ≤ S.X ^ 4 := (by decide : 10 ≤ (2:ℕ)^4).trans (Nat.pow_le_pow_left S.hX _)
    exact (Nat.pow_le_pow_right (by decide : 0 < 10) (show S.lag-1-i+1 ≤ S.lag+1 by omega)).trans
      (Nat.pow_le_pow_left base _)
  have len := (Nat.pow_le_pow_iff_right S.hX).mp small.le
  simpa only [l, length_toList] using len

def price : ℝ := 2 * (S.X : ℝ) / S.R

theorem price_nn : 0 ≤ S.price :=
  div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem old_point (w : ℕ) {p : ℕ} (hp : p ∈ S.ps) :
    old D S.R S.lag w p ≤
      ∑ i ∈ range S.lag, if S.Hit D w i p then S.price else 0 := by
  have pos := (S.prime p hp).pos
  let x := label D p pos
  let t := w + S.lag + 1
  let terms := fun i => if S.Hit D w i p then S.price else 0
  have nn (i) (_ : i ∈ range S.lag) : 0 ≤ terms i := by
    unfold terms
    split
    · exact S.price_nn
    · exact le_refl _
  change _ ≤ ∑ i ∈ range S.lag, terms i
  simp only [old, dite_eq_left pos]
  split
  · next h =>
      obtain ⟨gate, survived, repeatHit⟩ := h
      have rg : S.R ≤ m x w := (of_decide_eq_true gate : 0 < D (w+S.lag) ∧ S.R ≤ m x w).2
      have bounds : (p : ℝ) / m x w ≤ S.price := by
        apply le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg p) (Nat.cast_pos.mpr S.hR)
          (Nat.cast_le.mpr rg))
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast S.high p hp
      have before : ∃ u, u < t ∧ x t = x u := by
        apply Classical.byContradiction
        intro none
        exact repeatHit ((mem_pool_iff x t (x t)).mpr
          (fun u hu eq => none ⟨u, hu, eq⟩))
      obtain ⟨u, hu, eq⟩ := before
      have later : w+1 ≤ u :=
        Nat.le_of_not_gt (fun h => (mem_pool_iff x (w+1) (x t)).mp survived u h eq)
      let i := u - (w+1)
      have ih : i ∈ range S.lag := mem_range.mpr (by unfold i; unfold t at hu; omega)
      have hit : S.Hit D w i p := by
        unfold Hit
        rw [show w+1+i = u by unfold i; omega]
        exact congrArg Fin.val eq
      apply bounds.trans
      have hsingle := single_le_sum nn ih
      exact (show S.price = terms i by simp [terms, hit]).le.trans hsingle
  · exact sum_nonneg nn

theorem old_nonzero (w : ℕ) (last : ¬0 < D (w+S.lag)) (p : ℕ) :
    old D S.R S.lag w p = 0 := by simp [old, allowed, last]

def tailBound : ℝ := (S.lag : ℝ) * ((4 * ((S.lag : ℝ) + 1)) * S.price) / S.ps.card

theorem old_bound (digits : ∀ i, D i < 10) (w : ℕ) :
    (∑ p ∈ S.ps, old D S.R S.lag w p) / S.ps.card ≤ S.tailBound := by
  unfold tailBound
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases last : 0 < D (w+S.lag)
  · have comparison := sum_le_sum (fun _ hp => S.old_point D w hp)
    apply comparison.trans
    rw [sum_comm]
    have side (i) (hi : i ∈ range S.lag) :
        ∑ p ∈ S.ps, (if S.Hit D w i p then S.price else 0) ≤
          4 * ((S.lag : ℝ)+1) * S.price := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ S.price_nn
      exact_mod_cast S.hits D digits last hi
    have h := sum_le_sum side
    rw [sum_const, nsmul_eq_mul, card_range] at h
    exact h
  · simp only [S.old_nonzero D w last, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) S.price_nn)
end Scale

#print axioms Scale.hits
#print axioms Scale.old_point
#print axioms Scale.old_bound

#print axioms harmonic
#print axioms Scale.fresh_average
end VisitBounds
