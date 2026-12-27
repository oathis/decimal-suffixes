import Counting
import Residue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace LTP

/-- The number of exactly n-digit integers whose every nonempty decimal suffix
    is prime. Taking a remainder permits leading zeroes in a suffix. -/
noncomputable def decimalCount (n : Nat) : Nat := by
  classical
  exact ((Finset.range (10^n)).filter (fun x =>
    10^(n-1) ≤ x ∧ ∀ j : Nat, 1 ≤ j → j ≤ n → Nat.Prime (x % 10^j))).card

theorem isPrime_iff_natPrime (s : Nat) : isPrime s = true ↔ Nat.Prime s :=
  (prime_iff s).trans Nat.prime_def.symm

theorem good_iff_suffix_primes (n x : Nat) (hx : x < 10^n) :
    good n x = true ↔ ∀ j : Nat, 1 ≤ j → j ≤ n → Nat.Prime (x % 10^j) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro _ j hj hj'
      omega
    · intro _
      rfl
  | succ n ih =>
    rw [good, Bool.and_eq_true, isPrime_iff_natPrime,
      ih _ (Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 10))), and_comm]
    constructor
    · intro h j hj hj'
      by_cases he : j = n+1
      · rw [he, Nat.mod_eq_of_lt hx]
        exact h.1
      · have hle : j ≤ n := by omega
        have hlow := h.2 j hj hle
        rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 hle)] at hlow
        exact hlow
    · intro h
      constructor
      · have htop := h (n+1) (by omega) (Nat.le_refl _)
        rw [Nat.mod_eq_of_lt hx] at htop
        exact htop
      · intro j hj hj'
        rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 hj')]
        exact h j hj (by omega)

theorem total_eq_sum (n : Nat) (f : Nat → Nat) :
    total n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Finset.sum_range_succ, ih]

theorem decimalCount_eq_P (n : Nat) : decimalCount n = P n := by
  classical
  unfold decimalCount P
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, total_eq_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [good_iff_suffix_primes n x (Finset.mem_range.mp hx)]

theorem scaled_ratio (n : Nat) :
    (45397 / 10000 : Rat)^n * 10000^n = 45397^n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ,
      Rat.mul_assoc, ← Rat.mul_assoc (45397 / 10000 : Rat),
      Rat.mul_comm (45397 / 10000 : Rat) (10000^n), Rat.mul_assoc ((10000 : Rat)^n),
      show (45397 / 10000 : Rat) * 10000 = 45397 by decide +kernel, ← Rat.mul_assoc, ih]

theorem rational_bound_of_scaled (a n : Nat) (h : a * 10000^n ≤ 4 * 45397^n) :
    (a : Rat) ≤ 4 * (45397 / 10000 : Rat)^n := by
  apply Rat.le_of_mul_le_mul_right (c := (10000 : Rat)^n) _ (Rat.pow_pos (by decide))
  rw [Rat.mul_assoc 4, scaled_ratio]
  have hh := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow] at hh
  exact hh

end LTP
