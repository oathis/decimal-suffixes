import DecimalTransfer
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The actual decimal count via Mathlib
The identification with the prime-suffix predicate is adapted from
Jaesik Kim, decimal-suffixes v1.0.0 (MathBridge, MIT).
-/

namespace DecimalTransfer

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


/-- One finite row-sum certificate suffices for each specified rational base. -/
theorem count_from_certificate {G : Sieve} {a b t : Nat}
    (hb : 0 < b) (hab : b < a) (cert : G.Block a b t) :
    ∃ D : Nat, ∀ n : Nat, decimalCount n * b^n ≤ D * a^n := by
  simpa only [decimalCount_eq_P] using G.count_bound hb hab cert

/-- This is conditional: FiniteTests is the outstanding analytic input.
    In particular the theorem does not assert a numerical cutoff for base 4. -/
theorem prime_suffix_bound (tests : Sieve.FiniteTests) :
    ∀ b : Nat, 0 < b → ∃ D : Nat, ∀ n : Nat,
      decimalCount n * b^n ≤ D * (b+1)^n := by
  simpa only [decimalCount_eq_P] using Sieve.subexponential_of_tests tests

/-- A small unconditional sanity check and its negative control. -/
def three : Sieve := ⟨3, 1, by decide, by decide⟩

theorem test_three : three.Block 7 1 1 := by
  refine ⟨by decide, ?_⟩
  intro x hx
  change x < 3 at hx
  have cases3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases cases3 with h|h|h <;> subst x <;> decide

theorem six_fails_for_this_block : ¬ three.Block 6 1 1 := by
  intro h
  exact (by decide : ¬ three.paths 1 1 * 1^1 ≤ 6^1) (h.2 1 (by decide))

theorem sample_bound : ∃ D : Nat, ∀ n : Nat, decimalCount n ≤ D * 7^n := by
  simpa only [Nat.one_pow, Nat.mul_one] using
    count_from_certificate (by decide : 0 < 1) (by decide : 1 < 7) test_three

#print axioms decimalCount_eq_P
#print axioms count_from_certificate
#print axioms prime_suffix_bound
#print axioms test_three
#print axioms six_fails_for_this_block
#print axioms sample_bound

end DecimalTransfer
