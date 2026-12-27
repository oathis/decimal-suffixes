import ShiftSpace
import Mathlib.NumberTheory.SumPrimeReciprocals

open ActualDigits EntropyScales DecimalTransfer Filter
noncomputable section
namespace PathSource

/-! Exhaust a marked family of primes by nested finite sieves. A fixed
factor 3 keeps the initial modulus greater than one even when the first
several integers are unmarked. -/

private def modulus (M : Marking) : ℕ → ℕ
  | 0 => 3
  | n+1 => modulus M n * (if M.A n then n else 1)

private theorem modulus_ok (M : Marking) (n : ℕ) :
    1 < modulus M n ∧ Nat.Coprime (modulus M n) 10 := by
  induction n with
  | zero => rw [modulus]; decide
  | succ n ih =>
    rw [modulus]
    split
    next h =>
      obtain ⟨hp,hc⟩ := M.prime n h
      exact ⟨ih.1.trans_le (Nat.le_mul_of_pos_right _ hp.pos), ih.2.mul_left hc⟩
    next => rwa [mul_one]

private theorem modulus_dvd (M : Marking) (i j : ℕ) (h : i ≤ j) :
    modulus M i ∣ modulus M j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [modulus]
    exact ih.trans (Nat.dvd_mul_right _ _)

theorem exists_family (M : Marking) :
    ∃ G : ℕ → DecimalTransfer.Sieve,
      (∀ i j, i ≤ j → (G i).q ∣ (G j).q) ∧
      ∀ p, M.A p = true → ∀ᶠ n in Filter.atTop, p ∣ (G n).q := by
  have ex (n : ℕ) : ∃ x : ℕ, 10 * x % modulus M n = 1 := by
    obtain ⟨h,c⟩ := modulus_ok M n
    obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime c.symm h
    exact ⟨x,hx⟩
  choose inv hinv using ex
  refine ⟨fun n => ⟨modulus M n,inv n,(modulus_ok M n).1,hinv n⟩, modulus_dvd M, ?_⟩
  intro p hp
  filter_upwards [eventually_ge_atTop (p+1)] with n hn
  apply Nat.dvd_trans _ (modulus_dvd M (p+1) n hn)
  rw [modulus, ite_eq_left hp]
  exact Nat.dvd_mul_left _ _

/-- The prime reciprocal sum remains divergent upon omitting the two
prime divisors of the base. -/
theorem all_primes :
    ∃ M : Marking, ∀ p, M.A p = true ↔ Nat.Prime p ∧ Nat.Coprime p 10 := by
  let A : ℕ → Bool := fun p => decide (Nat.Prime p ∧ Nat.Coprime p 10)
  have spec (p : ℕ) : A p = true ↔ Nat.Prime p ∧ Nat.Coprime p 10 := decide_eq_true_iff
  refine ⟨⟨A, fun p => (spec p).mp, ?_⟩, spec⟩
  intro B
  by_contra! h
  let f := fun p : ℕ => if A p then 1 / (p:ℝ) else 0
  have nn (p : ℕ) : 0 ≤ f p := by
    unfold f
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  have hs : Summable f := summable_of_sum_range_le nn h
  apply not_summable_one_div_on_primes
  apply hs.congr_atTop
  filter_upwards [eventually_gt_atTop 10] with p hp
  by_cases e : Nat.Prime p
  · have c := e.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    rw [Set.indicator_of_mem (show p ∈ {n | Nat.Prime n} from e)]
    exact ite_eq_left ((spec p).mpr ⟨e,c⟩)
  · rw [Set.indicator_of_notMem (show p ∉ {n | Nat.Prime n} from e)]
    exact ite_eq_right (fun k => e ((spec p).mp k).1)

#print axioms exists_family
#print axioms all_primes
end PathSource
