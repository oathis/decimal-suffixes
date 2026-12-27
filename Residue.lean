import Defs

namespace LTP

/-- Normalize by the place value to make the next step depend only on the residue and digit. -/
theorem norm_next (m s d : Nat) :
    norm (m+1) (s+10^m*d) = next (norm m s) d := by
  have cancel : (10^m * inv^m) % q = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod, show 10 * inv % q = 1 by decide, Nat.one_pow]
    decide
  have shift : (10^m * inv^m * d) % q = d % q := by
    rw [Nat.mul_mod, cancel, Nat.one_mul, Nat.mod_mod]
  unfold norm next
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul, Nat.mul_right_comm (10^m) d (inv^m)]
  rw [Nat.mul_mod _ inv q, Nat.add_mod, shift, ← Nat.add_mod,
    Nat.mul_mod (s * inv^m % q + d) inv q, Nat.mod_add_mod]

theorem norm_lt (m s : Nat) : norm m s < q :=
  Nat.mod_lt _ (by decide : 0 < q)

/-- Relate the Boolean test in the count to the usual divisor criterion. -/
theorem prime_iff (s : Nat) :
    isPrime s = true ↔ 2 ≤ s ∧ ∀ d : Nat, d ∣ s → d = 1 ∨ d = s := by
  simp [isPrime]
  intro hs
  constructor
  · intro h d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) hs) hd) with hlt | heq
    · exact .inl ((h d hlt).resolve_right (fun hn => hn hd))
    · exact .inr heq
  · intro h d hd
    by_cases hds : d ∣ s
    · exact .inl ((h d hds).resolve_right (Nat.ne_of_lt hd))
    · exact .inr hds

theorem prime_unit (m s : Nat) (hp : isPrime s = true) (hl : 23 < s) :
    unit (norm m s) = true := by
  have small (t : Nat) (ht : 0 < t) (hle : t ≤ 23) : Nat.Coprime s t := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hat
    have halt := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_dvd ht hat) hle) hl
    exact ((prime_iff s).mp hp |>.2 a ha).resolve_right (Nat.ne_of_lt halt)
  have hs : Nat.Coprime s q := by
    change Nat.Coprime s (3 * 7 * 11 * 13 * 17 * 19 * 23)
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact small _ (by decide) (by decide)
  have hi : Nat.Coprime inv q := by decide
  unfold unit norm
  rw [beq_iff_eq, ← Nat.gcd_rec, Nat.gcd_comm]
  exact (hs.mul_left (hi.pow_left m)).gcd_eq_one

end LTP
