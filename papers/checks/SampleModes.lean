import SmoothedSieve

/-! Reduced numerators for one nontrivial Fourier mode and for the
product of two such modes with distinct prime denominators. -/
open Finset FourierHit FourierBlocks
noncomputable section
namespace SampleModes

structure Valid {m : ℕ} (T : Fin m → Target) (X : ℝ) : Prop where
  large : 1 ≤ X
  prime : ∀ j, Nat.Prime (T j).q
  bound : ∀ j, ((T j).q : ℝ) ≤ 2 * X
  inj : Function.Injective (fun j => (T j).q)
  root : ∀ j, (T j).ζ = FourierHit.root (T j).q

theorem mode_lt {R : Target} (a : ↥R.modes) : a.val < R.q :=
  mem_range.mp (mem_erase.mp a.property).2

theorem mode_coprime {R : Target} (h : Nat.Prime R.q) (a : ↥R.modes) :
    Nat.Coprime R.q a.val :=
  h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero (mem_erase.mp a.property).1) (mode_lt a))

def numerator (p q a b : ℕ) := (a*q + b*p) % (p*q)

theorem left_mod (p q a b : ℕ) : numerator p q a b % p = a*q % p := by
  rw [numerator, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.add_mul_mod_self_right]

theorem right_mod (p q a b : ℕ) : numerator p q a b % q = b*p % q := by
  rw [numerator, Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.add_comm, Nat.add_mul_mod_self_right]

theorem reduce {p q a b : ℕ} (d : Nat.Coprime p q)
    (u : Nat.Coprime p a) (v : Nat.Coprime q b) :
    Nat.Coprime (p*q) (numerator p q a b) := by
  apply Nat.Coprime.mul_left
  · change Nat.gcd p _ = 1
    rw [Nat.gcd_rec, left_mod, ← Nat.gcd_rec]
    exact u.mul_right d
  · change Nat.gcd q _ = 1
    rw [Nat.gcd_rec, right_mod, ← Nat.gcd_rec]
    exact v.mul_right d.symm

theorem same_modes {R S : Target} (d : Nat.Coprime R.q S.q)
    (x y : ↥R.modes × ↥S.modes)
    (h : numerator R.q S.q x.1.val x.2.val = numerator R.q S.q y.1.val y.2.val) :
    x = y := by
  apply Prod.ext
  · apply Subtype.ext
    have e : x.1.val * S.q ≡ y.1.val * S.q [MOD R.q] := by
      rw [Nat.ModEq, ← left_mod _ _ _ x.2.val, ← left_mod _ _ y.1.val y.2.val, h]
    exact (Nat.ModEq.cancel_right_of_coprime d e).eq_of_lt_of_lt (mode_lt _) (mode_lt _)
  · apply Subtype.ext
    have e : x.2.val * R.q ≡ y.2.val * R.q [MOD S.q] := by
      rw [Nat.ModEq, ← right_mod _ _ x.1.val _, ← right_mod _ _ y.1.val y.2.val, h]
    exact (Nat.ModEq.cancel_right_of_coprime d.symm e).eq_of_lt_of_lt (mode_lt _) (mode_lt _)

#print axioms reduce
#print axioms same_modes
end SampleModes
