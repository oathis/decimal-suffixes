import SharedWindows
import ActualPrimes

/-! A legal decimal path gives one surviving offset for every subwindow,
including both endpoints of the window. -/

open DecimalTransfer DecimalAudit VisitBounds Finset
noncomputable section
namespace PathSource

def accepts (G : Sieve) : ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, x, _ => G.unit x = true
  | n+1, x, d => G.unit x = true ∧ accepts G n (G.next x (d 0)) (fun j => d (j+1))

variable {G : Sieve} {n x p : ℕ} {d : ℕ → ℕ}

private theorem first_unit (h : accepts G n x d) : G.unit x = true := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

private theorem split_first (d : ℕ → ℕ) (i : ℕ) :
    block d 0 (i+1) = d 0 + 10 * block (fun j => d (j+1)) 0 i := by
  induction i with
  | zero => simp [block]
  | succ i ih =>
    rw [block, ih]
    conv_rhs => rw [block]
    simp only [Nat.zero_add, pow_succ']
    ring

private theorem through_step (hp : Nat.Prime p) (hq : p ∣ G.q) (u z : ℕ)
    (h : p ∣ x + (u + 10*z)) : p ∣ G.next x u + z := by
  have hi : (10 * G.inv) % p = 1 := by
    rw [← Nat.mod_mod_of_dvd _ hq, G.inverse, Nat.mod_eq_of_lt hp.one_lt]
  have he : ((x + (u + 10*z)) * G.inv) % p = (G.next x u + z) % p := by
    rw [show (x + (u + 10*z)) * G.inv =
        (x+u)*G.inv + (10*G.inv)*z by ring, Nat.add_mod, Nat.mul_mod (10*G.inv), hi,
        Nat.one_mul, Sieve.next, Nat.add_mod ((x+u)*G.inv % G.q), Nat.mod_mod_of_dvd _ hq, Nat.mod_mod]
  exact Nat.dvd_of_mod_eq_zero (he.symm.trans (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)))

theorem avoid (h : accepts G n x d) (hp : Nat.Prime p) (hq : p ∣ G.q) :
    ∀ i ≤ n, ¬ p ∣ x + block d 0 i := by
  intro i
  induction i generalizing n x d with
  | zero =>
    intro _ hd
    rw [block, Nat.add_zero] at hd
    have hu := first_unit h
    rw [Sieve.unit, beq_iff_eq, Nat.gcd_eq_one_iff] at hu
    exact hp.ne_one (hu p hd hq)
  | succ i ih =>
    intro hi hd
    cases n with
    | zero => omega
    | succ n =>
      rw [split_first] at hd
      exact ih h.2 (Nat.le_of_succ_le_succ hi) (through_step hp hq _ _ hd)

theorem survives (h : accepts G n x d) {w : ℕ} (hw : w ≤ n)
    (hp : Nat.Prime p) (hq : p ∣ G.q) :
    (SharedWindows.survivors d w p).Nonempty := by
  let z : Fin p := ⟨(p - x % p) % p, Nat.mod_lt _ hp.pos⟩
  have hz : z ∈ DecimalVisits.pool (label d p hp.pos) (w+1) := by
    rw [DecimalVisits.mem_pool_iff]
    intro i hi he
    have e : (p - x % p) % p = block d 0 i % p := congrArg Fin.val he
    apply avoid h hp hq i (by omega)
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← e, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.mod_lt x hp.pos).le,
      Nat.mod_self]
  rw [SharedWindows.survivors, dite_eq_left hp.pos]
  exact ⟨_, mem_map.mpr ⟨z,List.mem_toFinset.mpr hz,rfl⟩⟩

theorem window_survives (h : accepts G n x d) (t w : ℕ) (hw : t+w ≤ n)
    (hp : Nat.Prime p) (hq : p ∣ G.q) :
    (SharedWindows.survivors (fun j => d (t+j)) w p).Nonempty := by
  induction t generalizing n x d with
  | zero => simpa only [zero_add] using survives h (w := w) (by omega) hp hq
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := ih h.2 (by omega)
      simpa only [Nat.succ_add] using e

#print axioms avoid
#print axioms survives
#print axioms window_survives
end PathSource
