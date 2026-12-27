import Std

/-!
# Exact first-visit bound for a single modulus

At time `t`, exactly one initial residue `x t` would reach zero. This input
sequence can be arbitrary. For decimal digits it is the negative of the
width-`t` prefix value modulo `p`, with the first digit least significant.
Time zero is tested too. The argument needs neither randomness nor primality.

The lag here is the number of steps from the history to just BEFORE the
terminal test. For draft 2 take lag = L - 1, where L is the new block length.
A Boolean gate can drop arbitrary terms, including those disallowed by the
threshold on survivors or by a final zero digit. We use exact rationals.
-/
namespace DecimalVisits

def weight (p n : Nat) : Rat := (p : Rat) / (n : Rat)

theorem weight_nonneg (p n : Nat) : 0 ≤ weight p n := by
  have h := Rat.divInt_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg n)
  rw [Rat.divInt_eq_div, Rat.intCast_natCast, Rat.intCast_natCast] at h
  exact h

theorem weight_antitone (p : Nat) {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    weight p b ≤ weight p a := by
  have h1 := Rat.natCast_pos.mpr ha
  have h2 := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le ha hab)
  apply Rat.le_of_mul_le_mul_right _ h1
  have h := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr hab) (weight_nonneg p b)
  unfold weight at *
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h2)] at h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h1)]
  exact h

/-- H p n is p times the nth harmonic number. -/
def H (p : Nat) : Nat → Rat
  | 0 => 0
  | n + 1 => H p n + weight p (n + 1)

theorem H_mono (p : Nat) {a b : Nat} (hab : a ≤ b) : H p a ≤ H p b := by
  induction hab with
  | refl => exact Rat.le_refl
  | @step b _ ih =>
    apply Rat.le_trans ih
    rw [H]
    have h := (Rat.add_le_add_left (c := H p b)).mpr (weight_nonneg p (b + 1))
    rw [Rat.add_zero] at h
    exact h

variable {p : Nat} (x : Nat → Fin p)

/-- Initial residues surviving the tests at times 0,...,n-1. -/
def pool : Nat → List (Fin p)
  | 0 => List.finRange p
  | n + 1 => (pool n).erase (x n)

theorem pool_nodup (n : Nat) : (pool x n).Nodup := by
  induction n with
  | zero => exact List.nodup_finRange p
  | succ n ih => exact List.Nodup.erase (x n) ih

theorem mem_pool_iff (n : Nat) (z : Fin p) :
    z ∈ pool x n ↔ ∀ u, u < n → z ≠ x u := by
  induction n with
  | zero => simp [pool, List.mem_finRange]
  | succ n ih =>
    rw [pool, (pool_nodup x n).mem_erase_iff, ih]
    constructor
    · intro h u hu
      by_cases he : u = n
      · exact he ▸ h.1
      · exact h.2 u (by omega)
    · intro h
      exact ⟨h n (by omega), fun u hu => h u (by omega)⟩

/-- m(t) includes the test at t itself. -/
def m (t : Nat) : Nat := (pool x (t + 1)).length

theorem m_antitone {a b : Nat} (hab : a ≤ b) : m x b ≤ m x a := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    have h : m x (b + 1) ≤ m x b := by
      unfold m
      rw [pool]
      exact List.length_erase_le
    exact Nat.le_trans h ih

theorem first_drop (t : Nat) (h : x (t + 1) ∈ pool x (t + 1)) :
    m x (t + 1) + 1 = m x t := by
  have hp := List.length_pos_of_mem h
  unfold m
  rw [pool, List.length_erase_of_mem h]
  omega

variable (gate : Nat → Bool) (lag : Nat)

/-- Only selected first visits contribute. The denominator is measured at w. -/
def charge (w : Nat) : Rat :=
  if gate w = true ∧ x (w + lag + 1) ∈ pool x (w + lag + 1)
  then weight p (m x w) else 0

theorem charge_step (w : Nat) :
    charge x gate lag w + H p (m x (w + lag + 1)) ≤ H p (m x (w + lag)) := by
  unfold charge
  split
  · next h =>
      have hd := first_drop x (w + lag) h.2
      have he : m x (w + lag + 1) + 1 ≤ m x w :=
        Nat.le_trans (Nat.le_of_eq hd) (m_antitone x (by omega))
      rw [← hd, H, Rat.add_comm]
      exact Rat.add_le_add_left.mpr (weight_antitone p (by omega) he)
  · rw [Rat.zero_add]
    exact H_mono p (m_antitone x (by omega))

def sumFrom (f : Nat → Rat) (a : Nat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumFrom f a n + f (a + n)

theorem telescope (a n : Nat) :
    sumFrom (charge x gate lag) a n + H p (m x (a + n + lag)) ≤
      H p (m x (a + lag)) := by
  induction n with
  | zero => rw [sumFrom, Rat.zero_add, Nat.add_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [sumFrom, Rat.add_assoc, show a + (n + 1) + lag = a + n + lag + 1 by omega]
    exact Rat.le_trans (Rat.add_le_add_left.mpr (charge_step x gate lag (a + n))) ih

/-- The sum over histories a,...,a+n-1 is at most p(1+1/2+...+1/p). -/
theorem first_visit_bound (a n : Nat) :
    sumFrom (charge x gate lag) a n ≤ H p p := by
  have hn : 0 ≤ H p (m x (a + n + lag)) := H_mono p (Nat.zero_le _)
  have hm : m x (a + lag) ≤ p := by
    apply Nat.le_trans (m_antitone x (Nat.zero_le _))
    unfold m
    rw [pool, pool, List.length_erase]
    simp
  have h := (Rat.add_le_add_left (c := sumFrom (charge x gate lag) a n)).mpr hn
  rw [Rat.add_zero] at h
  exact Rat.le_trans h (Rat.le_trans (telescope x gate lag a n) (H_mono p hm))

#print axioms DecimalVisits.mem_pool_iff
#print axioms DecimalVisits.first_drop
#print axioms DecimalVisits.telescope
#print axioms DecimalVisits.first_visit_bound

end DecimalVisits
