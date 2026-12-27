import Std

/- Lean 4.37.1. The first observed digit is the least significant.
   Finite arithmetic only. No entropy, limiting argument, or asymptotic
   distribution of primes is postulated in this module. -/
namespace DecimalAudit

def block (D : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => block D u j + 10^j * D (u+j)

theorem block_bound (D : Nat → Nat) (digits : ∀ i, D i < 10) (u n : Nat) :
    block D u n < 10^n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have hd := Nat.mul_le_mul_left (10^n) (show D (u+n) ≤ 9 by have := digits (u+n); omega)
    rw [block, Nat.pow_succ]
    omega

theorem split (D : Nat → Nat) (u n : Nat) :
    block D 0 (u+n) = block D 0 u + 10^u * block D u n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.add_succ, block, ih, block, Nat.mul_add, Nat.pow_add,
        Nat.add_assoc, Nat.mul_assoc, Nat.zero_add]

theorem cancel_mod {x y z p : Nat} (h : (x+y)%p = (x+z)%p) : y%p = z%p := by
  apply Nat.mod_eq_mod_iff.mpr
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp h
  exact ⟨a,b,by omega⟩

theorem repeat_divisor {D : Nat → Nat} {u n p : Nat} (cop : Nat.Coprime p 10)
    (hit : block D 0 (u+n) % p = block D 0 u % p) :
    p ∣ block D u n := by
  rw [split] at hit
  apply (cop.pow_right u).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mod_eq_zero
  have h := cancel_mod (x := block D 0 u) (y := 10^u * block D u n) (z := 0)
      (p := p) (by simpa using hit)
  simpa using h

/-- The head of each suffix is coprime to the product of its tail. -/
def separate : List Nat → Prop
  | [] => True
  | p::ps => Nat.Coprime p ps.prod ∧ separate ps

theorem product_dvd (ps : List Nat) (sep : separate ps) (a : Nat)
    (divs : ∀ p ∈ ps, p ∣ a) : ps.prod ∣ a := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [separate] at sep
    rw [List.prod_cons]
    exact sep.1.mul_dvd_of_dvd_of_dvd (divs p (by simp))
      (ih sep.2 (fun q hq => divs q (by simp [hq])))

theorem product_lower (ps : List Nat) (X : Nat) (large : ∀ p ∈ ps, X ≤ p) :
    X^ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm (X^ps.length)]
    exact Nat.mul_le_mul (large p (by simp)) (ih (fun q hq => large q (by simp [hq])))

/-- Every repeated prefix collision between times u and u+n+1 forces
    a divisor of the SAME short word. A nonzero last digit is essential. -/
theorem repeat_bound (D : Nat → Nat) (digits : ∀ i, D i < 10)
    (u n X : Nat) (last : 0 < D (u+n)) (ps : List Nat)
    (sep : separate ps) (large : ∀ p ∈ ps, X ≤ p)
    (cop : ∀ p ∈ ps, Nat.Coprime p 10)
    (hits : ∀ p ∈ ps, block D 0 (u+(n+1)) % p = block D 0 u % p) :
    X^ps.length < 10^(n+1) := by
  have pos : 0 < block D u (n+1) := by
    rw [block]
    have hp := Nat.mul_pos (Nat.pow_pos (n := n) (by decide : 0 < 10)) last
    omega
  have prod := product_dvd ps sep (block D u (n+1))
    (fun p hp => repeat_divisor (cop p hp) (hits p hp))
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (product_lower ps X large) (Nat.le_of_dvd pos prod))
    (block_bound D digits u (n+1))

theorem ordered_gap {u v N : Nat} (ps : List Nat) (sep : separate ps)
    (cap : N ≤ ps.prod) (bound : v < N) (le : u ≤ v)
    (eq : ∀ p ∈ ps, v % p = u % p) : u = v := by
  have dv : ps.prod ∣ v-u := by
    apply product_dvd ps sep
    intro p hp
    apply Nat.dvd_of_mod_eq_zero
    have h := cancel_mod (x := u) (y := v-u) (z := 0) (p := p) (by
      rw [Nat.add_sub_of_le le, Nat.add_zero]; exact eq p hp)
    simpa using h
  have sm : v-u < ps.prod := by omega
  have t := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.mod_eq_of_lt sm] at t
  omega

/-- Two width-n decimal gap values with the same flanking states agree.
    The endpoint choices need not be unique, even for a single gap. -/
theorem gap_unique {u v n : Nat} (ps : List Nat) (sep : separate ps)
    (cap : 10^n ≤ ps.prod) (hu : u < 10^n) (hv : v < 10^n)
    (a b : Nat → Nat)
    (lu : ∀ p ∈ ps, (a p + u) % p = (10^n * b p) % p)
    (lv : ∀ p ∈ ps, (a p + v) % p = (10^n * b p) % p) :
    u = v := by
  have same : ∀ p ∈ ps, u % p = v % p :=
    fun p hp => cancel_mod ((lu p hp).trans (lv p hp).symm)
  rcases Nat.le_total u v with h | h
  · exact ordered_gap ps sep cap hv h (fun p hp => (same p hp).symm)
  · exact (ordered_gap ps sep cap hu h same).symm

#print axioms repeat_bound
#print axioms gap_unique
end DecimalAudit
