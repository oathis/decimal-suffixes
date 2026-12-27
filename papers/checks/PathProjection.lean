import DecimalTransfer

/-!
# Projection of decimal paths to a divisor modulus

If G.q divides F.q, reducing a path for F modulo G.q preserves every digit
and every unit test. The two chosen inverses need not be equal as natural
numbers. We prove compatibility directly from their defining equations.
The path counts include the initial and final tests, as in DecimalTransfer.
-/

namespace DecimalTransfer.Sieve

variable {G F : Sieve}

/-- Both choices are inverses modulo the divisor. Multiplication by the
other inverse in each defining equation proves their congruence. -/
theorem inverse_project (divides : G.q ∣ F.q) : F.inv % G.q = G.inv % G.q := by
  have fine : 10 * F.inv % G.q = 1 := by
    rw [← Nat.mod_mod_of_dvd _ divides, F.inverse, Nat.mod_eq_of_lt G.large]
  have cancel (i : Nat) (hi : 10 * i % G.q = 1) (x : Nat) :
      10 * i * x % G.q = x % G.q := by
    rw [← Nat.mod_mul_mod (10*i) x G.q, hi, Nat.one_mul]
  rw [← cancel G.inv G.inverse F.inv, Nat.mul_right_comm, cancel F.inv fine]

theorem next_project (divides : G.q ∣ F.q) (x d : Nat) :
    F.next x d % G.q = G.next x d := by
  unfold next
  rw [Nat.mod_mod_of_dvd _ divides, ← Nat.mul_mod_mod (x+d) F.inv G.q,
    inverse_project divides, Nat.mul_mod_mod]

theorem unit_project (divides : G.q ∣ F.q) {x : Nat} (ok : F.unit x = true) :
    G.unit x = true := by
  unfold unit at ok ⊢
  rw [beq_iff_eq, Nat.gcd_eq_one_iff] at ok ⊢
  exact fun c hcx hcg => ok c hcx (Nat.dvd_trans hcg divides)

/-- For arbitrary representatives, every admissible fine path contributes
to the coarse path count with the same starting integer and digit sequence. -/
theorem paths_project (divides : G.q ∣ F.q) (n x : Nat) :
    F.paths n x ≤ G.paths n x := by
  induction n generalizing x with
  | zero =>
    by_cases ok : F.unit x = true
    · rw [paths, paths, ite_eq_left ok, ite_eq_left (unit_project divides ok)]
      exact Nat.le_refl _
    · rw [F.paths_nonunit _ x ok]
      exact Nat.zero_le _
  | succ n ih =>
    by_cases ok : F.unit x = true
    · rw [paths, paths, ite_eq_left ok, ite_eq_left (unit_project divides ok)]
      apply total_le
      intro d _
      have h := ih (F.next x d)
      rw [← G.paths_mod n (F.next x d), next_project divides] at h
      exact h
    · rw [F.paths_nonunit _ x ok]
      exact Nat.zero_le _

/-- A certificate at a divisor modulus works at every multiple admitting
a sieve, without changing the length or either rational-base parameter. -/
theorem block_project {a b t : Nat} (divides : G.q ∣ F.q) (cert : G.Block a b t) :
    F.Block a b t := by
  refine ⟨cert.1, ?_⟩
  intro x _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (paths_project divides t x)) (G.block_all cert x)

/-- The digit 9 keeps the state 1 fixed. This is a claim about the sieve
graph alone and does not assert that the corresponding integers are prime. -/
theorem paths_one (G : Sieve) (n : Nat) : 1 ≤ G.paths n 1 := by
  have ok : G.unit 1 = true := by simp [unit, Nat.gcd_one_left]
  have loop : G.next 1 9 = 1 := G.inverse
  induction n with
  | zero =>
    rw [paths, ite_eq_left ok]
    exact Nat.le_refl _
  | succ n ih =>
    rw [paths, ite_eq_left ok]
    change 1 ≤ total 9 (fun d => G.paths n (G.next 1 d)) + G.paths n (G.next 1 9)
    rw [loop]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

#print axioms inverse_project
#print axioms paths_project
#print axioms block_project
#print axioms paths_one

end DecimalTransfer.Sieve
