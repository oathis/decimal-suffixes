import Std

/-!
# From a finite path bound to a bound for ordinary decimal integers (paper A, §9)

The modulus and inverse are parameters. A single good block length is
sufficient. The finite proof below starts at that hypothesis; it does
not establish existence of this block by entropy or spectral theory.

The digit definitions, summation lemmas and prime predicate bridge are
adapted from Jaesik Kim, decimal-suffixes v1.0.0, MIT (Defs, Counting,
Residue). A separate Mathlib bridge identifies P with the cardinality
defined using Nat.Prime. No fixed choice of test primes is used here.
-/

namespace DecimalTransfer

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def isPrime (s : Nat) : Bool :=
  decide (2 ≤ s) && (List.range s).all (fun d => d == 1 || !(decide (d ∣ s)))

def good : Nat → Nat → Bool
  | 0, _ => true
  | m+1, s => good m (s % 10^m) && isPrime s

def P (n : Nat) : Nat :=
  total (10^n) (fun x => if 10^(n-1) ≤ x ∧ good n x = true then 1 else 0)

def C (k m s : Nat) : Nat :=
  total (10^k) (fun z => if good (m+k) (s+10^m*z) then 1 else 0)

theorem total_le {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

theorem total_mul (n r : Nat) (f : Nat → Nat) :
    total n f * r = total n (fun i => f i * r) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, Nat.add_mul, ih]

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, Nat.add_zero]

private theorem total_plus (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, total, ih]; omega

private theorem total_append (n m : Nat) (f : Nat → Nat) :
    total (n+m) f = total n f + total m (fun i => f (n+i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, total, total, ih, Nat.add_assoc]

-- Block decomposition, with the low digit as the outer summation index.
private theorem total_blocks (m n : Nat) (f : Nat → Nat) :
    total (m*n) f = total m (fun d => total n (fun z => f (d+m*z))) := by
  induction n with
  | zero => simp [total, total_zero]
  | succ n ih =>
    rw [Nat.mul_succ, total_append, ih]
    simp only [total, total_plus]
    congr 1
    exact congrArg (total m) (funext fun d => congrArg f (Nat.add_comm _ _))

theorem C_zero (m s : Nat) : C 0 m s = if good m s then 1 else 0 := by
  simp [C, total]

theorem C_succ (k m s : Nat) :
    C (k+1) m s = total 10 (fun d => C k (m+1) (s+10^m*d)) := by
  unfold C
  rw [Nat.pow_succ, Nat.mul_comm (10^k) 10, total_blocks]
  refine congrArg (total 10) (funext fun d => congrArg (total (10^k)) (funext fun z => ?_))
  rw [show m+(k+1) = m+1+k by omega, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
  simp only [Nat.add_assoc]

theorem child_lt (m s d : Nat) (hs : s < 10^m) (hd : d < 10) :
    s+10^m*d < 10^(m+1) := by
  have h := Nat.mul_le_mul_left (10^m) (show d+1 ≤ 10 from hd)
  rw [Nat.mul_succ] at h
  rw [Nat.pow_succ]
  omega

theorem good_child (m s d : Nat) (hs : s < 10^m) :
    good (m+1) (s+10^m*d) = true ↔ isPrime (s+10^m*d) = true ∧ good m s = true := by
  simp [good, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, and_comm]

theorem C_bad (k m s : Nat) (hs : s < 10^m) (hb : good m s ≠ true) :
    C k m s = 0 := by
  induction k generalizing m s with
  | zero => simp [C_zero, hb]
  | succ k ih =>
    rw [C_succ]
    apply Nat.eq_zero_of_le_zero
    rw [← total_zero 10]
    apply total_le
    intro d hd
    have hbad : good (m+1) (s+10^m*d) ≠ true :=
      fun hg => hb ((good_child m s d hs).mp hg).2
    exact Nat.le_of_eq (ih _ _ (child_lt m s d hs hd) hbad)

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


structure Sieve where
  q : Nat
  inv : Nat
  large : 1 < q
  inverse : 10 * inv % q = 1

namespace Sieve

variable (G : Sieve)

def norm (m s : Nat) := (s * G.inv ^ m) % G.q
def next (x d : Nat) := ((x + d) * G.inv) % G.q
def unit (x : Nat) : Bool := Nat.gcd x G.q == 1

theorem norm_next (m s d : Nat) :
    G.norm (m+1) (s+10^m*d) = G.next (G.norm m s) d := by
  have cancel : (10^m * G.inv^m) % G.q = 1 := by
    rw [← Nat.mul_pow, Nat.pow_mod, G.inverse, Nat.one_pow]
    exact Nat.mod_eq_of_lt G.large
  have shift : (10^m * G.inv^m * d) % G.q = d % G.q := by
    rw [Nat.mul_mod, cancel, Nat.one_mul, Nat.mod_mod]
  unfold norm next
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul, Nat.mul_right_comm (10^m) d (G.inv^m)]
  rw [Nat.mul_mod _ G.inv G.q, Nat.add_mod, shift, ← Nat.add_mod,
    Nat.mul_mod (s * G.inv^m % G.q + d) G.inv G.q, Nat.mod_add_mod]

theorem prime_unit (m s : Nat) (hp : isPrime s = true) (hl : G.q < s) :
    G.unit (G.norm m s) = true := by
  have hq := G.large
  have hs : Nat.Coprime s G.q := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hat
    have halt := Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < G.q) hat) hl
    exact ((prime_iff s).mp hp |>.2 a ha).resolve_right (Nat.ne_of_lt halt)
  have hi : Nat.Coprime G.inv G.q := by
    have whole : Nat.Coprime (10 * G.inv) G.q := by
      show Nat.gcd (10 * G.inv) G.q = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, G.inverse, Nat.gcd_one_left]
    exact (Nat.coprime_mul_iff_left.mp whole).2
  unfold unit norm
  rw [beq_iff_eq, ← Nat.gcd_rec, Nat.gcd_comm]
  exact (hs.mul_left (hi.pow_left m)).gcd_eq_one

/-- Count paths from a residue, including tests at both endpoints.
    Values outside the residue range are interpreted modulo q. -/
def paths : Nat → Nat → Nat
  | 0, x => if G.unit x then 1 else 0
  | k+1, x => if G.unit x then total 10 (fun d => paths k (G.next x d)) else 0

theorem paths_nonunit (k x : Nat) (h : G.unit x ≠ true) : G.paths k x = 0 := by
  cases k <;> simp [paths, h]

/-- Once the suffix value is larger than the modulus, every subsequent
    prime suffix passes all the tests. Zero padding still advances m. -/
theorem large_suffix (k m s : Nat) (hs : s < 10^m) (hl : G.q < s) :
    C k m s ≤ G.paths k (G.norm m s) := by
  induction k generalizing m s with
  | zero =>
    rw [C_zero, paths]
    by_cases hg : good m s = true
    · cases m with
      | zero => simp at hs; omega
      | succ m =>
        have hu := G.prime_unit (m+1) s ((Bool.and_eq_true _ _ |>.mp hg).2) hl
        simp [hg, hu]
    · simp [hg]
  | succ k ih =>
    by_cases hg : good m s = true
    · have hu : G.unit (G.norm m s) = true := by
        cases m with
        | zero => simp at hs; omega
        | succ m => exact G.prime_unit _ _ ((Bool.and_eq_true _ _ |>.mp hg).2) hl
      rw [C_succ, paths, ite_eq_left hu]
      apply total_le
      intro d hd
      rw [← G.norm_next]
      exact ih (m+1) _ (child_lt m s d hs hd)
        (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _))
    · rw [C_bad (k+1) m s hs hg]; exact Nat.zero_le _

theorem total_const (n a : Nat) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem paths_trivial (n x : Nat) : G.paths n x ≤ 10^n := by
  induction n generalizing x with
  | zero => simp [paths]; split <;> omega
  | succ n ih =>
    rw [paths]
    split
    · rw [Nat.pow_succ, Nat.mul_comm, ← total_const]
      exact total_le (fun i _ => ih (G.next x i))
    · exact Nat.zero_le _

/-- Split paths after m digits, then apply a bound to every continuation.
    All products are in the natural numbers, without rounding. -/
theorem concatenate (k scale limit : Nat)
    (h : ∀ x, G.paths k x * scale ≤ limit) (m x : Nat) :
    G.paths (k+m) x * scale ≤ G.paths m x * limit := by
  induction m generalizing x with
  | zero =>
    by_cases hx : G.unit x = true
    · rw [Nat.add_zero]
      conv => rhs; rw [paths, ite_eq_left hx, Nat.one_mul]
      exact h x
    · rw [G.paths_nonunit _ x hx, Nat.zero_mul]; exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.add_succ, paths]
    conv => rhs; rw [paths]
    split
    · rw [total_mul, total_mul]
      exact total_le (fun d _ => ih (G.next x d))
    · simp

theorem paths_mod (n x : Nat) : G.paths n (x % G.q) = G.paths n x := by
  have hu : G.unit (x % G.q) = G.unit x := by
    unfold unit
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hn (d : Nat) : G.next (x % G.q) d = G.next x d := by
    unfold next
    rw [Nat.mul_mod, Nat.mod_add_mod, ← Nat.mul_mod]
  cases n <;> simp only [paths, hu, hn]

/-- A finite certificate for base a/b, testing just q rows. -/
def Block (a b t : Nat) : Prop :=
  0 < t ∧ ∀ x, x < G.q → G.paths t x * b^t ≤ a^t

theorem block_all {a b t : Nat} (cert : G.Block a b t) (x : Nat) :
    G.paths t x * b^t ≤ a^t := by
  have hq := G.large
  have h := cert.2 (x % G.q) (Nat.mod_lt _ (by omega))
  rw [G.paths_mod] at h
  exact h

theorem paths_from_block {a b t : Nat} (ha : 0 < a) (hb : 0 < b)
    (cert : G.Block a b t) (n x : Nat) :
    G.paths n x * b^n ≤ (10^t * b^t) * a^n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases small : n < t
    · have l := Nat.le_trans (G.paths_trivial n x)
        (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt small))
      exact Nat.le_trans
        (Nat.mul_le_mul l (Nat.pow_le_pow_right hb (Nat.le_of_lt small)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos ha))
    · let k := n-t
      have ht := cert.1
      have hk : k < n := by unfold k; omega
      have eq : n = k + t := by unfold k; omega
      have decomp := G.concatenate k (b^k) ((10^t * b^t) * a^k) (ih k hk) t x
      rw [eq, Nat.pow_add, Nat.pow_add a, ← Nat.mul_assoc, ← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right (b^t) decomp)
      rw [Nat.mul_comm (G.paths t x), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (G.block_all cert x)

/-- The large and small branches share this envelope. Using q itself
    in place of its largest prime factor only changes the constant. -/
def cost (B b : Nat) := 1 + B + 9*B*b

theorem extensions {a b B : Nat} (hab : b < a)
    (hP : ∀ k x, G.paths k x * b^k ≤ B * a^k)
    (k m s : Nat) (hs : s < 10^m) (hm : G.q < 10^m) :
    C k m s * b^k ≤ cost B b * a^k := by
  induction k generalizing m s with
  | zero =>
    rw [C_zero, Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    unfold cost
    split <;> omega
  | succ k ih =>
    have big (d : Nat) (hd : d < 10) (pos : 0 < d) :
        C k (m+1) (s+10^m*d) * b^k ≤ B * a^k := by
      have lt : G.q < s+10^m*d :=
        Nat.lt_of_lt_of_le hm (Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
          (Nat.le_add_left _ _))
      exact Nat.le_trans (Nat.mul_le_mul_right _ (G.large_suffix k _ _
        (child_lt m s d hs hd) lt)) (hP _ _)
    have small : C k (m+1) (s+10^m*0) * b^k ≤ cost B b * a^k :=
      ih (m+1) _ (child_lt m s 0 hs (by decide))
        (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    have bound :
        C (k+1) m s * b^k ≤ cost B b * a^k + 9 * (B * a^k) := by
      rw [C_succ, total_mul]
      have split_sum : total 10 (fun d => if d = 0 then cost B b * a^k else B*a^k) =
          cost B b * a^k + 9 * (B * a^k) := by
        simp [total]; omega
      rw [← split_sum]
      apply total_le
      intro d hd
      by_cases hz : d = 0
      · rw [ite_eq_left hz, hz]; exact small
      · rw [ite_eq_right hz]; exact big d hd (by omega)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right b bound)
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (show b + 1 ≤ a from hab))
    rw [Nat.add_mul, Nat.mul_succ]
    apply Nat.add_le_add_left
    rw [← Nat.mul_assoc, Nat.mul_right_comm (9*B)]
    exact Nat.mul_le_mul_right _ (by unfold cost; omega)

theorem split_width (m k : Nat) :
    P (m+k) ≤ total (10^m) (fun s => C k m s) := by
  unfold P C
  rw [Nat.pow_add, total_blocks]
  apply total_le
  intro s _
  apply total_le
  intro z _
  split <;> simp_all

theorem P_trivial (n : Nat) : P n ≤ 10^n := by
  have h : 10^n = total (10^n) (fun _ => 1) := by rw [total_const, Nat.mul_one]
  unfold P
  apply Nat.le_trans _ (Nat.le_of_eq h.symm)
  apply total_le
  intro s _
  split <;> omega

theorem width_large (m : Nat) : m < 10^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; omega

/-- The threshold width is q, uniformly in n. At large widths the 0
    branch is the sole child that may stay below the threshold. The
    constant here is deliberately crude but independent of the width. -/
theorem count_bound {a b t : Nat} (hb : 0 < b) (hab : b < a)
    (cert : G.Block a b t) :
    ∃ D : Nat, ∀ n : Nat, P n * b^n ≤ D * a^n := by
  let B := 10^t * b^t
  let L := cost B b
  let m := G.q
  have ha : 0 < a := by omega
  have hL : 0 < L := by unfold L cost; omega
  have hm : G.q < 10^m := width_large G.q
  have hpaths : ∀ k x, G.paths k x * b^k ≤ B * a^k :=
    G.paths_from_block ha hb cert
  refine ⟨(10^m * L) * b^m, ?_⟩
  intro n
  by_cases hn : n < m
  · have lo : P n ≤ 10^m * L := Nat.le_trans
      (Nat.le_trans (P_trivial n) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hn)))
      (Nat.le_mul_of_pos_right _ hL)
    exact Nat.le_trans (Nat.mul_le_mul lo (Nat.pow_le_pow_right hb (Nat.le_of_lt hn)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos ha))
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    subst n
    have bound : P (m+k)*b^k ≤ 10^m * (L*a^k) := by
      apply Nat.le_trans (Nat.mul_le_mul_right (b^k) (split_width m k))
      rw [total_mul, ← total_const]
      apply total_le
      intro s hs
      exact G.extensions hab hpaths k m s hs hm
    rw [Nat.pow_add, Nat.mul_comm (b^m), ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right (b^m) bound)
    rw [← Nat.mul_assoc, Nat.mul_right_comm (10^m * L)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by omega))

/-- Cofinal rational bases 1 + 1/b. This hypothesis is strictly about finite
    paths in a graph. The manuscript's entropy argument supplies existence
    of the graphs; that argument is not formalized by this file. -/
def FiniteTests : Prop :=
  ∀ b : Nat, 0 < b → ∃ (G : Sieve) (t : Nat), G.Block (b+1) b t

theorem subexponential_of_tests (tests : FiniteTests) :
    ∀ b : Nat, 0 < b → ∃ D : Nat, ∀ n : Nat, P n * b^n ≤ D * (b+1)^n := by
  intro b hb
  obtain ⟨G, t, cert⟩ := tests b hb
  exact G.count_bound hb (by omega) cert

#print axioms norm_next
#print axioms prime_unit
#print axioms large_suffix
#print axioms paths_from_block
#print axioms extensions
#print axioms count_bound
#print axioms subexponential_of_tests

end Sieve
end DecimalTransfer
