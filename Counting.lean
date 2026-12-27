import Defs

namespace LTP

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

theorem P_le5 (k : Nat) : P (k+5) ≤ total 100000 (fun a => C k 5 a) := by
  unfold P C
  rw [Nat.add_comm k 5, Nat.pow_add, total_blocks]
  change total 100000 _ ≤ total 100000 _
  apply total_le
  intro a _
  apply total_le
  intro z _
  split <;> simp_all

end LTP
