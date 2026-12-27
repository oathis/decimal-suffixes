import Counting
import Residue
import Sound

namespace LTP

private theorem suffix_unit (m s : Nat) (hm : 3 ≤ m) (hg : good m s = true)
    (hl : 23 < s) : unit (norm m s) = true := by
  apply prime_unit m s _ hl
  cases m with
  | zero => omega
  | succ t => exact (Bool.and_eq_true _ _ |>.mp hg).2

/- Once a suffix exceeds 23, every prime on its branch is coprime to q.
   A zero digit preserves the suffix value but still advances its width. -/
private theorem large_suffix (k m s : Nat) (hm : 3 ≤ m) (hs : s < 10^m)
    (hl : 23 < s) : C k m s ≤ F k (norm m s) := by
  induction k generalizing m s with
  | zero =>
    rw [C_zero, F_zero _ (norm_lt m s)]
    by_cases hg : good m s = true
    · rw [ite_eq_left hg, ite_eq_left (suffix_unit m s hm hg hl)]
      exact Nat.le_refl 1
    · rw [ite_eq_right hg]
      exact Nat.zero_le _
  | succ k ih =>
    by_cases hg : good m s = true
    · rw [C_succ, F_succ _ _ (norm_lt m s), ite_eq_left (suffix_unit m s hm hg hl)]
      apply total_le
      intro d hd
      rw [← norm_next]
      exact ih (m+1) _ (by omega) (child_lt m s d hs hd)
        (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _))
    · rw [C_bad (k+1) m s hs hg]
      exact Nat.zero_le _

/- For a suffix at most 23, at most the zero child stays small.
   Its weight is 6 and the other nine weights are 2 each. -/
private theorem child_weights (m s : Nat) (hm : 3 ≤ m) (hl : ¬ 23 < s) :
    total 10 (fun d => W (s + 10^m * d)) ≤ 24 := by
  have hpow : 10^3 ≤ 10^m := Nat.pow_le_pow_right (by decide) hm
  have he : total 10 (fun d => if d = 0 then 6 else 2) = 24 := by decide
  rw [← he]
  apply total_le
  intro d _
  by_cases hd : d = 0
  · simp [hd, W, hl]
  · have hmul := Nat.le_mul_of_pos_right (10^m) (show 0 < d by omega)
    have hx : 23 < s + 10^m * d := by omega
    rw [ite_eq_right hd, W, ite_eq_left hx]
    exact Nat.le_refl 2

theorem weighted {t : Nat} (ok : runCheck t = true) (k m s : Nat) (hm : 3 ≤ m) (hs : s < 10^m) :
    C k m s * 10000^k ≤ W s * 45397^k := by
  induction k generalizing m s with
  | zero =>
    rw [C_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one, W]
    split <;> split <;> decide
  | succ k ih =>
    by_cases hl : 23 < s
    · rw [W, ite_eq_left hl]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (large_suffix (k+1) m s hm hs hl))
        (F_bound_of_check t ok (k+1) _ (norm_lt m s))
    · have h : C (k+1) m s * 10000^k ≤ 24 * 45397^k := by
        rw [C_succ, total_mul]
        refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (child_weights m s hm hl))
        rw [total_mul]
        apply total_le
        intro d hd
        exact ih (m+1) _ (by omega) (child_lt m s d hs hd)
      rw [W, ite_eq_right hl, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right 10000 h) (by omega)

end LTP
