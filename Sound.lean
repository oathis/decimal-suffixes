import Checker
import Counting

namespace LTP

private theorem fetch {f : Nat → Nat} {x : Nat} (hx : x < q) :
    entry (tabulate f) x = f x := by
  have hw : x < width.val := by rw [width.property]; exact hx
  rw [entry, tabulate, Array.getElem?_ofFn, dite_eq_left hw, Option.getD_some]

private theorem entry_seed {x : Nat} (hx : x < q) :
    entry seed x = if unit x then 1 else 0 := by
  unfold seed
  rw [fetch hx]

theorem F_zero (x : Nat) (hx : x < q) :
    F 0 x = if unit x then 1 else 0 := by
  simp only [F, runRows]
  exact entry_seed hx

private theorem update_eq (k x : Nat) (hx : x < q) :
    F (k+1) x = update (runRows k).1 x := by
  simp only [F, runRows]
  unfold advance
  rw [fetch hx]

theorem F_succ (k x : Nat) (hx : x < q) :
    F (k+1) x = if unit x then total 10 (fun d => F k (next x d)) else 0 := by
  rw [update_eq k x hx, update, entry_seed hx]
  cases unit x <;> rfl

private theorem row_size (k : Nat) : (runRows k).1.size = q := by
  cases k <;> simp only [runRows, seed, advance, tabulate, Array.size_ofFn, width.property]

private theorem initial (n : Nat) (h : (runRows n).2 = true) (k : Nat) (hk : k ≤ n) :
    bounded (runRows k).1 k = true := by
  induction n with
  | zero =>
    have he : k = 0 := by omega
    subst k
    simpa only [runRows] using h
  | succ n ih =>
    simp only [runRows] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hk with eq | lt
    · subst k; simpa only [runRows] using h.2
    · exact ih h.1 (by omega)

private theorem initial_bound (n : Nat) (h : (runRows n).2 = true)
    (k x : Nat) (hk : k ≤ n) (hx : x < q) :
    F k x * 10000^k ≤ 2 * 45397^k := by
  have he : x < (runRows k).1.size := by rw [row_size]; exact hx
  have hb := initial n h k hk
  unfold bounded at hb
  have hp := (Array.all_eq_true.mp hb) x he
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 10000))).mp
  rw [F, entry, Array.getElem?_eq_getElem he, Option.getD_some]
  exact of_decide_eq_true hp

private theorem comparison (n : Nat) (h : compareRows (runRows n).1 = true)
    (x : Nat) (hx : x < q) :
    F (n+1) x * 10000 ≤ F n x * 45397 ∧ F n x * 45395 ≤ F (n+1) x * 10000 := by
  unfold compareRows at h
  have hp := (Array.all_eq_true.mp h) x (by rw [Array.size_ofFn, width.property]; exact hx)
  rw [Array.getElem_ofFn] at hp
  rw [update_eq n x hx]
  exact of_decide_eq_true hp

/-- Application of the nonnegative transition operator preserves the comparison. -/
theorem propagate (n : Nat) (h : compareRows (runRows n).1 = true)
    (k : Nat) (hk : n ≤ k) (x : Nat) (hx : x < q) :
    F (k+1) x * 10000 ≤ F k x * 45397 ∧ F k x * 45395 ≤ F (k+1) x * 10000 := by
  induction k generalizing x with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    exact comparison _ h x hx
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with he | hl
    · subst n; exact comparison _ h x hx
    rw [F_succ (k+1) x hx, F_succ k x hx]
    split
    · constructor
      · rw [total_mul, total_mul]
        apply total_le
        intro d _
        exact (ih (by omega) _ (Nat.mod_lt _ (by decide : 0 < q))).1
      · rw [total_mul, total_mul]
        apply total_le
        intro d _
        exact (ih (by omega) _ (Nat.mod_lt _ (by decide : 0 < q))).2
    · simp

/-- General reduction. No use of native decision in the soundness argument. -/
theorem F_bound_of_check (n : Nat) (h : runCheck n = true)
    (k x : Nat) (hx : x < q) :
    F k x * 10000^k ≤ 2 * 45397^k := by
  unfold runCheck at h
  simp only [Bool.and_eq_true] at h
  induction k with
  | zero => exact initial_bound n h.1 0 x (Nat.zero_le _) hx
  | succ k ih =>
    by_cases hk : n ≤ k
    · have hh := (propagate n h.2 k hk x hx).1
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_right_comm (F (k+1) x)]
      refine Nat.le_trans (Nat.mul_le_mul_right (10000^k) hh) ?_
      rw [Nat.mul_right_comm (F k x)]
      exact Nat.mul_le_mul_right _ ih
    · exact initial_bound n h.1 (k+1) x (by omega) hx
end LTP
