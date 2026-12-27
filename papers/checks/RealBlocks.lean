import RateBlocks
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Real block rates

We instantiate the ordered arithmetic in RateBlocks and derive real rate
convergence from nonnegativity and subadditivity at positive lengths.
-/

namespace RealBlocks

noncomputable def arith : RateBlocks.Arithmetic ℝ where
  avg n x := x / n
  scale n hn x := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hn']
  arch d hd C := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / d)
    exact ⟨k, by rw [nsmul_eq_mul]; exact (div_lt_iff₀ hd).mp hk⟩

private theorem finite_bound (H : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ i, i < k → H i ≤ C := by
  induction k with
  | zero => exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨max C (H k), ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact (hC i h).trans (le_max_left _ _)
    · subst i
      exact le_max_right _ _

/-- q complete blocks of length k followed by r symbols. Subadditivity
at zero follows from nonnegativity and needs no separate hypothesis. -/
private theorem pack {H : ℕ → ℝ} (hn : ∀ i, 0 ≤ H i)
    (hs : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n)
    (k q r : ℕ) (hk : 0 < k) :
    H (q*k + r) ≤ (q : ℝ) * H k + H r := by
  have extend : ∀ j, H (j+k) ≤ H j + H k := by
    intro j
    cases j with
    | zero =>
      rw [zero_add]
      exact le_add_of_nonneg_left (hn 0)
    | succ j => exact hs _ _ (Nat.succ_pos j) hk
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, Nat.cast_succ, add_mul, one_mul,
      add_right_comm ((q : ℝ) * H k) (H k) (H r)]
    exact (extend (q*k+r)).trans (add_le_add_left ih (H k))

/-- Every strict upper test on one finite rate holds eventually on
the whole sequence, including lengths that are not multiples of k. -/
theorem eventual_upper {H : ℕ → ℝ} (hn : ∀ i, 0 ≤ H i)
    (hs : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n)
    {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : H k / k < b) :
    ∃ N, ∀ n : ℕ, N ≤ n → arith.rate H n < b := by
  let t : ℝ := H k / k
  have ht : 0 ≤ t := div_nonneg (hn k) (Nat.cast_nonneg k)
  have he : (k : ℝ) * t = H k := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
  obtain ⟨C, hC⟩ := finite_bound H k
  obtain ⟨K, hK⟩ := arith.absorb C (b - t) (sub_pos.mpr hb)
  refine ⟨K+1, ?_⟩
  intro n h
  have pos : 0 < n := by omega
  have many : ((n/k : ℕ) : ℝ) * H k ≤ (n : ℝ) * t := by
    have aux := mul_le_mul_of_nonneg_right
      (show ((n/k*k : ℕ) : ℝ) ≤ n from Nat.cast_le.mpr (Nat.div_mul_le_self n k)) ht
    rw [Nat.cast_mul, mul_assoc, he] at aux
    exact aux
  have tail := (hC (n%k) (Nat.mod_lt n hk)).trans_lt (hK n (by omega))
  rw [nsmul_eq_mul] at tail
  have total := (pack hn hs k (n/k) (n%k) hk).trans_lt (add_lt_add_of_le_of_lt many tail)
  rw [Nat.mul_comm (n/k) k, Nat.div_add_mod, ← mul_add, add_comm t (b-t),
    sub_add_cancel] at total
  apply (arith.avg_lt_iff pos (H n) b).mpr
  rw [nsmul_eq_mul]
  exact total

/-- Fekete's lemma for nonnegative block entropies. The infimum ranges
over positive lengths, independently of the rate assigned to length zero. -/
theorem converge {H : ℕ → ℝ} (hn : ∀ i, 0 ≤ H i)
    (hs : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n) :
    ComponentLimit.OrderLimit (arith.rate H)
      (sInf (Set.range (fun n : ℕ => H (n+1) / (↑(n+1 : ℕ) : ℝ)))) := by
  let f := fun n : ℕ => H (n+1) / (↑(n+1 : ℕ) : ℝ)
  have bounded : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hn _) (Nat.cast_nonneg _)
  constructor
  · intro a ha
    refine ⟨1, ?_⟩
    intro n hn'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn')
    exact ha.trans_le (csInf_le bounded (Set.mem_range_self m))
  · intro b hb
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hb
    exact eventual_upper hn hs (Nat.succ_pos i) hi

#print axioms arith
#print axioms eventual_upper
#print axioms converge

end RealBlocks
