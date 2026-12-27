import Std

/-!
Sparse scale selection, over rational sequences. The divergence and boundedness
hypotheses concern ordinary finite partial sums. Verifying these hypotheses
for the sequences from the prime-counting argument is outside this file.
-/
namespace SparseSelection

/-- Sum over indices strictly below n. -/
def partialSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => partialSum f n + f n

private theorem addBoth {u v x y : Rat} (hu : u ≤ v) (hx : x ≤ y) :
    u + x ≤ v + y :=
  Rat.le_trans (Rat.add_le_add_right.mpr hu) (Rat.add_le_add_left.mpr hx)

private theorem addNonnegRight {x y : Rat} (hy : 0 ≤ y) : x ≤ x + y := by
  have h : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
  rwa [Rat.add_zero] at h

private theorem sumNonneg {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) (n : Nat) :
    0 ≤ partialSum f n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg ih (hf n)

private theorem sumMono {f : Nat → Rat} (hf : ∀ j, 0 ≤ f j) {n m : Nat}
    (hnm : n ≤ m) : partialSum f n ≤ partialSum f m := by
  induction hnm with
  | refl => exact Rat.le_refl
  | step h ih => exact Rat.le_trans ih (addNonnegRight (hf _))

/-- Beyond any prescribed starting index, a scale passes both the cutoff
and the strict comparison. In particular, division by b j is legitimate. -/
theorem selectScale (a b e : Nat → Rat) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (he : ∀ j, 0 ≤ e j)
    (ba : ∃ A, ∀ n, partialSum a n ≤ A)
    (be : ∃ E, ∀ n, partialSum e n ≤ E)
    (ub : ∀ B, ∃ n, B < partialSum b n)
    (J : Nat) (K : Rat) (hK : 0 ≤ K) :
    ∃ j, J ≤ j ∧ e j ≤ b j ∧ K * a j < b j ∧ 0 < b j := by
  obtain ⟨A, hA⟩ := ba
  obtain ⟨E, hE⟩ := be
  obtain ⟨N, hN⟩ := ub (partialSum b J + (K * A + E))
  apply Classical.byContradiction
  intro none
  have point (j : Nat) (hj : J ≤ j) : b j ≤ K * a j + e j := by
    by_cases pass : e j ≤ b j
    · have small : b j ≤ K * a j := by
        apply Rat.not_lt.mp
        intro h
        have pos : 0 < b j := Rat.not_le.mp fun hz =>
          (Rat.not_le.mpr h) (Rat.le_trans hz (Rat.mul_nonneg hK (ha j)))
        exact none ⟨j, hj, pass, h, pos⟩
      exact Rat.le_trans small (addNonnegRight (he j))
    · rw [Rat.add_comm]
      exact Rat.le_trans (Rat.lt_iff_le_and_not_ge.mp (Rat.not_le.mp pass)).1
        (addNonnegRight (Rat.mul_nonneg hK (ha j)))
  have bound (n : Nat) :
      partialSum b n ≤ partialSum b J + (K * partialSum a n + partialSum e n) := by
    induction n with
    | zero =>
      exact Rat.add_nonneg (sumNonneg hb J)
        (Rat.add_nonneg (Rat.mul_nonneg hK (sumNonneg ha 0)) (sumNonneg he 0))
    | succ n ih =>
      by_cases hn : J ≤ n
      · have step := addBoth ih (point n hn)
        rw [partialSum, partialSum, partialSum, Rat.mul_add]
        rw [Rat.add_assoc, Rat.add_assoc (K * partialSum a n),
          Rat.add_left_comm (partialSum e n), ← Rat.add_assoc (K * partialSum a n)] at step
        exact step
      · exact Rat.le_trans (sumMono hb (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)))
          (addNonnegRight (Rat.add_nonneg (Rat.mul_nonneg hK (sumNonneg ha _))
            (sumNonneg he _)))
  exact (Rat.not_le.mpr hN) (Rat.le_trans (bound N) (Rat.add_le_add_left.mpr
    (addBoth (Rat.mul_le_mul_of_nonneg_left (hA N) hK) (hE N))))

/-- A strictly increasing sequence of retained indices with a/b < 1/(i+1),
expressed by multiplication to avoid division. -/
theorem selectSubsequence (a b e : Nat → Rat) (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (he : ∀ j, 0 ≤ e j)
    (ba : ∃ A, ∀ n, partialSum a n ≤ A)
    (be : ∃ E, ∀ n, partialSum e n ≤ E)
    (ub : ∀ B, ∃ n, B < partialSum b n) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ∀ i, e (f i) ≤ b (f i) ∧ ((i + 1 : Nat) : Rat) * a (f i) < b (f i) ∧
        0 < b (f i) := by
  let pick (i J : Nat) := selectScale a b e ha hb he ba be ub J
    ((i + 1 : Nat) : Rat) Rat.natCast_nonneg
  let next (i J : Nat) := Classical.choose (pick i J)
  have spec (i J : Nat) : J ≤ next i J ∧ e (next i J) ≤ b (next i J) ∧
      ((i + 1 : Nat) : Rat) * a (next i J) < b (next i J) ∧ 0 < b (next i J) :=
    Classical.choose_spec (pick i J)
  let f : Nat → Nat := Nat.rec (next 0 0) (fun i prev => next (i+1) (prev+1))
  have growth (i : Nat) : f i < f (i+1) := (spec (i+1) (f i+1)).1
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    change i+1 ≤ j at hij
    induction hij with
    | refl => exact growth i
    | step h ih => exact Nat.lt_trans ih (growth _)
  · intro i
    cases i with
    | zero => exact (spec 0 0).2
    | succ i => exact (spec (i+1) (f i+1)).2

#print axioms selectSubsequence

end SparseSelection
