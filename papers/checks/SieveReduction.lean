import SharedWindows
import GridTransfer
import PathRates
import LogCount

/-!
# A conditional reduction from a bad base to the common experiment

The selection and the contradiction are proved. The extraction of a
stationary process and compatible finite tables from a failing family
of path tests is not supplied. In particular, the extraction proposition
is logically equivalent to the conclusion about tests. This file makes
that equivalence explicit so that the reduction cannot be mistaken for
a construction. The external inputs include the trimming bound and the exact matching
of the frequency sums in GridTransfer, in addition to the process realization.
-/

noncomputable section
namespace SieveReduction
open ChosenScales SharedWindows SieveConclusion DecimalTransfer Filter
open scoped Topology

/-- One subsequence and one common array of weighted finite experiments.
The source parameter k counts all 4k future blocks. The parameter copies
counts the paper's k summands. The source constant c in the density
estimate need not be the survival-event threshold P.params.c. -/
structure Realization (P : Process) (f : ℕ → ℕ) where
  W : Windows P f
  D : GridTransfer.Data W.experiment
  entropy : D.H = P.H
  scale : ∀ i, D.X i = ((W.frame i).scale.X : ℝ)
  copies : D.copies = W.k
  beta : D.β = 4 * P.params.c
  past : ∀ i j, j < (W.frame i).scale.n →
    D.past i ((W.frame i).slot j) = (W.frame i).scale.start + j
  length : ∀ i, ∑ l, D.len i l = (W.frame i).scale.lag + 1
  lengths : ∀ i l, D.len i l =
    FourierProduct.ell (D.X i) (if l.val < 2 * W.k then 2 else 4)

namespace Realization
variable {P : Process} {f : ℕ → ℕ} (R : Realization P f)

theorem blocks : R.D.k = 4 * R.W.k := R.D.blocks.trans (congrArg (4 * ·) R.copies)

/-- The process floor is only a lower bound on the source rate. -/
theorem entropy_lower : 32 * P.params.c * Real.log 10 ≤ R.D.h := by
  by_contra! h
  obtain ⟨u, hu, hv⟩ := exists_between h
  obtain ⟨N, hN⟩ := R.D.rate (u - R.D.h) (sub_pos.mpr hu)
  have hupper := hN (N+1) (Nat.le_succ N)
  rw [R.entropy, add_sub_cancel] at hupper
  have hp : (0 : ℝ) < ↑(N+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hv hp)) ((P.floor (N+1)).trans hupper)

/-- The history and future are read at the same digit times as in the
first-visit argument, including the final digit. -/
theorem whole (i j : ℕ) (hj : j < (R.W.frame i).scale.n) :
    (R.D.words i ((R.W.frame i).slot j)).joint =
      P.H ((R.W.frame i).scale.start + j + ((R.W.frame i).scale.lag + 1)) := by
  exact (R.D.full i ((R.W.frame i).slot j)).trans
    (congr (R.entropy) (congrArg₂ Nat.add (R.past i j hj) (R.length i)))

include R in
theorem impossible (s : P.Suitable f) : False :=
  R.W.impossible s R.D.bad

end Realization

/-- Process parameters are fixed before choosing a suitable subsequence. -/
def Obstruction (P : Process) : Prop :=
  ∀ f, P.Suitable f → Nonempty (Realization P f)

theorem no_obstruction (P : Process) : ¬ Obstruction P := by
  intro h
  obtain ⟨f, hf⟩ := P.select
  obtain ⟨R⟩ := h f hf
  exact R.impossible hf

/-- This is the remaining implication for unrestricted moduli. -/
def Extraction : Prop :=
  ∀ b, 0 < b → BadBase b → ∃ P, Obstruction P

theorem finite_tests (extract : Extraction) : Sieve.FiniteTests := by
  intro b hb
  by_contra fails
  obtain ⟨P, hP⟩ := extract b hb (bad_of_no_block b fails)
  exact no_obstruction P hP

theorem extraction_iff : Extraction ↔ Sieve.FiniteTests := by
  refine ⟨finite_tests, ?_⟩
  intro tests b hb bad
  obtain ⟨G, t, block⟩ := tests b hb
  obtain ⟨x, hx, h⟩ := bad G t block.1
  exact False.elim (Nat.not_lt_of_ge (block.2 x hx) h)

theorem real_count (extract : Extraction) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (decimalCount n : ℝ) ≤ C * (1+ε)^n :=
  real_bound_of_tests (finite_tests extract) ε hε

theorem real_cumulative (extract : Extraction) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (cumulativeCount n : ℝ) ≤ K * (1+ε)^n := by
  obtain ⟨C, hC, h⟩ := real_count extract ε hε
  exact ⟨C * (1+ε) / ε, div_pos (mul_pos hC (add_pos zero_lt_one hε)) hε,
    cumulative_bound hC hε h⟩

theorem log_count (extract : Extraction) :
    Tendsto (fun n : ℕ => Real.log (1 + (decimalCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  log_limit_of_bounds decimalCount (real_count extract)

theorem log_cumulative (extract : Extraction) :
    Tendsto (fun n : ℕ => Real.log (1 + (cumulativeCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  log_limit_of_bounds cumulativeCount (real_cumulative extract)

section Family
variable (G : ℕ → Sieve)

/-- For a prescribed exhaustion, extraction must start from bad rows
for that family alone. Failure across all moduli is not required. -/
def FamilyExtraction : Prop :=
  ∀ b, 0 < b → Sieve.FamilyBadBase G b → ∃ P, Obstruction P

theorem family_tests (extract : FamilyExtraction G) : Sieve.FamilyTests G := by
  intro b hb
  by_contra fails
  have bad : Sieve.FamilyBadBase G b := by
    intro i t ht
    by_contra noRow
    exact fails ⟨i, t, ht, fun x hx => Nat.le_of_not_gt (fun ex => noRow ⟨x, hx, ex⟩)⟩
  obtain ⟨P, hP⟩ := extract b hb bad
  exact no_obstruction P hP

theorem family_iff : FamilyExtraction G ↔ Sieve.FamilyTests G := by
  refine ⟨family_tests G, ?_⟩
  intro tests b hb bad
  obtain ⟨i, t, block⟩ := tests b hb
  obtain ⟨x, hx, h⟩ := bad i t block.1
  exact False.elim (Nat.not_lt_of_ge (block.2 x hx) h)

theorem unrestricted (extract : FamilyExtraction G) : Extraction := by
  intro b hb bad
  exact extract b hb (fun i => bad (G i))

/-- The growth parameter here is the infimum of finite block bases.
Identification with the matrix spectral radius is external. -/
theorem growth_limit (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q)
    (extract : FamilyExtraction G) :
    Tendsto (fun i => (G i).growth) atTop (𝓝 1) :=
  Sieve.growth_tendsto G nested (family_tests G extract)

end Family

#print axioms Realization.blocks
#print axioms Realization.entropy_lower
#print axioms Realization.whole
#print axioms Realization.impossible
#print axioms no_obstruction
#print axioms finite_tests
#print axioms extraction_iff
#print axioms real_count
#print axioms real_cumulative
#print axioms log_count
#print axioms log_cumulative
#print axioms family_tests
#print axioms family_iff
#print axioms unrestricted
#print axioms growth_limit

end SieveReduction
