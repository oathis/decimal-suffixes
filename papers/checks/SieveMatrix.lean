import PathRates
import ActualPrimes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# The decimal transition matrix

The rows and columns run over all residue classes. A nonunit has no
incoming or outgoing edges. Repeated destinations count with multiplicity,
one edge for each digit that leads to that destination.
-/

noncomputable section
namespace DecimalTransfer.Sieve
open Finset
variable (G : Sieve)

/-- The residue reached by appending one digit. -/
def destination (x : Fin G.q) (d : Fin 10) : Fin G.q :=
  ⟨G.next x.val d.val, Nat.mod_lt _ (Nat.zero_lt_of_lt G.large)⟩

def edgeCounts : Matrix (Fin G.q) (Fin G.q) ℕ :=
  Matrix.of fun x y => (univ.filter fun d : Fin 10 =>
    G.unit x.val = true ∧ G.unit y.val = true ∧ y = G.destination x d).card

def matrix : Matrix (Fin G.q) (Fin G.q) ℂ :=
  Matrix.of fun x y => (G.edgeCounts x y : ℂ)

theorem matrix_apply (x y : Fin G.q) :
    G.matrix x y = ↑(univ.filter fun d : Fin 10 =>
      G.unit x.val = true ∧ G.unit y.val = true ∧ G.next x.val d.val = y.val).card := by
  simp only [matrix, Matrix.of_apply, edgeCounts, Fin.ext_iff, destination, eq_comm (a := y.val)]

private theorem edge_step (x : Fin G.q) (f : Fin G.q → ℕ) :
    ∑ y, G.edgeCounts x y * f y =
      if G.unit x.val then ∑ d : Fin 10,
        if G.unit (G.destination x d).val then f (G.destination x d) else 0 else 0 := by
  simp only [edgeCounts, Matrix.of_apply, card_filter, sum_mul]
  rw [sum_comm]
  by_cases hx : G.unit x.val = true
  · rw [ite_eq_left hx]
    apply sum_congr rfl
    intro d _
    rw [sum_eq_single (G.destination x d)]
    · simp [hx, ite_mul]
    · intro y _ hy
      simp [hy]
    · simp
  · simp [hx]

private theorem row_count_succ (n : ℕ) (x : Fin G.q) :
    ∑ y, (G.edgeCounts ^ (n+1)) x y = G.paths (n+1) x.val := by
  induction n generalizing x with
  | zero =>
    rw [pow_one, paths, DecimalTransfer.total_eq_sum, ← Fin.sum_univ_eq_sum_range]
    simpa only [mul_one, paths, destination] using! G.edge_step x (fun _ => 1)
  | succ n ih =>
    rw [pow_succ', paths, DecimalTransfer.total_eq_sum, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum, ih]
    rw [edge_step]
    split
    · apply sum_congr rfl
      intro d _
      by_cases h : G.unit (G.destination x d).val = true
      · rw [ite_eq_left h]
        rfl
      · rw [ite_eq_right h]
        exact (G.paths_nonunit _ _ h).symm
    · rfl

theorem matrix_pow_apply (n : ℕ) (x y : Fin G.q) :
    (G.matrix ^ n) x y = ↑((G.edgeCounts ^ n) x y) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    apply sum_congr rfl
    intro z _
    rw [Nat.cast_mul, ih]
    rfl

/-- Positive lengths exclude the identity matrix on the unused nonunit rows. -/
theorem row_sum (n : ℕ) (hn : 0 < n) (x : Fin G.q) :
    ∑ y, ‖(G.matrix ^ n) x y‖ = (G.paths n x.val : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [matrix_pow_apply, Complex.norm_natCast, ← Nat.cast_sum, row_count_succ]

#print axioms matrix_apply
#print axioms row_sum

/-- Restrict to the actual vertex set, deleting the zero rows and columns. -/
abbrev Vertex := {x : Fin G.q // G.unit x.val = true}

def unitMatrix : Matrix G.Vertex G.Vertex ℂ :=
  G.matrix.submatrix Subtype.val Subtype.val

theorem unitMatrix_apply (x y : G.Vertex) :
    G.unitMatrix x y = ↑(univ.filter fun d : Fin 10 =>
      G.next x.val.val d.val = y.val.val).card := by
  simp only [unitMatrix, Matrix.submatrix_apply, matrix_apply, x.property, y.property, true_and]

private theorem restrict_sum {α : Type*} [AddCommMonoid α] (f : Fin G.q → α)
    (h : ∀ x, G.unit x.val ≠ true → f x = 0) :
    ∑ x : G.Vertex, f x.val = ∑ x, f x := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Fin G.q => G.unit x.val = true) f]
  exact (congrArg (fun t => (∑ x : G.Vertex, f x.val) + t)
    (sum_eq_zero (s := univ) (fun x _ => h x.val x.property)) |>.trans (add_zero _)).symm

private theorem column_zero (x y : Fin G.q) (hy : G.unit y.val ≠ true) :
    G.matrix x y = 0 := by
  simp [matrix_apply, hy]

theorem unitMatrix_pow_apply (n : ℕ) (x y : G.Vertex) :
    (G.unitMatrix ^ n) x y = (G.matrix ^ n) x.val y.val := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    simp only [ih]
    simp only [unitMatrix, Matrix.submatrix_apply]
    apply G.restrict_sum (fun z => G.matrix x.val z * (G.matrix ^ n) z y.val)
    intro z hz
    rw [column_zero _ _ _ hz, zero_mul]

theorem unit_row_sum (n : ℕ) (hn : 0 < n) (x : G.Vertex) :
    ∑ y, ‖(G.unitMatrix ^ n) x y‖ = (G.paths n x.val.val : ℝ) := by
  simp only [unitMatrix_pow_apply]
  rw [← G.row_sum n hn x.val]
  apply G.restrict_sum (fun z => ‖(G.matrix ^ n) x.val z‖)
  intro z hz
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, Matrix.mul_apply]
  simp [column_zero _ _ _ hz]

#print axioms unitMatrix_apply
#print axioms unit_row_sum

end DecimalTransfer.Sieve
