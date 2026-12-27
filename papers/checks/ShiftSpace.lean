import ArithmeticInputs

/-! The shift space used to extract a stationary admissible digit process. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

abbrev Seq := ℤ → Fin 10

def S : Seq ≃ᵐ Seq where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i => measurable_pi_apply (i + 1))
  measurable_invFun := Measurable.of_eval (fun i => measurable_pi_apply (i - 1))

def digit (x : Seq) := x 0

theorem digit_meas : Measurable digit := measurable_pi_apply _
theorem S_cont : Continuous S := continuous_pi fun i => continuous_apply (i+1)

theorem coord_iterate (n : ℕ) (x : Seq) (i : ℤ) : S^[n] x i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change S^[n] x (i+1) = _
    rw [ih]
    congr 1
    omega

theorem digit_iterate (n : ℕ) (x : Seq) : digit (S^[n] x) = x (n:ℤ) := by
  simp [digit, coord_iterate]

def blockH (μ : Measure Seq) (n : ℕ) :=
  PrefixTree.H (fun i => μ.real {x | U S digit n x = i})
def high (μ : Measure Seq) (h : ℝ) : Prop := ∀ n : ℕ, (n:ℝ)*h ≤ blockH μ n
def legal (M : Marking) (μ : Measure Seq) : Prop :=
  MeasurePreserving S μ μ ∧ Admissible μ S digit M

#print axioms S_cont
#print axioms digit_iterate
#print axioms blockH
#print axioms legal
end PathSource
