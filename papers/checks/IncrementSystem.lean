import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-! Finite product laws for a fixed history. -/

noncomputable section
namespace Increment

structure System (T : ℕ) (X : Type) [Fintype X] where
  large : 2 ≤ T
  p : Fin (T^2) → X → ℝ
  Z : Fin (T^2) → X → ℝ
  nn : ∀ i x, 0 ≤ p i x
  mass : ∀ i, ∑ x, p i x = 1
  center : ∀ i, ∑ x, p i x * Z i x = 0
  width : ∀ i x y, |Z i x - Z i y| ≤ 1 / (T : ℝ)

namespace System
variable {T : ℕ} {X : Type} [Fintype X] (S : System T X)

def prob (w : Fin (T^2) → X) : ℝ := ∏ i, S.p i (w i)

def D (w : Fin (T^2) → X) : ℝ := ∑ i, S.Z i (w i)

theorem prob_nn (w : Fin (T^2) → X) : 0 ≤ S.prob w :=
  Finset.prod_nonneg fun i _ => S.nn i (w i)

theorem prob_one : ∑ w, S.prob w = 1 := by
  unfold prob
  rw [← Fintype.prod_sum]
  simp [S.mass]

end System
end Increment
#print axioms Increment.System.prob_one
