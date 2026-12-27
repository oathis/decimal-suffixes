import FloorTails
import CircleProjection

/-!
# The actual tail process of a circle observation

At every point, the fractional remainder after j digits is the j-th
iterate of multiplication modulo one. The half-open convention gives
the strict endpoint bound at every stage, including boundary atoms.
The initial observation may be defined on a larger probability space.
-/
noncomputable section
open Finset MeasureTheory Filter CircleDigits CircleRefinement
open scoped Topology
namespace PrefixTree

variable {Θ : Type*} [MeasurableSpace Θ] {a : ℕ}

theorem circle_iterate (a j : ℕ) (x : Point) : orbit a x j = (times a)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [orbit, Function.iterate_succ_apply', ih]

theorem circle_digits (ha : 2 ≤ a) (j : ℕ) (x : Point) :
    (a:ℝ)^j * x.val = ((cell ha j x).val:ℝ) + ((times a)^[j] x).val := by
  have e := orbit_identity ha x j
  rw [Nat.cast_pow, circle_iterate] at e
  exact e

theorem circle_meas (ha : 2 ≤ a) (X : Θ → Point) (hX : Measurable X) (n : ℕ) :
    Measurable (fun θ => cell ha n (X θ)) :=
  (continuous_symbol ha n).measurable.comp ((measurable_encode ha).comp hX)

theorem circle_tail_meas (a : ℕ) (X : Θ → Point) (hX : Measurable X) (j : ℕ) :
    Measurable (fun θ => ((times a)^[j] (X θ)).val) :=
  measurable_subtypeVal.comp (((measurable_times a).iterate j).comp hX)

def FullMoments.ofCircle (κ : Measure Θ) (ha : 2 ≤ a)
    (p : ∀ n, Fin (a^n) → ℝ) (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
    (X : Θ → Point) (hX : Measurable X) (m1 m2 : ℕ → Θ → ℝ) (f1 f2 : ℕ → ℕ → ℝ)
    (test1 : ∀ j (W : ℕ → ℝ),
      (∫ θ, W (cell ha j (X θ)).val * f1 j (cell ha j (X θ)).val ∂κ) =
        ∫ θ, W (cell ha j (X θ)).val * ((times a)^[j] (X θ)).val ∂κ)
    (test2 : ∀ j (W : ℕ → ℝ),
      (∫ θ, W (cell ha j (X θ)).val * f2 j (cell ha j (X θ)).val ∂κ) =
        ∫ θ, W (cell ha j (X θ)).val * ((times a)^[j] (X θ)).val^2 ∂κ)
    (limit1 : Tendsto (fun j =>
      ∫ θ, |m1 j θ - f1 j (cell ha j (X θ)).val| ∂κ) atTop (𝓝 0))
    (limit2 : Tendsto (fun j =>
      ∫ θ, |m2 j θ - f2 j (cell ha j (X θ)).val| ∂κ) atTop (𝓝 0)) :
    FullMoments κ ha p nn tot (fun n θ => cell ha n (X θ)) m1 m2 :=
  FullMoments.ofDigits κ ha p nn tot (fun n θ => cell ha n (X θ))
    (fun j θ => ((times a)^[j] (X θ)).val) m1 m2 (circle_tail_meas a X hX)
    (fun j => Eventually.of_forall (fun θ => ((times a)^[j] (X θ)).property))
    (fun j => Eventually.of_forall (fun θ => circle_digits ha j (X θ)))
    f1 f2 test1 test2 limit1 limit2

#print axioms circle_digits
#print axioms circle_meas
#print axioms FullMoments.ofCircle
end PrefixTree
