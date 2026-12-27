import SmoothParameters
import SmoothOffsets
import IncrementSystem

/-!
# Predictable estimate for one generation of independent increments

Local is a reusable interface. Its proof for every finite system is
supplied in SmoothAnalytic, so it need not be assumed in the final bound.
-/
open Real Finset
noncomputable section
namespace Smoothing
variable {a b : ℕ} {s v : ℝ} {X : Type} [Fintype X]

def Local (a b : ℕ) (s v : ℝ) (X : Type) [Fintype X] :=
  ∀ S : Increment.System (a^b) X, ∀ bad : Bool,
    (bad = false → 4*v ≤ ∑ i, ∑ x, S.p i x * (S.Z i x)^2) →
    ∀ z : ℝ, Decay.factor S.prob S.D (↑(a^b : ℕ)) z ≤
      SmoothOffsets.factor (gain s) toll (log a) b bad * exp (-|z|)

theorem from_bounds (h : Ready a b s v)
    (H : ∀ S : Increment.System (a^b) X, ∀ t : ℝ, |t| ≤ (↑(a^b : ℕ) : ℝ) →
      ∑ w, S.prob w * exp (t * S.D w) ≤ exp (1 * t^2))
    (F : ∀ S : Increment.System (a^b) X,
      4*v ≤ ∑ i, ∑ x, S.p i x * (S.Z i x)^2 →
      ∀ t : ℝ, |t| ≤ (↑(a^b : ℕ) : ℝ) →
      ‖∑ w, (S.prob w : ℂ) * Complex.exp (Complex.I * ↑(t * S.D w))‖ ≤
        Real.exp (-(v * t ^ 2))) :
    Local a b s v X := by
  intro S bad good z
  have s0 := room h.gap
  have r1 : 1 ≤ moment s := le_add_of_nonneg_right (inv_pos.mpr s0).le
  have t1 : 1 ≤ (↑(a^b : ℕ) : ℝ) := r1.trans h.order
  have lg : log (↑(a^b : ℕ) : ℝ) = (b:ℝ)*log a := by rw [Nat.cast_pow, log_pow]
  cases bad with
  | true =>
    refine le_trans (Decay.broad _ _ S.prob_nn t1 (K := 1)
      (fun t ht => H S t (ht.trans t1)) z) ?_
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    simpa only [SmoothOffsets.factor, ite_true, lg, mul_assoc] using h.broad
  | false =>
    have small : Decay.Small S.prob S.D (↑(a^b : ℕ)) (FejerBall.C v) :=
      FejerBall.concentration _ _ S.prob_nn S.prob_one h.large h.variance (F S (good rfl))
    have rd : (moment s - 1) * slack s = 1 := by
      rw [moment, add_sub_cancel_left, inv_mul_cancel₀ s0.ne']
    have e := Decay.sharp S.prob S.D S.prob_nn t1 (FejerBall.C_pos h.variance)
      small r1 h.order rd s0.le (show gain s + 2*slack s ≤ 1 by rw [gain, sub_add_cancel])
      h.near h.far (fun t ht => H S t (ht.trans h.order)) z
    rw [lg] at e
    simpa [SmoothOffsets.factor, mul_assoc] using e

#print axioms from_bounds
end Smoothing
