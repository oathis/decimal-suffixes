import CircleProjection
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Reading a stationary digit process in reverse order

At time n the past stream starts with the digits seen at n−1, n−2, ….
Its n-digit prefix therefore has exactly the ordinary integer value in
which the observation at time i has weight a^i. This identity is
pointwise, before imposing an invariant law or excluding endpoints.
-/

open CircleDigits CircleRefinement MeasureTheory SymbolicCarries Filter Finset
noncomputable section
namespace DigitReversal

variable {a : ℕ} {Θ : Type*} [MeasurableSpace Θ] (T : Θ ≃ᵐ Θ) (D : Θ → Fin a)

def past (θ : Θ) : Digits a := fun i => D ((T.symm)^[i+1] θ)

theorem past_shift (θ : Θ) : past T D (T.symm θ) = shift (past T D θ) := by
  funext i
  exact congrArg D (Function.iterate_succ_apply T.symm (i+1) θ).symm

theorem past_first (θ : Θ) : past T D (T θ) 0 = D θ :=
  congrArg D (T.symm_apply_apply θ)

theorem past_advance (θ : Θ) : shift (past T D (T θ)) = past T D θ := by
  rw [← past_shift, T.symm_apply_apply]

theorem past_measurable (hD : Measurable D) : Measurable (past T D) :=
  Measurable.of_eval fun i => hD.comp (T.symm.measurable.iterate (i+1))

theorem past_coordinate (n i : ℕ) (hi : i < n) (θ : Θ) :
    past T D ((T^[n]) θ) i = D ((T^[n - 1 - i]) θ) := by
  have hleft : Function.LeftInverse T.symm T := T.symm_apply_apply
  have he : (T^[n]) θ = (T^[i+1]) ((T^[n-1-i]) θ) := by
    rw [← Function.iterate_add_apply, show i+1+(n-1-i) = n by omega]
  rw [past, he, hleft.iterate (i+1) _]

def U (n : ℕ) (θ : Θ) : Fin (a ^ n) :=
  symbol n (past T D ((T^[n]) θ))

theorem U_val (n : ℕ) (θ : Θ) :
    (U T D n θ).val = ∑ i ∈ range n, (D ((T^[i]) θ)).val * a ^ i := by
  induction n with
  | zero => simp [U, symbol, trunc]
  | succ n ih =>
    change trunc (past T D ((T^[n+1]) θ)) (n+1) = _
    rw [Function.iterate_succ_apply', trunc_shift, past_first, past_advance, sum_range_succ]
    change _ + (U T D n θ).val = _
    rw [ih, add_comm, mul_comm (a ^ n)]

theorem U_measurable (ha : 2 ≤ a) (hD : Measurable D) (n : ℕ) :
    Measurable (U T D n) :=
  (continuous_symbol ha n).measurable.comp
    ((past_measurable T D hD).comp (T.measurable.iterate n))

theorem U_eq_iff (ha : 2 ≤ a) (n : ℕ) (θ ω : Θ) :
    U T D n θ = U T D n ω ↔ ∀ i < n, D ((T^[i]) θ) = D ((T^[i]) ω) := by
  rw [U, U, symbol_eq ha]
  constructor
  · intro h i hi
    have hi' : n - 1 - i < n := by omega
    have he := h (n-1-i) hi'
    rw [past_coordinate T D n _ hi', past_coordinate T D n _ hi',
      show n-1-(n-1-i) = i by omega] at he
    exact he
  · intro h i hi
    rw [past_coordinate T D n _ hi, past_coordinate T D n _ hi]
    exact h _ (by omega)

#print axioms past_shift
#print axioms past_coordinate
#print axioms U_val
#print axioms U_measurable
#print axioms U_eq_iff

end DigitReversal
