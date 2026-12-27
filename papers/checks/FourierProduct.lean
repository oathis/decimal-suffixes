import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier product and large-sieve arithmetic, Section 6

The first part proves the finite permutation estimate needed for the 2k
copies. The Fourier transform's factorization, absolute-value bounds and
frequency permutations are specified as inputs. The second part starts
from the large-sieve inequality before simplification and a coefficient
energy estimate. The large sieve and the smoothing lemma are external.
-/
noncomputable section
namespace FourierProduct
open Finset

section Products
variable {J A : Type} [Fintype J] [Fintype A]

/-- The ordered product is bounded by the mean of the n-th powers.
Multiplication by n also covers the empty product without division. -/
theorem pointwise (v : J → ℝ) (nn : ∀ j, 0 ≤ v j) :
    (Fintype.card J : ℝ) * ∏ j, v j ≤ ∑ j, v j ^ Fintype.card J := by
  classical
  by_cases zero : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := zero
    rw [prod_eq_zero (mem_univ j) hj, mul_zero]
    exact sum_nonneg (fun j _ => pow_nonneg (nn j) _)
  have pos (j : J) : 0 < v j :=
    lt_of_le_of_ne (nn j) (fun h => zero ⟨j, h.symm⟩)
  let n := Fintype.card J
  let P := ∏ j, v j
  have hP : 0 < P := prod_pos (fun j _ => pos j)
  have ratios (j) : 0 < (v j)^n / P := div_pos (pow_pos (pos j) n) hP
  have sumzero : ∑ j, Real.log ((v j)^n / P) = 0 := by
    rw [← Real.log_prod (fun j _ => (ratios j).ne'), prod_div_distrib, prod_pow,
      prod_const, card_univ]
    exact (congrArg Real.log (div_self (pow_pos hP n).ne')).trans Real.log_one
  have step (j) : P * Real.log ((v j)^n / P) ≤ (v j)^n - P := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ratios j)) hP.le
    rw [mul_sub, mul_div_cancel₀ _ hP.ne', mul_one] at h
    exact h
  have agg := sum_le_sum (s := univ) (fun j _ => step j)
  rw [← mul_sum, sumzero, mul_zero, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at agg
  exact sub_nonneg.mp agg

/-- The permutations can differ independently for each factor. -/
theorem holder (B : A → ℝ) (σ : J → Equiv.Perm A)
    (b : J → A → ℝ) (nn : ∀ a, 0 ≤ B a)
    (perm : ∀ j a, b j a = B (σ j a)) :
    ∑ a, ∏ j, b j a ≤ ∑ a, B a ^ Fintype.card J := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    simp only [univ_eq_empty, prod_empty, Fintype.card_eq_zero, pow_zero]
    exact le_refl _
  | inr h =>
    have hn : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_mul_le_mul_left _ hn
    rw [mul_sum]
    have each (a) := pointwise (fun j => b j a) (fun j => (perm j a).symm ▸ nn (σ j a))
    refine (sum_le_sum (fun a _ => each a)).trans ?_
    rw [sum_comm]
    have reindex (j) : ∑ a, b j a ^ Fintype.card J = ∑ a, B a ^ Fintype.card J := by
      simp only [perm]
      exact Equiv.sum_comp (σ j) (fun a => B a ^ Fintype.card J)
    simp only [reindex, sum_const, nsmul_eq_mul, card_univ]
    exact le_refl _

/-- With J = Fin (2*k), B(a) = |F_j(a/q)| and each shifted frequency
a permutation of reduced residues, the left side is the sum of absolute
values for the concatenated transform. Further factors can be discarded. -/
theorem concatenate {I : Type} [Fintype I] (k : ℕ) (B : A → ℝ)
    (σ : Fin (2*k) → Equiv.Perm A) (rest : I → A → ℝ) (U : A → ℝ)
    (nn : ∀ a, 0 ≤ B a) (other : ∀ i a, 0 ≤ rest i a ∧ rest i a ≤ 1)
    (factor : ∀ a, U a ≤ (∏ j, B (σ j a)) * ∏ i, rest i a) :
    ∑ a, U a ≤ ∑ a, B a ^ (2*k) := by
  have core := holder B σ (fun j a => B (σ j a)) nn (fun _ _ => rfl)
  rw [Fintype.card_fin] at core
  refine le_trans ?_ core
  apply sum_le_sum
  intro a _
  apply (factor a).trans
  apply mul_le_of_le_one_right (prod_nonneg (fun j _ => nn (σ j a)))
  classical
  have aux (s : Finset I) : ∏ i ∈ s, rest i a ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]
    | @insert i s hi ih =>
      rw [prod_insert hi]
      exact (mul_le_of_le_one_right (other i a).1 ih).trans (other i a).2
  exact aux univ

end Products

/-- The common bound for the sums over primes and over ordered distinct
pairs. The constant c can be the large-sieve constant 4π. -/
def budget (k : ℕ) (c : ℝ) := 2 * (16 + 10 * c * (k : ℝ))

def ell (X : ℝ) (j : ℕ) : ℕ := ⌈(j:ℝ) * Real.log X / Real.log 10⌉₊

theorem ceiling {X : ℝ} (hx : 1 ≤ X) (j : ℕ) :
    (j:ℝ) * Real.log X ≤ (ell X j : ℝ) * Real.log 10 ∧
    (ell X j : ℝ) * Real.log 10 ≤ (j:ℝ) * Real.log X + Real.log 10 := by
  have t : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have u := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Real.log_nonneg hx)
  unfold ell
  constructor
  · exact (div_le_iff₀ t).mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg u t.le)).le t.le
    rw [add_mul, div_mul_cancel₀ _ t.ne', one_mul] at h
    exact h

theorem window {X : ℝ} (hx : 1 ≤ X) (j : ℕ) :
    X^j ≤ (10:ℝ)^ell X j ∧ (10:ℝ)^ell X j ≤ 10 * X^j := by
  have ten : 0 < (10:ℝ) := by norm_num
  have x := zero_lt_one.trans_le hx
  rw [← Real.log_le_log_iff (pow_pos x _) (pow_pos ten _),
    ← Real.log_le_log_iff (pow_pos ten _) (mul_pos ten (pow_pos x _)),
    Real.log_mul ten.ne' (pow_pos x _).ne', Real.log_pow, Real.log_pow,
    add_comm (Real.log 10)]
  exact ceiling hx j

theorem energy_of_max {I : Type} [Fintype I] (u : I → ℝ) {cap : ℝ}
    (pos : 0 ≤ cap) (nn : ∀ i, 0 ≤ u i) (mass : ∑ i, u i ≤ 1)
    (bound : ∀ i, u i ≤ cap) : ∑ i, u i ^ 2 ≤ cap := by
  calc
    _ ≤ ∑ i, u i * cap := sum_le_sum (fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (bound i) (nn i))
    _ ≤ cap := by rw [← sum_mul]; exact mul_le_of_le_one_left pos mass

/-- The inputs are the unscaled large-sieve inequality, inverse spacing,
frequency count D and coefficient energy at a single dyadic scale.
Here D is an upper cutoff on the coefficient index, not a dimension. -/
structure Sieve (X : ℝ) (j : ℕ) (total : ℝ) (k : ℕ) (c : ℝ) where
  D : ℕ
  inverse : ℝ
  energy : ℝ
  large : 1 ≤ X
  constant : 0 ≤ c
  nonneg : 0 ≤ energy
  spacing : inverse ≤ 16 * X ^ j
  degree : D ≤ k * 10 ^ ell X j
  smooth : energy ≤ Real.exp (-(3/4 * ((ell X j : ℝ) * Real.log 10)))
  sieve : total ≤ (inverse + c * D) * energy

namespace Sieve
variable {X total c : ℝ} {j k : ℕ}

/-- Build the energy estimate from the maximum atom of the k-fold sum.
The convolution, the atom bound in (4) and the large sieve itself still
need to be supplied. -/
def of_coefficients {I : Type} [Fintype I] (u : I → ℝ)
    (D : ℕ) (inverse : ℝ) (hx : 1 ≤ X) (hc : 0 ≤ c)
    (hinv : inverse ≤ 16 * X ^ j) (hD : D ≤ k * 10 ^ ell X j)
    (nn : ∀ i, 0 ≤ u i) (mass : ∑ i, u i ≤ 1)
    (atom : ∀ i, u i ≤ Real.exp (-(3/4 * ((ell X j : ℝ) * Real.log 10))))
    (ls : total ≤ (inverse + c * D) * ∑ i, u i ^ 2) : Sieve X j total k c where
  D := D
  inverse := inverse
  energy := ∑ i, u i ^ 2
  large := hx
  constant := hc
  nonneg := sum_nonneg (fun _ _ => sq_nonneg _)
  spacing := hinv
  degree := hD
  smooth := energy_of_max u (Real.exp_pos _).le nn mass atom
  sieve := ls

theorem raw (H : Sieve X j total k c) :
    total ≤ (16 + 10 * c * (k : ℝ)) * Real.exp ((j : ℝ) * Real.log X / 4) := by
  have hx := zero_lt_one.trans_le H.large
  have d : (H.D : ℝ) ≤ k * ((10:ℝ)^ell X j) := by exact_mod_cast H.degree
  have d' := d.trans (mul_le_mul_of_nonneg_left (window H.large j).2 (Nat.cast_nonneg _))
  have hsum : H.inverse + c * H.D ≤ (16 + 10*c*(k:ℝ)) * X^j := by
    apply (add_le_add H.spacing (mul_le_mul_of_nonneg_left d' H.constant)).trans
    exact le_of_eq (by ring)
  have hp : 0 ≤ 16 + 10*c*(k:ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) H.constant) (Nat.cast_nonneg _))
  have bound : H.energy ≤ Real.exp (-(3/4 * ((j:ℝ) * Real.log X))) :=
    H.smooth.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (ceiling H.large j).1 (by norm_num))))
  have prod := mul_le_mul hsum bound H.nonneg (mul_nonneg hp (pow_pos hx _).le)
  apply H.sieve.trans
  apply prod.trans
  have eq : X^j = Real.exp ((j:ℝ) * Real.log X) := by
    rw [Real.exp_natCast_mul, Real.exp_log hx]
  rw [mul_assoc, eq, ← Real.exp_add,
    show (j:ℝ) * Real.log X + -(3/4 * ((j:ℝ) * Real.log X)) =
      (j:ℝ) * Real.log X / 4 by ring]

theorem single (H : Sieve X 2 total k c) :
    total ≤ budget k c * Real.exp (Real.log X / 2) := by
  have h := H.raw
  rw [Nat.cast_ofNat, show 2*Real.log X/4 = Real.log X / 2 by ring] at h
  have hp : 0 ≤ 16 + 10*c*(k:ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) H.constant) (Nat.cast_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp one_le_two) (Real.exp_pos _).le)

theorem double (H : Sieve X 4 total k c) : 2 * total ≤ budget k c * X := by
  have h := H.raw
  rw [Nat.cast_ofNat, show 4*Real.log X/4 = Real.log X by ring,
    Real.exp_log (zero_lt_one.trans_le H.large)] at h
  unfold budget
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

theorem ordered (H : Sieve X 4 total k c) : total ≤ budget k c * X := by
  have h := H.raw
  rw [Nat.cast_ofNat, show 4*Real.log X/4 = Real.log X by ring,
    Real.exp_log (zero_lt_one.trans_le H.large)] at h
  have hp : 0 ≤ 16 + 10*c*(k:ℝ) :=
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) H.constant) (Nat.cast_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp one_le_two)
    (zero_le_one.trans H.large))

end Sieve

#print axioms pointwise
#print axioms holder
#print axioms concatenate
#print axioms window
#print axioms energy_of_max
#print axioms Sieve.of_coefficients
#print axioms Sieve.raw
#print axioms Sieve.single
#print axioms Sieve.double
#print axioms Sieve.ordered
end FourierProduct
