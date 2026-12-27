import FourierData
import FourierProduct

/-!
# From Fourier products and the large sieve to equation (7)

The identity for each concatenated transform, including the permutations
of its retained factors, is a hypothesis at the level of complex numbers.
The other factors are bounded by one. We sum the resulting 2k-th powers,
once for single targets and once for distinct target pairs. The pair
large-sieve input uses one half of the sum over the two orders. Thus no
factor of two is suppressed. A coefficient vector, maximum-atom estimate,
spacing and the large-sieve inequality are supplied in each case.

No estimate for the post-concatenation sum of absolute coefficients,
single or paired hit probabilities, second moment or KL divergence is an
input to the final theorem.
-/
noncomputable section
namespace SieveFourier
open SieveConclusion BlockTransfer Finset
open FourierHit (Target avg)
open PairMoments (weight mass mass_nn)
open FourierProduct (ell budget)

/-- u ranges over the nonzero modes, or over pairs of nonzero modes. The
factor M is the mass of the retained history in the reference law. -/
structure Factors {I : Type} [Fintype I] (k : ℕ) (M : ℝ) (u : I → ℂ) where
  F : I → ℂ
  shift : Fin (2*k) → Equiv.Perm I
  other : Fin (2*k) → I → ℂ
  contraction : ∀ i x, ‖other i x‖ ≤ 1
  identity : ∀ x, u x =
    (M : ℂ) * ((∏ i, F (shift i x)) * ∏ i, other i x)

namespace Factors
variable {I : Type} [Fintype I] {k : ℕ} {M : ℝ} {u : I → ℂ} (A : Factors k M u)

def power := ∑ x, ‖A.F x‖ ^ (2*k)

theorem bound (hM : 0 ≤ M) : ∑ x, ‖u x‖ ≤ M * A.power := by
  let a := fun x => (∏ i, ‖A.F (A.shift i x)‖) * ∏ i, ‖A.other i x‖
  have each (x : I) : ‖u x‖ = M * a x := by
    rw [A.identity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM,
      norm_mul, norm_prod, norm_prod]
  have sum := FourierProduct.concatenate k (fun x => ‖A.F x‖) A.shift
    (fun i x => ‖A.other i x‖) a (fun x => norm_nonneg _)
    (fun i x => ⟨norm_nonneg _, A.contraction i x⟩) (fun x => le_refl _)
  simp only [each, ← mul_sum]
  exact mul_le_mul_of_nonneg_left sum hM

end Factors

/-- The nonnegative coefficients represent the k-fold integer sum.
Here γ is the analytic constant in the large-sieve estimate. -/
structure Coefficients (X γ : ℝ) (j k : ℕ) (total : ℝ) where
  D : ℕ
  a : Fin D → ℝ
  inverse : ℝ
  large : 1 ≤ X
  constant : 0 ≤ γ
  spacing : inverse ≤ 16 * X^j
  degree : D ≤ k * 10 ^ ell X j
  nn : ∀ i, 0 ≤ a i
  mass : ∑ i, a i ≤ 1
  atom : ∀ i, a i ≤ Real.exp (-(3/4 * ((ell X j : ℝ) * Real.log 10)))
  sieve : total ≤ (inverse + γ * D) * ∑ i, a i ^ 2

def Coefficients.estimate {X γ total : ℝ} {j k : ℕ} (H : Coefficients X γ j k total) :
    FourierProduct.Sieve X j total k γ :=
  FourierProduct.Sieve.of_coefficients H.a H.D H.inverse H.large H.constant
    H.spacing H.degree H.nn H.mass H.atom H.sieve

variable {n : ℕ} {W : Words n} {h : Fin W.histories}
  {X β c γ : ℝ} {k : ℕ}

def linear (W : Words n) (h : Fin W.histories) (U : Fin W.count → ℕ)
    (R : Target) (j : ↥R.modes) : ℂ :=
  avg (FourierData.fiber W h) (weight W) (fun i => R.freq j.val (U i))

def double (W : Words n) (h : Fin W.histories) (U : Fin W.count → ℕ)
    (R S : Target) (a : ↥R.modes × ↥S.modes) : ℂ :=
  avg (FourierData.fiber W h) (weight W)
    (fun i => R.freq a.1.val (U i) * S.freq a.2.val (U i))

theorem linear_sum (U : Fin W.count → ℕ) (R : Target) :
    ∑ j, ‖linear W h U R j‖ =
      FourierHit.spectrum (FourierData.fiber W h) (weight W) U R :=
  sum_coe_sort R.modes (fun j =>
    ‖avg (FourierData.fiber W h) (weight W) (fun i => R.freq j (U i))‖)

theorem double_sum (U : Fin W.count → ℕ) (R S : Target) :
    ∑ a, ‖double W h U R S a‖ =
      FourierHit.mixed (FourierData.fiber W h) (weight W) U R S := by
  rw [Fintype.sum_prod_type]
  let f := fun j l => ‖avg (FourierData.fiber W h) (weight W)
    (fun i => R.freq j (U i) * S.freq l (U i))‖
  have e (j : ↥R.modes) :
      ∑ l, ‖double W h U R S (j,l)‖ = ∑ l ∈ S.modes, f j.val l :=
    sum_coe_sort S.modes (f j.val)
  simp only [e]
  exact sum_coe_sort R.modes (fun j => ∑ l ∈ S.modes, f j l)

/-- k is the number of summands in the smoothing lemma. The paper's
retained word law has 4k future blocks. Only their factorization and the
other listed properties are needed below. -/
structure Hits (W : Words n) (h : Fin W.histories) (X β c γ : ℝ) (k : ℕ) where
  m : ℕ
  positive : 0 < m
  U : Fin W.count → ℕ
  target : Fin m → Target
  R : ℝ
  cap : ∀ j, (target j).b ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, (target j).hit (U i)
  density : c * X ≤ (m : ℝ) * (Real.log X)^2
  cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X
  one : ∀ j, Factors k (mass W h) (linear W h U (target j))
  two : ∀ j l, j ≠ l → Factors k (mass W h) (double W h U (target j) (target l))
  first : Coefficients X γ 2 k (∑ j, (one j).power)
  second : Coefficients X γ 4 k
    ((∑ j, ∑ l, if ne : j ≠ l then (two j l ne).power else 0) / 2)

namespace Hits
variable (V : Hits W h X β c γ k)

theorem linear_bound :
    ∑ j, FourierData.singles W h V.U V.target j ≤
      mass W h * (budget k γ * Real.exp (Real.log X / 2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left V.first.estimate.single (mass_nn W h))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  unfold FourierData.singles
  rw [← linear_sum]
  exact (V.one j).bound (mass_nn W h)

theorem pair_bound :
    ∑ j, ∑ l, FourierData.pairs W h V.U V.target j l ≤
      mass W h * (budget k γ * X) := by
  have two := V.second.estimate.double
  rw [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] at two
  refine le_trans ?_ (mul_le_mul_of_nonneg_left two (mass_nn W h))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  by_cases ne : j ≠ l
  · rw [FourierData.pairs, ite_eq_right ne, dite_eq_left ne, ← double_sum]
    exact (V.two j l ne).bound (mass_nn W h)
  · simp [FourierData.pairs, not_not.mp ne]

def fourier : FourierData.Hits W h X β c (budget k γ) where
  m := V.m
  positive := V.positive
  U := V.U
  target := V.target
  R := V.R
  cap := V.cap
  score := V.score
  density := V.density
  cutoff := V.cutoff
  one := V.linear_bound
  two := V.pair_bound

end Hits

variable {D : Experiments ℝ}

/-- Source.k counts all future blocks. Here copies counts the factors of
the convolution. The relation follows the 2k + 2k split used in Section 6. -/
structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  β : ℝ
  γ : ℝ
  copies : ℕ
  blocks : k = 4 * copies
  cp : 0 < c
  gn : 0 ≤ γ
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits (words n w) h (X n) β c γ copies)

namespace Data

def fourier (A : Data D) : FourierData.Data D where
  toSource := A.toSource
  c := A.c
  K := budget A.copies A.γ
  β := A.β
  cp := A.cp
  kn := mul_nonneg zero_le_two (add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) A.gn) (Nat.cast_nonneg _)))
  small := A.small
  small' := A.small'
  room := A.room
  hits := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    refine ⟨n₀, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n hn w h high
    exact ⟨V.fourier⟩

theorem bad (A : Data D) : D.BadHistories := A.fourier.bad

end Data

#print axioms Factors.bound
#print axioms Coefficients.estimate
#print axioms linear_sum
#print axioms double_sum
#print axioms Hits.linear_bound
#print axioms Hits.pair_bound
#print axioms Data.bad

end SieveFourier
