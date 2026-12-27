import RationalGrid
import FourierRoot
import LargeSieveGrid
import ConvolutionCoeffs

/-!
# The large sieve on finite reduced rational samples

For arbitrary distinct reduced fractions u/p with p ≤ M we prove the
M² + 4πD estimate using only a finite grid and Parseval. The coefficient
vector of the convolution is constructed from an actual probability law.
The last interface still needs the atom bound and the algebraic matching
of the target sum to reduced rational samples.
-/
open FourierHit FourierBlocks LargeSieve Real
noncomputable section
namespace RationalGrid.Samples
variable {I : Type} [Fintype I] {M : ℕ} (S : RationalGrid.Samples I M)

def evaluate {D : ℕ} (a : Fin D → ℂ) (i : I) :=
  ∑ j, a j * (root (S.p i) ^ j.val) ^ S.u i

theorem large_sieve {D : ℕ} (a : Fin D → ℂ) :
    ∑ i, ‖S.evaluate a i‖^2 ≤ ((M : ℝ)^2 + 4 * π * D) * energy a := by
  let L := width M D
  let Q := L * M^2
  have hp : 0 < Q := Nat.mul_pos (positive D) (pow_pos S.pos 2)
  have ht : ∀ t ∈ ({0} : Finset ℕ), t < Q := by simpa using hp
  let R := Target.canonical Q hp {0} (Finset.singleton_nonempty _) ht
  have near : ‖R.ζ-1‖ ≤ 2 * π / (Q : ℝ) :=
    Target.canonical_near_sharp Q hp {0} (Finset.singleton_nonempty _) ht
  have h := LargeSieve.bound R a (S.start D) (positive D) (S.fits D)
    (S.injective D) (fine D S.pos) (mul_pos two_pos pi_pos) near
  have eq : ∀ i, signal R a (S.start D i) = S.evaluate a i := by
    intro i
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (a j * ·) (root_freq hp ((Nat.zero_le _).trans_lt (S.below i))
      (S.spec D i) j.val)
  have ratio : (R.q : ℝ) / (width M D : ℝ) = (M : ℝ)^2 := by
    change (↑(width M D * M^2 : ℕ) : ℝ) / _ = _
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (Nat.cast_pos.mpr (positive D)).ne']
  simp only [eq, ratio, show 2 * (2 * π) = 4 * π by ring] at h
  exact h

variable (P : Law) {k : ℕ}

def total (k : ℕ) := ∑ i, ‖S.evaluate (fun x => (P.p x : ℂ)) i‖ ^ (2*k)

theorem convolution (hk : 0 < k) :
    S.total P k ≤ ((M : ℝ)^2 + 4 * π * (↑(k * 10^P.width : ℕ) : ℝ)) *
      ∑ i, P.coefficient hk i ^ 2 := by
  let D := k * 10^P.width
  let Q := width M D * M^2
  have hp : 0 < Q := Nat.mul_pos (positive D) (pow_pos S.pos 2)
  have ht : ∀ t ∈ ({0} : Finset ℕ), t < Q := by simpa using hp
  let R := Target.canonical Q hp {0} (Finset.singleton_nonempty _) ht
  have eq (i : I) (j : ℕ) : R.freq (S.start D i) j = (root (S.p i) ^ j) ^ S.u i :=
    root_freq hp ((Nat.zero_le _).trans_lt (S.below i)) (S.spec D i) j
  have e (i : I) : ‖S.evaluate (fun u => (P.coefficient hk u : ℂ)) i‖^2 =
      ‖S.evaluate (fun x => (P.p x : ℂ)) i‖^(2*k) := by
    simpa only [evaluate, eq] using P.grid_sample hk R (S.start D i)
  have h := S.large_sieve (fun u => (P.coefficient hk u : ℂ))
  simp only [e, energy, P.grid_energy hk] at h
  exact h

def coefficients {X : ℝ} {r : ℕ} (hk : 0 < k)
    (hw : P.width = FourierProduct.ell X r) (hx : 1 ≤ X)
    (spacing : (M : ℝ)^2 ≤ 16 * X^r)
    (atom : ∀ i, P.coefficient hk i ≤ Real.exp (-(3/4 * ((P.width : ℝ) * Real.log 10)))) :
    SieveFourier.Coefficients X (4 * π) r k (S.total P k) :=
  P.sieve hk hw hx (mul_nonneg (by norm_num) pi_pos.le) _ spacing atom (S.convolution P hk)

#print axioms large_sieve
#print axioms convolution
#print axioms coefficients
end RationalGrid.Samples
