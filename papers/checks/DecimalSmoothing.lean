import WordSmoothing
import GridTransfer

/-!
# Decimal specialization and the coefficient estimate in the sieve

The exponent 3/4 is exactly the one used by the sieve. A single family
of normalized trimmed laws supplies all sufficiently long block lengths
simultaneously. The coefficient is the actual finite integer convolution.
-/
open Smoothing Real Filter Finset
open scoped Topology
noncomputable section
namespace DecimalSmoothing
abbrev Source := ∀ n, WordLaw 10 n
abbrev ten : 2 ≤ (10 : ℕ) := by decide
abbrev exponent : ℝ := 3/4

variable (P : Source) (v : ℝ)

def block (n : ℕ) : FourierBlocks.Law :=
  ((P n).tree ten).decimalLaw ((P n).safe ten exponent v) ((P n).mass_pos ten)

theorem width (n : ℕ) : (block P v n).width = n := rfl

theorem coefficient {k : ℕ} (hk : 0 < k) (n : ℕ) (i : Fin (k * 10^n)) :
    (block P v n).coefficient hk i = (P n).sumProb ten exponent v k i.val :=
  ((P n).tree ten).decimal_coefficient _ _ hk i

def Atoms (n k : ℕ) (hk : 0 < k) :=
  ∀ i, (block P v n).coefficient hk i ≤
    exp (-(3/4 * (((block P v n).width : ℝ) * log 10)))

theorem atoms {k : ℕ} (h : Smooth ten P exponent v k) :
    ∀ᶠ n in atTop, Atoms P v n k h.positive := by
  filter_upwards [h.bound] with n hn
  intro i
  exact (coefficient P v h.positive n i).le.trans (hn i.val)

theorem lemma_two (hv : 0 < v) (h : Retains ten P exponent v) :
    ∃ k : ℕ, ∃ hk : 0 < k,
      Tendsto (fun n => (P n).mass ten exponent v) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, Atoms P v n k hk := by
  obtain ⟨k, hs⟩ := smooth ten P (by unfold exponent; norm_num : (0:ℝ) < exponent)
    (by unfold exponent; norm_num : exponent < 1) hv h
  exact ⟨k, hs.positive, hs.limit, atoms P v hs⟩

/-- This interface asks only for the exact identification of a power
sum with its reduced sample family and the size of the denominators. -/
structure Sampling (B : FourierBlocks.Law) (X : ℝ) (r k : ℕ) (total : ℝ) where
  size : ℕ
  M : ℕ
  samples : RationalGrid.Samples (Fin size) M
  match_total : total = samples.total B k
  limit : (M : ℝ)^2 ≤ 16 * X^r

def spectrum {n k r : ℕ} {X total : ℝ} {hk : 0 < k} (atn : Atoms P v n k hk)
    (A : Sampling (block P v n) X r k total) :
    GridTransfer.Spectrum (block P v n) X r k total where
  size := A.size
  M := A.M
  samples := A.samples
  match_total := A.match_total
  limit := A.limit
  positive := hk
  atom := atn

#print axioms coefficient
#print axioms atoms
#print axioms lemma_two
#print axioms spectrum
end DecimalSmoothing
