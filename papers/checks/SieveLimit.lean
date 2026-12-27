import FiniteExhaustion
import SieveRadius

/-! Conditional on the arithmetic assembly step, the spectral radii for
the unit-vertex graphs are nonincreasing with limit one. -/
noncomputable section
namespace PathSource
open ActualDigits EntropyScales DecimalTransfer Filter Topology

theorem radius_antitone (G : ℕ → Sieve)
    (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q) :
    Antitone (fun i => (spectralRadius ℂ (G i).unitMatrix).toReal) := by
  intro i j hij
  simpa only [Sieve.unit_spectralRadius_eq_growth] using
    (Sieve.growth_project (nested i j hij))

theorem radius_limit (M : Marking) (G : ℕ → Sieve)
    (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q) (cover : Covers M G)
    (build : Assembly M) :
    Tendsto (fun i => (spectralRadius ℂ (G i).unitMatrix).toReal) atTop (𝓝 1) := by
  simpa only [Sieve.unit_spectralRadius_eq_growth] using growth_limit M G nested cover build

theorem padded_radius_limit (M : Marking) (G : ℕ → Sieve)
    (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q) (cover : Covers M G)
    (build : Assembly M) :
    Tendsto (fun i => (spectralRadius ℂ (G i).matrix).toReal) atTop (𝓝 1) := by
  simpa only [Sieve.spectralRadius_eq_growth] using growth_limit M G nested cover build

/-- The graph conclusion for an arbitrary nested exhaustion by finite
nonempty sets of marked primes, with the arithmetic assembly hypothesis. -/
theorem finite_radius_limit (M : Marking) (S : ℕ → Finset ℕ) (inc : Monotone S)
    (ne : ∀ i, (S i).Nonempty) (ok : ∀ i, ∀ p ∈ S i, M.A p = true)
    (exhaust : ∀ p, M.A p = true → ∃ i, p ∈ S i) (build : Assembly M) :
    let r := fun i => (spectralRadius ℂ (sieveOfSet M (S i) (ne i) (ok i)).unitMatrix).toReal
    Antitone r ∧ Tendsto r atTop (𝓝 1) := by
  let G := fun i => sieveOfSet M (S i) (ne i) (ok i)
  have nested := nested_products G S inc (fun _ => rfl)
  have cover := covers_products M G S inc (fun _ => rfl) exhaust
  exact ⟨radius_antitone G nested, radius_limit M G nested cover build⟩

#print axioms finite_radius_limit
#print axioms radius_antitone
#print axioms radius_limit
#print axioms padded_radius_limit

end PathSource
