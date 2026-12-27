import SuffixTheorem

/-! A concrete sequence of growing prime sets. Its initial set is {3}.
There is no effective bound here on the first cutoff with radius below 4. -/
open Filter Finset ActualDigits PathSource
open scoped Topology
noncomputable section
namespace SuffixTheorem

def all : Marking := all_primes.choose

theorem all_iff (p : ℕ) : all.A p = true ↔ p.Prime ∧ p.Coprime 10 :=
  all_primes.choose_spec p

def primes (i : ℕ) := (range (i+4)).filter fun p => all.A p = true

theorem mem_primes (p i : ℕ) :
    p ∈ primes i ↔ p < i+4 ∧ p.Prime ∧ p.Coprime 10 := by
  simp only [primes,mem_filter,mem_range,all_iff]

theorem inc : Monotone primes := fun _ _ le =>
  filter_subset_filter _ (range_mono (Nat.add_le_add_right le _))

theorem nonempty (i : ℕ) : (primes i).Nonempty :=
  ⟨3,(mem_primes _ _).mpr ⟨by omega,by decide,by decide⟩⟩

theorem marked (i : ℕ) (p : ℕ) (h : p ∈ primes i) : all.A p = true :=
  (mem_filter.mp h).2

theorem exhaust (p : ℕ) (hp : all.A p = true) : ∃ i, p ∈ primes i :=
  ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩⟩

def rho := radius all primes nonempty marked

theorem prime_limit : Antitone rho ∧ Tendsto rho atTop (𝓝 1) ∧ ∀ i, 1 < rho i :=
  graphs all primes inc nonempty marked exhaust

theorem prime_threshold (x : ℝ) (hx : 1 < x) : ∃ i, rho i < x :=
  (prime_limit.2.1.eventually_lt_const hx).exists

theorem prime_four : ∃ i, rho i < 4 := prime_threshold 4 (by norm_num)

theorem example_103 : DecimalTransfer.qualifies 3 103 := by
  refine ⟨by decide,by decide,?_⟩
  intro j h1 h2
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl <;> decide

#print axioms all_iff
#print axioms mem_primes
#print axioms prime_limit
#print axioms prime_threshold
#print axioms prime_four
#print axioms example_103
end SuffixTheorem
