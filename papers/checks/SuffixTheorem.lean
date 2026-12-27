import ArithmeticClosure
import SieveLimit
import SieveStrict
import RelativeDecrease
import RealCutoff
import RootDichotomy

/-!
# The decimal suffix theorem

The count uses all nonempty suffixes, including the whole number.
No irreducibility, extraction, or assembly assumption remains.
-/
open DecimalTransfer ActualDigits PathSource Filter Finset
open scoped Topology
noncomputable section
namespace SuffixTheorem

/- Statement in terms of the decimal interval and the Mathlib prime predicate. -/
open scoped Classical in
theorem explicit_main :
    Tendsto (fun n : ℕ => Real.log (1 + (↑((range (10^n)).filter (fun x =>
      10^(n-1) ≤ x ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → Nat.Prime (x % 10^j))).card : ℝ)) / (n:ℝ))
      atTop (𝓝 0) :=
  Assembly.log_count

theorem prime_suffix_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (decimalCount n : ℝ) ≤ C * (1+ε)^n :=
  SieveReduction.real_count Assembly.complete ε hε

theorem cumulative_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (cumulativeCount n : ℝ) ≤ C * (1+ε)^n :=
  SieveReduction.real_cumulative Assembly.complete ε hε

theorem cutoff :
    Tendsto (fun x : ℝ => Real.log (1+(below x:ℝ))/Real.log x) atTop (𝓝 0) :=
  log_below Assembly.log_cumulative

theorem root :
    let r := limsup (fun n : ℕ => (decimalCount n:ℝ)^((n:ℝ)⁻¹)) atTop
    r ≤ 1 ∧ (suffixPrimes.Infinite → r = 1) ∧ (suffixPrimes.Finite → r = 0) :=
  decimal_root_dichotomy Assembly.log_count

variable (M : Marking) (S : ℕ → Finset ℕ) (inc : Monotone S)
    (ne : ∀ i, (S i).Nonempty) (ok : ∀ i, ∀ p ∈ S i, M.A p = true)
    (exhaust : ∀ p, M.A p = true → ∃ i, p ∈ S i)

def radius (i : ℕ) := (spectralRadius ℂ (sieveOfSet M (S i) (ne i) (ok i)).unitMatrix).toReal

include inc exhaust
theorem graphs :
    let r := radius M S ne ok
    Antitone r ∧ Tendsto r atTop (𝓝 1) ∧ ∀ i, 1 < r i := by
  obtain ⟨anti,lim⟩ := finite_radius_limit M S inc ne ok exhaust (Assembly.assembly M)
  exact ⟨anti,lim,fun i => (sieveOfSet M (S i) (ne i) (ok i)).one_lt_radius⟩

theorem below_four : ∃ i, radius M S ne ok i < 4 :=
  ((graphs M S inc ne ok exhaust).2.1.eventually_lt_const (by norm_num : (1:ℝ) < 4)).exists

theorem relative :
    let r := radius M S ne ok
    let d := fun i => (r i - r (i+1))/(r i - 1)
    (∀ i, 0 ≤ d i ∧ d i < 1) ∧
    (∀ n, ∏ i ∈ range n, (1 - d i) = (r n - 1)/(r 0 - 1)) ∧
    Tendsto (fun n => ∏ i ∈ range n, (1 - d i)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ i ∈ range n, d i) atTop atTop := by
  obtain ⟨a,t,h⟩ := graphs M S inc ne ok exhaust
  exact ⟨RelativeDecrease.bounds _ a h, RelativeDecrease.telescope _ h,
    RelativeDecrease.product_limit _ h t, RelativeDecrease.sums_diverge _ a h t⟩

#print axioms explicit_main
#print axioms prime_suffix_bound
#print axioms cumulative_bound
#print axioms cutoff
#print axioms root
#print axioms graphs
#print axioms below_four
#print axioms relative
end SuffixTheorem
