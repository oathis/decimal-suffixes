import ScaleFacts
import WordProduct

/-! Simultaneous lower bounds and trimming estimates at both block widths. -/
open Finset DecimalSmoothing FourierProduct Filter
noncomputable section
namespace WordArrays

def windowLen (k : ℕ) (x : ℝ) := len k (ell x 2) (ell x 4)

theorem windowLen_sum (k x : ℕ) :
    ∑ j, windowLen k x j = VisitBounds.Dyadic.blockLength k x := by
  unfold windowLen
  rw [len_sum]
  norm_num [ell, VisitBounds.Dyadic.blockLength]

theorem long (k : ℕ) (X : ℕ → ℝ)
    (growth : ∀ M : ℝ, SieveConclusion.Eventually fun i => M ≤ X i) (m : ℕ) :
    SieveConclusion.Eventually fun i => ∀ j, m ≤ windowLen k (X i) j := by
  apply eventually_atTop.mp
  filter_upwards [(ell_grows X growth 2 (by decide)).eventually (eventually_ge_atTop m),
    (ell_grows X growth 4 (by decide)).eventually (eventually_ge_atTop m)] with i h₂ h₄
  intro j
  unfold windowLen len
  split
  · exact h₂
  · exact h₄

theorem loss_small (k : ℕ) (X : ℕ → ℝ)
    (growth : ∀ M : ℝ, SieveConclusion.Eventually fun i => M ≤ X i)
    (L : DecimalSmoothing.Source) (v : ℝ) (hv : 0 < v)
    (h : Smoothing.Retains ten L exponent v) :
    SieveConclusion.ArbitrarilySmall fun ε i =>
      ∀ j, 1 - (L (windowLen k (X i) j)).mass ten exponent v ≤ ε := by
  intro ε hε
  obtain ⟨_, hs⟩ := Smoothing.smooth ten L (by norm_num [exponent] : 0 < exponent)
    (by norm_num [exponent] : exponent < 1) hv h
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hs.limit.eventually_const_lt (sub_lt_self (1:ℝ) hε))
  obtain ⟨i, hi⟩ := long k X growth m
  refine ⟨i, fun n hn j => ?_⟩
  exact sub_le_comm.mp (hm _ (hi n hn j)).le

#print axioms windowLen_sum
#print axioms long
#print axioms loss_small
end WordArrays
