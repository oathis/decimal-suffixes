import SmoothedSieve
import SieveReduction
import ProcessSmoothing

/-!
# The decimal reduction with no assumed maximum-atom estimate

The word law and process data are fixed before selection. An experiment
builder must work with the actual retained laws. Frequency identification
and construction of the compatible tables remain inputs.
-/
open Filter MeasureTheory ChosenScales SharedWindows DecimalTransfer SieveConclusion
open Smoothing
open scoped Topology
noncomputable section
namespace DecimalSmoothing
set_option maxHeartbeats 1600000
structure Tables (P : Process) (L : Source) (v : ℝ) (k : ℕ) (f : ℕ → ℕ) where
  W : Windows P f
  D : DecimalSmoothing.Data L v W.experiment
  count : D.copies = k
  entropy : D.H = P.H
  scale : ∀ i, D.X i = ((W.frame i).scale.X : ℝ)
  copies : D.copies = W.k
  beta : D.β = 4 * P.params.c
  past : ∀ i j, j < (W.frame i).scale.n →
    D.past i ((W.frame i).slot j) = (W.frame i).scale.start + j
  length : ∀ i, ∑ l, D.len i l = (W.frame i).scale.lag + 1
  lengths : ∀ i l, D.len i l =
    FourierProduct.ell (D.X i) (if l.val < 2 * W.k then 2 else 4)


theorem obstruction (P : Process) (L : Source) {v : ℝ} {k : ℕ}
    (hs : Smooth ten L exponent v k)
    (build : ∀ f, P.Suitable f → Nonempty (Tables P L v k f)) :
    SieveReduction.Obstruction P := by
  intro f hf
  obtain ⟨T⟩ := build f hf
  have valid : Smooth ten L exponent v T.D.copies := T.count.symm ▸ hs
  exact ⟨⟨T.W, T.D.grid valid, T.entropy, T.scale, T.copies, T.beta, T.past, T.length, T.lengths⟩⟩

/-- The table construction may use the choice of k and the length schedule.
It is not given an entropy concentration or Fourier discrepancy estimate. -/
def Build (P : Process) (L : Source) :=
  ∀ v : ℝ, 0 < v → Retains ten L exponent v →
    ∀ b, Ready 10 b exponent v → ∀ f, P.Suitable f →
      Nonempty (Tables P L v ((10^b)^2) f)

theorem to_obstruction (P : Process) (L : Source) (hb : Build P L)
    {v : ℝ} (hv : 0 < v) (hr : Retains ten L exponent v) : SieveReduction.Obstruction P := by
  obtain ⟨b, ready⟩ := choose ten (by norm_num [exponent] : 0 < exponent)
    (by norm_num [exponent] : exponent < 1) hv
  refine obstruction P L ?_ (hb v hv hr b ready)
  have large : ∀ᶠ n in atTop, 1/2 ≤ (L n).u ten exponent v :=
    hr.eventually (le_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  refine ⟨pow_pos (by positivity) _, ?_, ?_⟩
  · apply Tendsto.congr' _ hr
    filter_upwards [large] with n hn
    rw [WordLaw.mass, WordLaw.safe, ite_eq_left hn]
    rfl
  · filter_upwards [large, eventually_long ready] with n hn hl
    exact (L n).pointwise ten ready hl hn

#print axioms obstruction
#print axioms to_obstruction
end DecimalSmoothing
