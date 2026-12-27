import ActualProcess

/-!
# Frequency inputs from the actual stationary source

The window interface asks for exact two-digit marginals, specified on the
digit labels. Both the covariance identity and its Cesàro limit follow.
The scale and the start and end of each interval are prescribed.
-/
open MeasureTheory Filter Real DigitReversal PrefixTree DecimalSmoothing
open SieveConclusion EntropyScales ChosenScales SharedWindows VisitBounds VisitBounds.Dyadic
open scoped Topology
noncomputable section
namespace ActualDigits
set_option maxHeartbeats 1500000

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
  (hp : PositiveRate ten κ T D hD)

variable (P : Process) {f : ℕ → ℕ} (hf : Large P f)
  (pr : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) (k : ℕ)

def tick {V : Window ℝ} (F : Frame V) (j : ℕ) := F.scale.start + j + F.scale.lag

structure Observed where
  window : ℕ → Window ℝ
  frame : ∀ i, Frame (window i)
  fixed : ∀ i, (frame i).scale = scale P hf pr k i
  digit : ∀ i j, j < (frame i).scale.n → ∀ x,
    (window i).nonzero ((frame i).slot j) x = true ↔
    0 < (frame i).digits x (tick (frame i) j)
  sides : ∀ i, Flanks P (frame i) (2^(f i))
  sample : ∀ i t, t < (frame i).scale.n → ∀ j < t, ∀ F : ℕ → ℕ → ℝ,
    (window i).P.E (fun x => F ((frame i).digits x (tick (frame i) j))
      ((frame i).digits x (tick (frame i) t))) =
    ∫ θ, F (D ((T^[tick (frame i) j]) θ)).val (D ((T^[tick (frame i) t]) θ)).val ∂κ

namespace Observed
variable {κ T D P hf pr k} (W : Observed κ T D P hf pr k)

def one (d : ℕ) : ℝ := if d = 0 then 0 else 1

omit [IsProbabilityMeasure κ] in
theorem gate (i j : ℕ) (hj : j < (W.frame i).scale.n) (x : (W.window i).Sample) :
    (W.window i).gate ((W.frame i).slot j) x =
      one ((W.frame i).digits x (tick (W.frame i) j)) := by
  simp only [Window.gate, W.digit i j hj x, one]
  split <;> split <;> first | rfl | omega

def windows (he : Ergodic T κ) (hD : Measurable D)
    (hd : P.params.d = density κ D) (hk : 0 < k) : Windows P f where
  window := W.window
  k := k
  frame := W.frame
  x i := by rw [W.fixed]; rfl
  primes i := by rw [W.fixed]; rfl
  start i := by rw [W.fixed]; rfl
  slots i := by rw [W.fixed]; rfl
  length i := by rw [W.fixed]; exact lag_length P hf pr hk i
  threshold i := by rw [W.fixed]; rfl
  digit := W.digit
  sides := W.sides
  g := corr κ T D
  stationary := by
    intro i t ht j hj
    dsimp only
    have eq : tick (W.frame i) j + (t-1-j+1) = tick (W.frame i) t := by
      unfold tick
      omega
    have e := pair κ T he D hD (tick (W.frame i) j) (t-1-j)
    rw [eq] at e
    rw [hd]
    simp only [W.gate i j (hj.trans ht), W.gate i t ht]
    exact (W.sample i t ht j hj (fun l r => (one l - density κ D) *
      (one r - density κ D))).trans e
  cesaro := cesaro κ T he D hD

#print axioms gate
#print axioms windows
end Observed
end ActualDigits
