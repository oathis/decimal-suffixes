import DigitDensity
import DigitConcave
import LateScales

/-! Choosing the parameters and the entropy sequence of the actual source.
A positive lower bound on the entropy rate suffices. -/
open MeasureTheory Filter Real DigitReversal PrefixTree DecimalSmoothing
open SieveConclusion EntropyScales ChosenScales SharedWindows VisitBounds VisitBounds.Dyadic
open scoped Topology
noncomputable section
namespace ActualDigits
set_option maxHeartbeats 1500000

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
  (hp : PositiveRate ten κ T D hD)

structure Marking where
  A : ℕ → Bool
  prime : ∀ p, A p = true → Nat.Prime p ∧ Nat.Coprime p 10
  divergent : ∀ B : ℝ, ∃ n, B < reciprocalSum A n

def parameters (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hu : c ≤ 1) : Parameters ℝ where
  c := c
  d := d
  C := 32 / (c*c*d)
  τ := c/2
  cap := 4 / (32 / (c*c*d))
  cPos := hc
  cLe := hu
  dPos := hd
  CPos := by positivity
  large := by
    rw [mul_assoc _ c c, mul_assoc _ _ d, div_mul_cancel₀ _ (by positivity)]
    norm_num
  half := by ring
  scale := mul_div_cancel₀ _ (by positivity)

variable (M : Marking)

def process (he : Ergodic T κ) (hp : PositiveRate ten κ T D hD) (M : Marking) : Process := by
  let r := hp.choose
  have hr : 0 < r := hp.choose_spec.1
  have pos : 0 < log 10 := log_pos (by norm_num)
  let c := min (1/32 : ℝ) (r / (32 * log 10))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hu : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have floor : 32 * c * log 10 ≤ r := by
    rw [mul_comm 32 c, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 32 * log 10)).mp (min_le_right _ _)
  exact {
    params := parameters c (density κ D) hc (density_pos κ T D hD hp) hu
    dLe := (density_unit κ D hD).2
    A := M.A
    divergent := M.divergent
    H := fun n => H (law ten κ T D hD n).p
    zero := H_zero ten κ T D hD
    dec := concave ten κ T he D hD
    floor := fun n => (mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg n)).trans
      (hp.choose_spec.2 n) }

/-- Admissibility holds simultaneously at every starting time. Offsets
in survivors use the sign convention of VisitBounds.label. -/
def Admissible (M : Marking) :=
  ∀ᵐ θ ∂κ, ∀ t w p : ℕ, M.A p = true →
    (survivors (fun j => (D ((T^[t+j]) θ)).val) w p).Nonempty

theorem calibrated :
    let P := process κ T D hD he hp M
    P.params.d = density κ D ∧ (∀ n, P.H n = H (law ten κ T D hD n).p) ∧
      ∃ f, Large P f := ⟨rfl,fun _ => rfl,late _⟩

#print axioms parameters
#print axioms process
#print axioms calibrated
end ActualDigits
