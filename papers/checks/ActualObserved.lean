import ActualWindow

/-! Realizing the observations for all selected scales, with no discarded scales. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

theorem span_le (P : Process) {f : ℕ → ℕ} (hf : Large P f)
    (pr : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) (k i : ℕ) :
    (scale P hf pr k i).start+(scale P hf pr k i).n ≤ 2^(f i)+1 := by
  change 2^(f i)/2+(2^(f i)/2+1) ≤ 2^(f i)+1
  omega

theorem digit_ok (s : Scale) (d : ℕ → ℕ) (j : ℕ) (hj : j < s.n) :
    decide (0 < d (s.start+(slot s j).val+s.lag)) = true ↔ 0 < d (s.start+j+s.lag) := by
  simp only [slot_eq s hj,decide_eq_true_eq]

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)
  (he : Ergodic T κ) (hp : PositiveRate ten κ T D hD) (M : Marking)
local notation "P₀" => process κ T D hD he hp M
variable {f : ℕ → ℕ} (hf : Large (process κ T D hD he hp M) f) (k : ℕ)
local notation "s₀" => scale (P₀) hf M.prime k
def observed (adm : Admissible κ T D M) :
    Observed κ T D P₀ hf M.prime k where
  window i := window (s₀ i) κ T D hD (2^(f i))
    (span_le _ hf M.prime k i) (P₀).params.c
  frame i := frame (s₀ i) κ T D hD (2^(f i))
    (span_le _ hf M.prime k i) (P₀).params.c
  fixed _ := rfl
  digit i j hj x := digit_ok (s₀ i) (digits T D x) j hj
  sides i := by
    apply GapDigits.flanks κ T D hD he hp M adm
    · intro d hd
      exact ((mem_marked M.A (s₀ i).X d).mp hd).2.2
    · change (sample κ T D hD (span (s₀ i) (2^(f i)))).P.E (fun x =>
        GapEntropy.value (survivors (digits T D x) (2^(f i))) (s₀ i).ps.toList) = _
      apply (sample κ T D hD (span (s₀ i) (2^(f i)))).eval
      intro x y eq
      have hs : survivors (digits T D x) (2^(f i)) = survivors (digits T D y) (2^(f i)) :=
        funext (PathSource.agree (fun j hj => eq j (by unfold span; omega)))
      rw [hs]
    · exact fun x => abundant_iff (s₀ i) (digits T D x) (2^(f i)) (P₀).params.c
  sample i := two_digits (s₀ i) κ T D hD (2^(f i)) (span_le _ hf M.prime k i) (P₀).params.c

#print axioms span_le
#print axioms observed
end Assembly
