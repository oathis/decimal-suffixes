import GapTables

/-! # Supplying the entropy flanks from the stationary source

The frame is required to reproduce the one-block expectation of the
log-count and to encode the threshold event on its own sample space.
No additional joint law, entropy, or residue hypotheses are needed.
-/
open MeasureTheory DigitReversal ActualDigits
open DecimalSmoothing (ten)
open SharedWindows GapEntropy GapSupply SieveConclusion VisitBounds
noncomputable section

namespace GapDigits
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1024

def flanks {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
    (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D) (he : Ergodic T κ)
    (hp : PositiveRate ten κ T D hD) (M : Marking) (adm : Admissible κ T D M)
    {V : Window ℝ} (F : Frame V) (w : ℕ)
    (marked : ∀ d ∈ F.scale.ps, M.A d = true)
    (formula : V.P.E (fun x => value (choices F w x) F.scale.ps.toList) =
      ∫ θ, value (survivors (fun i => (D ((T^[i]) θ)).val) w) F.scale.ps.toList ∂κ)
    (event : ∀ x, V.A x = true ↔
      (process κ T D hD he hp M).params.c * F.scale.ps.card ≤
        (heavy F.scale.R (choices F w x) F.scale.ps.toList : ℝ)) :
    Flanks (process κ T D hD he hp M) F w := by
  let A := Classical.choice (tables_exist κ T D hD he M adm w (width F) F.scale.ps.toList
    (fun d hd => marked d (Finset.mem_toList.mp hd)))
  exact {
    whole := A.whole.probs
    flanks := A.flanks.probs
    single := A.single.probs
    joint := A.whole.unit
    witness := A.code.mkWitness
    left := A.L
    right := A.R
    pair := A.pair
    block := A.whole.entropy
    marginal := A.single.entropy
    stationaryL := A.statL.trans formula.symm
    stationaryR := A.statR.trans formula.symm
    event := event }

#print axioms flanks
end GapDigits
