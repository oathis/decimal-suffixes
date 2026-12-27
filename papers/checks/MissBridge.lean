import MissFlags

/-! The miss probability agrees exactly between two samples of different
sizes. On the long sample the gate belongs only to the visit costs. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open WordArrays
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)

variable (s : Scale) (w : ℕ) (hw : s.start+s.n ≤ w+1)
  (c : ℝ) (hc : 0 < c) (j : Fin s.n)
local notation "V₁" => window s κ T D hD w hw c
local notation "m₁" => s.start+j.val

theorem miss_value (hc : 0 < c) (x : Θ) :
    (V₁).miss (c/2) x j =
      marks T D s c (m₁) hc (U T D ((m₁)+(s.lag+1)) x) := by
  classical
  rw [on_sample]
  unfold Window.miss
  have eq := score_eq s κ T D hD w hw c j x
  rw [eq]
  change (if abundant s (digits T D x) (m₁) c = true ∧ gross s (digits T D x) (m₁) < c/2
    then (1:ℝ) else 0) = _
  rfl

theorem miss_sum (hc : 0 < c) (L : ℕ) (hl : L = s.lag+1) :
    (V₁).P.E (fun x => (V₁).miss (c/2) x j) =
      ∑ i, (law ten κ T D hD ((m₁)+L)).p i * marks T D s c (m₁) hc i := by
  subst L
  let n := (m₁)+(s.lag+1)
  let F := marks T D s c (m₁) hc (n := n)
  have obs : (fun x : Θ => (V₁).miss (c/2) x j) = fun x => F (U T D n x) :=
    funext (fun x => miss_value κ T D hD s w hw c j hc x)
  refine (congrArg (sample κ T D hD (span s w)).P.E obs).trans ?_
  refine ((sample κ T D hD (span s w)).eval (fun x => F (U T D n x)) ?_).trans
    (PredictionCost.observe κ _ (U_measurable T D ten hD n) F).2
  intro x y eq
  apply congrArg F
  apply (U_eq_iff T D ten n x y).mpr
  intro i hi
  apply Fin.ext
  exact eq i (by have hj := j.isLt; unfold span; unfold n at hi; omega)

variable (he : Ergodic T κ) (v : ℝ) (k a b : ℕ)
local notation "W₁" => words κ T he D hD v k (m₁) a b (flags T D s c (m₁) hc)
include hc in
theorem link (hl : 2*k*(a+b) = s.lag+1) :
    (V₁).P.E (fun x => (V₁).miss (c/2) x j) =
      (W₁).table.event (W₁).table.p (W₁).table.miss := by
  rw [miss_sum κ T D hD s w hw c j hc _ hl]
  change _ = ∑ i : Word (size k (m₁) a b), if (flags T D s c (m₁) hc).miss
    (history (m₁) i) (future (m₁) i) then (law ten κ T D hD (size k (m₁) a b)).p i else 0
  apply sum_congr rfl
  intro i _
  unfold marks
  split <;> simp

#print axioms miss_value
#print axioms miss_sum
#print axioms link
end Assembly
