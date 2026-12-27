import ScoreHistory
import GapFlanks

/-! One common finite sample for the overlap, visit costs and miss probabilities. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open DecimalVisits

variable (s : Scale) (d : ℕ → ℕ) (m : ℕ)

def gross := total s d m (DecimalAudit.block d m (s.lag+1)) / s.ps.card
def initial := (∑ p ∈ s.ps, fresh d s.R s.lag m p) / s.ps.card

theorem cost_split :
    (if 0 < d (m+s.lag) then (1:ℝ) else 0) * (gross s d m - initial s d m) =
      (∑ p ∈ s.ps, old d s.R s.lag m p) / s.ps.card := by
  have eq : initial s d m + (∑ p ∈ s.ps, old d s.R s.lag m p) / s.ps.card =
      if 0 < d (m+s.lag) then gross s d m else 0 := by
    rw [initial, ← add_div, ← sum_add_distrib]
    rw [sum_congr rfl (fun p hp => split_score d m (s.cop p hp) s.R s.lag (s.prime p hp).pos)]
    by_cases h : 0 < d (m+s.lag) <;> simp [h,gross,total_score]
  by_cases h : 0 < d (m+s.lag)
  · rw [ite_eq_left h] at eq ⊢
    rw [one_mul,← eq,add_sub_cancel_left]
  · simp [old,allowed,h]

theorem cost_initial :
    (if 0 < d (m+s.lag) then (1:ℝ) else 0) * initial s d m = initial s d m := by
  by_cases h : 0 < d (m+s.lag)
  · simp [h]
  · simp [h,initial,fresh,charge,allowed]

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)

def span (w : ℕ) := s.start+s.n+s.lag+w

def window (w : ℕ) (hw : s.start+s.n ≤ w+1) (c : ℝ) : Window ℝ where
  Sample := Θ
  Time := Fin s.n
  P := (sample κ T D hD (span s w)).P
  T := uniform s.n s.hn
  A x := abundant s (digits T D x) w c
  Aw j x := abundant s (digits T D x) (s.start+j.val) c
  nested j x := nested s _ (by have := j.isLt; omega) c
  nonzero j x := decide (0 < digits T D x (s.start+j.val+s.lag))
  first j x := initial s (digits T D x) (s.start+j.val)
  repeatPart j x :=
    gross s (digits T D x) (s.start+j.val) - initial s (digits T D x) (s.start+j.val)
  scoreNonneg j x := by
    rw [add_sub_cancel]
    exact div_nonneg (total_nn _ _ _ _) (Nat.cast_nonneg _)

def slot (j : ℕ) : Fin s.n := ⟨j%s.n,Nat.mod_lt j s.hn⟩

theorem slot_eq {j : ℕ} (hj : j < s.n) : (slot s j).val = j := Nat.mod_eq_of_lt hj

variable (w : ℕ) (hw : s.start+s.n ≤ w+1) (c : ℝ)

def frame : Frame (window s κ T D hD w hw c) where
  scale := s
  digits := digits (Θ := Θ) T D
  decimal x i := (D (T^[i] x)).isLt
  slot := slot s
  average := uniform_E s.n s.hn
  new_score x i hi := by
    change (if decide (0 < digits T D x (s.start+(slot s i).val+s.lag)) then (1:ℝ) else 0) *
      initial s (digits T D x) (s.start+(slot s i).val) = _
    simp only [slot_eq s (mem_range.mp hi),decide_eq_true_eq]
    exact cost_initial _ _ _
  old_score x i hi := by
    change (if decide (0 < digits T D x (s.start+(slot s i).val+s.lag)) then (1:ℝ) else 0) *
      (gross s (digits T D x) (s.start+(slot s i).val) -
      initial s (digits T D x) (s.start+(slot s i).val)) = _
    simp only [slot_eq s (mem_range.mp hi),decide_eq_true_eq]
    exact cost_split _ _ _

theorem score_eq (j : Fin s.n) (x : Θ) :
    (window s κ T D hD w hw c).first j x + (window s κ T D hD w hw c).repeatPart j x =
    gross s (digits T D x) (s.start+j.val) :=
  add_sub_cancel _ _

theorem two_digits (t : ℕ) (ht : t < s.n) (j : ℕ) (hj : j < t) (F : ℕ → ℕ → ℝ) :
    (window s κ T D hD w hw c).P.E (fun x => F (digits T D x (s.start+j+s.lag))
      (digits T D x (s.start+t+s.lag))) =
    ∫ θ, F (digits T D θ (s.start+j+s.lag)) (digits T D θ (s.start+t+s.lag)) ∂κ := by
  apply (sample κ T D hD (span s w)).eval
  intro x y eq
  rw [eq _ (show s.start+j+s.lag < span s w by unfold span;omega),
      eq _ (show s.start+t+s.lag < span s w by unfold span;omega)]

#print axioms cost_split
#print axioms cost_initial
#print axioms frame
#print axioms score_eq
#print axioms two_digits
end Assembly
