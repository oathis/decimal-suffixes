import ActualWindow
import WordReference

/-! The high-history and low-score flags on the complete word alphabet.
Unrealized histories can be assigned any digit representative. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open WordArrays
variable {Θ : Type} [MeasurableSpace Θ] (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10)

def representative (m : ℕ) (h : Word m) : ℕ → ℕ := by
  classical
  exact if he : ∃ θ, U T D m θ = h then digits T D he.choose else fun _ => 0

theorem representative_eq (m : ℕ) (x : Θ) :
    ∀ i < m, representative T D m (U T D m x) i = digits T D x i := by
  have he : ∃ θ, U T D m θ = U T D m x := ⟨x,rfl⟩
  unfold representative
  rw [dite_eq_left he]
  intro i hi
  exact congrArg Fin.val ((U_eq_iff T D ten m _ _).mp he.choose_spec i hi)

theorem future_block (m L : ℕ) (x : Θ) :
    future m (U T D (m+L) x) = DecimalAudit.block (digits T D x) m L := by
  rw [U_future,U_val]
  induction L with
  | zero => simp [DecimalAudit.block]
  | succ i ih =>
    rw [sum_range_succ,ih,DecimalAudit.block, digits]
    rw [← Function.iterate_add_apply,add_comm i m,mul_comm]

variable (s : Scale) (c : ℝ) (hc : 0 < c) (m : ℕ)

include hc in
theorem active_pos (d : ℕ → ℕ) (h : abundant s d m c = true) :
    0 < ((active s d m).card:ℝ) := by
  simp only [abundant,decide_eq_true_eq] at h
  exact (mul_pos hc (Nat.cast_pos.mpr s.hN)).trans_le h

def missed (d : ℕ → ℕ) (u : ℕ) :=
  decide (abundant s d m c = true ∧ total s d m u / s.ps.card < c/2)

include hc in
theorem low (d : ℕ → ℕ) (u : ℕ) (miss : missed s c m d u = true) :
    abundant s d m c = true ∧ total s d m u / (active s d m).card ≤ 1/2 := by
  obtain ⟨hi,small⟩ := of_decide_eq_true miss
  refine ⟨hi,(div_le_iff₀ (active_pos s c hc m d hi)).mpr ?_⟩
  have large := of_decide_eq_true hi
  have top := (div_lt_iff₀ (Nat.cast_pos.mpr s.hN : 0 < (s.ps.card:ℝ))).mp small
  linarith only [large,top]

def flags (hc : 0 < c) : Flags m where
  high h := abundant s (representative T D m h) m c
  z h u := total s (representative T D m h) m u / (active s (representative T D m h) m).card
  miss h u := missed s c m (representative T D m h) u
  low h u := low s c hc m (representative T D m h) u

def marks (hc : 0 < c) {n : ℕ} (i : Word n) : ℝ :=
  if (flags T D s c m hc).miss (history m i) (future m i) then 1 else 0

theorem on_sample (hc : 0 < c) (x : Θ) :
    marks T D s c m hc (U T D (m+(s.lag+1)) x) =
      if abundant s (digits T D x) m c = true ∧ gross s (digits T D x) m < c/2
      then 1 else 0 := by
  simp only [marks,flags,missed, U_history T D (Nat.le_add_right m (s.lag+1)), future_block,
    abundant,active_eq s (representative_eq T D m x), total_eq s (representative_eq T D m x),
    decide_eq_true_eq,gross]

#print axioms representative_eq
#print axioms future_block
#print axioms low
#print axioms flags
#print axioms on_sample
end Assembly
