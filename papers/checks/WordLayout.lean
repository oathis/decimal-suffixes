import ShiftSpace

/-!
# Splitting decimal words into a history and two groups of blocks

The history contains the low digits. All widths, including zero, are
allowed. The whole word alphabet is used, including zero-mass histories.
-/
open Finset MeasureTheory DigitReversal DecimalSmoothing
noncomputable section
namespace WordArrays
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 1024

abbrev size (k m a b : ℕ) := m + 2*k*(a+b)
abbrev Word (n : ℕ) := Fin (10^n)
abbrev Full (k m a b : ℕ) := Word (size k m a b)
abbrev Samples (k d : ℕ) := Fin (2*k) → Word d

structure Flags (m : ℕ) where
  high : Word m → Bool
  z : Word m → ℕ → ℝ
  miss : Word m → ℕ → Bool
  low : ∀ h u, miss h u = true → high h = true ∧ z h u ≤ 1 / 2

def len (k a b : ℕ) (j : Fin (4*k)) := if j.val < 2*k then a else b

def start (k m a b : ℕ) (j : Fin (4*k)) :=
  if j.val < 2*k then m+j.val*a else m+2*k*a+(j.val-2*k)*b

variable {n : ℕ}

def history (m : ℕ) (i : Word n) : Word m :=
  ⟨i.val % 10^m, Nat.mod_lt _ (by positivity)⟩

def future (m : ℕ) (i : Word n) := i.val / 10^m

def cut (t d : ℕ) (i : Word n) : Word d :=
  ⟨i.val / 10^t % 10^d, Nat.mod_lt _ (by positivity)⟩

def slot (k m a b : ℕ) (j : Fin (4*k)) (i : Full k m a b) : Word (len k a b j) :=
  cut (start k m a b j) (len k a b j) i

theorem reconstruct (m : ℕ) (i : Word n) :
    (history m i).val + 10^m * future m i = i.val := Nat.mod_add_div _ _

#print axioms reconstruct
end WordArrays
