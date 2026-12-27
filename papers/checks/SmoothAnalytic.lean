import Increment
import SmoothStep

noncomputable section
namespace Smoothing

theorem estimate {a b : ℕ} {s v : ℝ} (h : Ready a b s v)
    (X : Type) [Fintype X] : Local a b s v X := by
  apply from_bounds h
  · intro S t _
    exact (S.mgf t).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t]))
  · intro S hv t ht
    exact S.characteristic v hv t ht

#print axioms estimate
end Smoothing
