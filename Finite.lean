import Checker

namespace LTP

/-- The large residue check uses Lean's compiled decision procedure.
    No values computed by Python are assumed. -/
theorem checked : runCheck 20 = true := by native_decide

#print axioms checked
end LTP
