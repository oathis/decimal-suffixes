import PrefixTree
import SmoothOffsetMajority
open Finset
noncomputable section
namespace PrefixTree.Tree
variable {X : Type} [Fintype X] {a n : ℕ} (R : Tree X a n)
variable (v ε : ℝ)

def weak (j : ℕ) (x : X) : Bool := decide (R.var j x < 16*v)
def keep : Finset X := univ.filter (fun x =>
  (((range n).filter (fun j => R.weak v j x)).card : ℝ) ≤ ε * n)

theorem mem_keep (x : X) : x ∈ R.keep v ε ↔
    (((range n).filter (fun j => R.weak v j x)).card : ℝ) ≤ ε * n := by
  simp [keep]

variable {k : ℕ}
def bad (j : ℕ) (w : Fin k → X) :=
  SmoothOffsets.majority (fun i => R.weak v j (w i))

theorem predictable (i j : ℕ) (ij : i ≤ j) (w y : Fin k → X)
    (h : ∀ l, R.key j (w l) = R.key j (y l)) : R.bad v i w = R.bad v i y := by
  unfold bad
  apply congrArg SmoothOffsets.majority
  funext l
  rw [weak, weak, R.var_same i _ _ (R.nested i j ij _ _ (h l))]

theorem few (hk : 0 < k) (w : Fin k → X) (h : ∀ i, w i ∈ R.keep v ε) :
    (((range n).filter (fun j => R.bad v j w)).card : ℝ) ≤ 2*ε*n :=
  SmoothOffsets.badCount hk (fun j i => R.weak v j (w i))
    (fun i => (R.mem_keep v ε _).mp (h i))

#print axioms mem_keep
#print axioms predictable
#print axioms few
end PrefixTree.Tree
