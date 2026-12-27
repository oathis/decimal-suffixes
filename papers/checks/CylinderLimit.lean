import CylinderSpace
import RealBlocks

/-!
# Uniformity on compact cylinder arrays

All the topological and limit arguments below are over Mathlib's reals.
The only entropy inequalities assumed in 'Estimates' are at finite block
lengths. Subadditivity in time implies both rate limits by RealBlocks.
The hypothesis comparing joint and input block entropies can be obtained
on paper using the finite carry bound in SymbolicCarries and an entropy
inequality for bounded fibers. The passage from circle laws to the arrays
and the pointwise theorem on their outputs are external.
-/
open Filter
open scoped Topology
noncomputable section

namespace CylinderSpace.Model
variable {I R D : Type} (M : Model I R D)

/-- The marginal ceiling follows already from an inequality at every
finite length. Here h is the block entropy of one prescribed input. -/
theorem ceiling_of_blocks (h : ℕ → ℝ) (hn : ∀ n, 0 ≤ h n)
    (cap_eq : ∀ m, M.cap m = (↑(m+1 : ℕ) : ℝ) * rate h)
    (finite : ∀ m x, (∀ i, i ≤ m → M.marginal i x) → ∀ n, 0 < n →
      M.H M.input m x n ≤ (↑(m+1 : ℕ) : ℝ) * h n) :
    M.Ceiling := by
  intro m x hx
  have pos : (0 : ℝ) < ↑(m+1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [cap_eq, ← div_le_iff₀' pos, lower_rate hn]
  intro n
  rw [div_le_iff₀' pos]
  have bound := (lower_rate (M.H_nonneg M.input m x)).mp (le_refl _) n
  refine bound.trans ?_
  unfold slope
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (finite m x hx _ (Nat.succ_pos n)) (Nat.cast_nonneg _)

variable (upper : M.Ceiling)

def cond (m : ℕ) (x : M.Raw) (n : ℕ) :=
  M.H M.joint m x n - M.H M.output m x n

def subBlocks (h : ℕ → ℝ) : Prop := ∀ i n, 0 < i → 0 < n → h (i+n) ≤ h i + h n

structure Estimates where
  cost : ℕ → ℝ
  carry : ∀ m (j : (M.system upper).Joining) n, 0 < n →
    M.H M.input m j.val n ≤ M.H M.joint m j.val n ∧
    M.H M.joint m j.val n ≤ M.H M.input m j.val n + cost m
  input_sub : ∀ m (j : (M.system upper).Joining), subBlocks (M.H M.input m j.val)
  output_sub : ∀ m (j : (M.system upper).Joining), subBlocks (M.H M.output m j.val)
  cond_sub : ∀ m (j : (M.system upper).Joining), subBlocks (M.cond m j.val)

def blocks (E : M.Estimates upper) :
    RateBlocks.FiniteBlocks RealBlocks.arith (proofTopology (M.system upper).Joining)
      (M.system upper).cap (M.system upper).output where
  input := fun m j => M.H M.input m j.val
  joint := fun m j => M.H M.joint m j.val
  sum := fun m j => M.H M.output m j.val
  conditional := fun m j => M.cond m j.val
  carryCost := E.cost
  carry := E.carry
  chain := fun _ _ _ _ => (sub_add_cancel _ _).symm
  subadd := E.cond_sub
  sublevel := fun m n _ _ => isOpen_lt (M.conditional_continuous upper m n) continuous_const
  inputLimit := by
    intro m j
    rw [← j.property.2 m]
    exact RealBlocks.converge (M.H_nonneg M.input m j.val) (E.input_sub m j)
  outputLimit := by
    intro m j
    change ComponentLimit.OrderLimit _ (M.lawRate (M.outputLaw m j.val))
    rw [M.outputLaw_rate]
    exact RealBlocks.converge (M.H_nonneg M.output m j.val) (E.output_sub m j)

theorem superlevel_open (E : M.Estimates upper) (m : ℕ) (t : ℝ) :
    IsOpen {j : (M.system upper).Joining | t < (M.system upper).output m j} :=
  JoiningUniformity.output_lsc (M.blocks upper E).toBlockData m t

/-- An actual uniform threshold for all full-entropy arrays at once.
No uniformity hypothesis or rate of convergence is used. -/
theorem uniform (E : M.Estimates upper)
    (mono : ∀ m j, (M.system upper).output m j ≤ (M.system upper).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system upper).output m j) atTop (𝓝 1))
    (t : ℝ) (ht : t < 1) :
    ∃ N, ∀ m, N ≤ m → ∀ j, t < (M.system upper).output m j := by
  let : CompactSpace (M.system upper).Joining := M.compact_joinings upper
  apply JoiningUniformity.uniform_threshold (proofCompact _) (M.blocks upper E).toBlockData
    mono _ t ht
  intro j b hb
  obtain ⟨N, hN⟩ := (limit_iff.mpr (pointwise j)).1 b hb
  exact ⟨N, hN N (le_refl N)⟩

#print axioms ceiling_of_blocks
#print axioms blocks
#print axioms superlevel_open
#print axioms uniform
end CylinderSpace.Model
