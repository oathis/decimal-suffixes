import MeasureLimit
import ShannonTerm
import JointEntropy
import ConditionalEntropy
import SymbolicCarries

/-!
# From Shannon tables and a probability measure to the limit

Index m stands for m+1 inputs. The rows enumerate atom probabilities,
including zero atoms. They need not carry a particular name for each atom.
The combinatorial hypotheses describe the projections and support of
stationary finite tables, not inequalities on their entropy.

In the intended application the base is a, each row is a marginal of the
digit array, and the bound on nonzero refinements is uniform in the block
length. One should omit impossible atoms or assign them compatible labels
before verifying the fiber bound. No identification of invariant circle
laws with such tables is made here.
-/
open MeasureTheory Filter CylinderSpace FiniteEntropy
open scoped Topology
noncomputable section

namespace ShannonLimit
variable {I R D : Type} {a : ℕ} {M : Model I R D}

structure Pairing (p q r : Row) where
  left : Projection p q
  right : Projection p r
  jointly : Function.Injective (fun i => (left.f i, right.f i))
  unit : UnitMass p

theorem Pairing.bound {p q r : Row} (P : Pairing p q r) (ha : 2 ≤ a) :
    mass (ShannonTerm.term a) p ≤ mass (ShannonTerm.term a) q + mass (ShannonTerm.term a) r :=
  pair a ha P.left P.right P.unit P.jointly

/-- Atom labels for a joint input and output block. A representative
stream is required for each listed atom. Impossible atoms can be omitted. -/
structure Refinement (a m n : ℕ) (p q : Row) where
  drop : Projection p q
  unit : UnitMass p
  inputs : Idx q → List ℕ
  width : ∀ j, (inputs j).length = m+1
  output : Idx p → ℕ
  unique : Function.Injective (fun i => (drop.f i, output i))
  support : ∀ i, ∃ (xs : List (SymbolicCarries.Row a ℝ)) (y : SymbolicCarries.Row a ℝ),
    xs.map (SymbolicCarries.idx n) = inputs (drop.f i) ∧ SymbolicCarries.IsSum xs y ∧
      SymbolicCarries.idx n y = output i

theorem Refinement.size {m n : ℕ} {p q : Row} (F : Refinement a m n p q)
    (ha : 2 ≤ a) : F.drop.Fibers (m+1+2) := by
  intro j
  let S := Finset.univ.filter (fun i => F.drop.f i = j)
  have inj : Set.InjOn F.output ↑S := by
    intro i hi k hk e
    exact F.unique (Prod.ext ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hk).2.symm) e)
  have b := SymbolicCarries.sum_support (R := ℝ) ha n (F.inputs j)
    (S.image F.output).toList (Finset.nodup_toList _) (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hz)
      have witness := F.support i
      rw [(Finset.mem_filter.mp hi).2] at witness
      exact witness)
  rw [Finset.length_toList, Finset.card_image_of_injOn inj, F.width] at b
  exact b

def row (x : M.Raw) (L : ℕ → ℕ → List I) (m n : ℕ) : Row :=
  (L m n).map x.val

theorem read_row (ht : M.term = ShannonTerm.term a)
    (x : M.Raw) (L : ℕ → ℕ → List I) (m n : ℕ) :
    M.H L m x n = mass (ShannonTerm.term a) (row x L m n) := by
  unfold Model.H row
  rw [ht, mass_map]

/-- Full data on finite tables. The carry bound will be derived
from the labels, without assuming it as a bound on entropy. The last three fields
split a time block into its left and right parts. -/
structure Tables (M : Model I R D) (a : ℕ) where
  base : 2 ≤ a
  isShannon : M.term = ShannonTerm.term a
  single : ℕ → Row
  cap : ∀ m, M.cap m = (↑(m+1 : ℕ) : ℝ) * rate (fun n => mass (ShannonTerm.term a) (single n))
  first : ∀ x : M.Raw, M.marginal 0 x → ∀ n, 0 < n → row x M.input 0 n = single n
  across : ∀ m (x : M.Raw), (∀ i, i ≤ m+1 → M.marginal i x) → ∀ n, 0 < n →
    Pairing (row x M.input (m+1) n) (row x M.input m n) (single n)
  refine : ∀ m (x : M.Raw) n, 0 < n →
    Refinement a m n (row x M.joint m n) (row x M.input m n)
  inputs : ∀ m (x : M.Raw) i n, 0 < i → 0 < n →
    Pairing (row x M.input m (i+n)) (row x M.input m i) (row x M.input m n)
  outputs : ∀ m (x : M.Raw) i n, 0 < i → 0 < n →
    Pairing (row x M.output m (i+n)) (row x M.output m i) (row x M.output m n)
  split : ∀ m (x : M.Raw) i n, 0 < i → 0 < n →
    Split (row x M.joint m (i+n)) (row x M.output m (i+n))
      (row x M.joint m i) (row x M.output m i) (row x M.joint m n) (row x M.output m n)

namespace Tables
variable (T : Tables M a)

include T in
theorem ceiling : M.Ceiling := by
  apply M.ceiling_of_blocks (fun n => mass (ShannonTerm.term a) (T.single n)) _ T.cap
  · intro m x hx n hn
    rw [read_row T.isShannon]
    induction m with
    | zero =>
      rw [T.first x (hx 0 (le_refl 0)) n hn]
      simp
    | succ m ih =>
      have step := (T.across m x hx n hn).bound T.base
      have prev := ih (fun i hi => hx i (Nat.le_succ_of_le hi))
      apply step.trans
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left prev _
  · intro n
    induction (T.single n) with
    | nil => exact le_refl _
    | cons p _ ih => exact add_nonneg (ShannonTerm.term_ge T.base p) ih

/-- Neither a rate limit nor a finite entropy inequality is an input. -/
def estimates : M.Estimates T.ceiling where
  cost m := Real.log (↑(m+1+2 : ℕ) : ℝ) / Real.log a
  carry := by
    intro m j n hn
    let F := T.refine m j.val n hn
    rw [read_row T.isShannon, read_row T.isShannon]
    exact carry a T.base F.drop F.unit (Nat.succ_pos _) (F.size T.base)
  input_sub := by
    intro m j i n hi hn
    simp only [read_row T.isShannon]
    exact (T.inputs m j.val i n hi hn).bound T.base
  output_sub := by
    intro m j i n hi hn
    simp only [read_row T.isShannon]
    exact (T.outputs m j.val i n hi hn).bound T.base
  cond_sub := by
    intro m j i n hi hn
    simp only [Model.cond, read_row T.isShannon]
    exact (T.split m j.val i n hi hn).conditional a T.base
      (T.refine m j.val (i+n) (Nat.add_pos_left hi n)).unit

theorem uniform
    (mono : ∀ m j, (M.system T.ceiling).output m j ≤ (M.system T.ceiling).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system T.ceiling).output m j) atTop (𝓝 1))
    (t : ℝ) (ht : t < 1) :
    ∃ N, ∀ m, N ≤ m → ∀ j, t < (M.system T.ceiling).output m j :=
  M.uniform T.ceiling T.estimates mono pointwise t ht

theorem entropy_limit {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (code : Θ → M.Raw)
    (mono : ∀ m j, (M.system T.ceiling).output m j ≤ (M.system T.ceiling).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system T.ceiling).output m j) atTop (𝓝 1))
    (marginals : ∀ i, ∀ᵐ θ ∂μ, M.marginal i (code θ))
    (means : M.EntropyMeans μ code) :
    Tendsto (M.entropyFloor μ code) atTop (𝓝 1) :=
  M.floor_limit μ T.ceiling code T.estimates mono pointwise marginals means

/-- Main conditional conclusion for the first argument in the paper. The
last formula (identifying lower dimension) and the inputs from ergodic
theory and the pointwise joining theorem are explicitly visible. -/
theorem dimension_limit {Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (code : Θ → M.Raw)
    (mono : ∀ m j, (M.system T.ceiling).output m j ≤ (M.system T.ceiling).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system T.ceiling).output m j) atTop (𝓝 1))
    (marginals : ∀ i, ∀ᵐ θ ∂μ, M.marginal i (code θ))
    (means : M.EntropyMeans μ code) (dim : ℕ → ℝ)
    (formula : ∀ m, dim m = M.entropyFloor μ code m) :
    Tendsto dim atTop (𝓝 1) :=
  M.dimension_limit μ T.ceiling code T.estimates mono pointwise marginals means dim formula

#print axioms Refinement.size
#print axioms entropy_limit
#print axioms ceiling
#print axioms estimates
#print axioms uniform
#print axioms dimension_limit
end Tables
end ShannonLimit
