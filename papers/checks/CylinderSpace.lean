import ComponentLimit
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact

/-!
# A compact cylinder model with real entropy rates (paper B, Sections 2 and 3)

I indexes cylinder coordinates. Each entry ranges over the genuine real unit
interval. A relation is a finite affine equality between cylinder probabilities.
This includes the equations for normalization, consistency, stationarity and
forbidden cylinders. Marginal probabilities are prescribed coordinate by
coordinate. All these lists are allowed to vary with the model.

For the intended interpretation, 'term' is the continuous nonnegative
function p ↦ -p log(p)/log(a), with value 0 at p=0. The analytic properties
of the particular logarithm, the choice of cylinders and relations, and the
representation of invariant laws by these arrays are external inputs.

Compactness of the full-entropy cylinder space and openness for its finite
conditional entropies are conclusions, not assumptions.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace CylinderSpace

abbrev Prob := Set.Icc (0 : ℝ) 1
abbrev Cube (I : Type) := I → Prob
abbrev Law := ℕ → List Prob
variable {I R D : Type}

def scan (x : Cube I) (f : Prob → ℝ) : List I → ℝ
  | [] => 0
  | i::l => f (x i) + scan x f l

def mass (f : Prob → ℝ) : List Prob → ℝ
  | [] => 0
  | p::l => f p + mass f l

theorem mass_map (x : Cube I) (f : Prob → ℝ) (l : List I) :
    mass f (l.map x) = scan x f l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, mass, scan, ih]

theorem scan_continuous (f : Prob → ℝ) (hf : Continuous f) (l : List I) :
    Continuous (fun x : Cube I => scan x f l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hf.comp (continuous_apply i)).add ih

theorem closed_all {X E : Type} [TopologicalSpace X] {p : X → E → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  have eq : {x | ∀ i, p x i} = ⋂ i, {x | p x i} := by ext x; simp
  rw [eq]
  exact isClosed_iInter h

def slope (H : ℕ → ℝ) (n : ℕ) := H (n+1) / (↑(n+1 : ℕ) : ℝ)

def rate (H : ℕ → ℝ) := sInf (Set.range (slope H))

theorem slope_nonneg {H : ℕ → ℝ} (h : ∀ n, 0 ≤ H n) (n : ℕ) :
    0 ≤ slope H n := div_nonneg (h _) (Nat.cast_nonneg _)

theorem lower_rate {H : ℕ → ℝ} {v : ℝ} (h : ∀ n, 0 ≤ H n) :
    v ≤ rate H ↔ ∀ n, v ≤ slope H n := by
  have bdd : BddBelow (Set.range (slope H)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact slope_nonneg h n
  constructor
  · exact fun hv n => hv.trans (csInf_le bdd (Set.mem_range_self n))
  · intro hv
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact hv n

/-- One model can have arbitrarily many finite constraints. No upper bound
on the number of cylinder coordinates is needed. -/
structure Model (I R D : Type) where
  left : R → List I
  right : R → List I
  bias : R → ℝ
  coord : ℕ → D → I
  prescribed : ℕ → D → ℝ
  input : ℕ → ℕ → List I
  joint : ℕ → ℕ → List I
  output : ℕ → ℕ → List I
  cap : ℕ → ℝ
  term : Prob → ℝ
  term_cont : Continuous term
  term_ge : ∀ p, 0 ≤ term p

namespace Model
variable (M : Model I R D)

def valid (x : Cube I) : Prop :=
  ∀ r, scan x Subtype.val (M.left r) = scan x Subtype.val (M.right r) + M.bias r

abbrev Raw := {x : Cube I // M.valid x}

theorem closed_valid : IsClosed {x | M.valid x} := by
  apply closed_all
  intro r
  exact isClosed_eq (scan_continuous Subtype.val continuous_subtypeVal (M.left r))
    ((scan_continuous Subtype.val continuous_subtypeVal (M.right r)).add continuous_const)

instance compact_raw : CompactSpace M.Raw :=
  isCompact_iff_compactSpace.mp M.closed_valid.isCompact

def marginal (i : ℕ) (x : M.Raw) :=
  ∀ d, (x.val (M.coord i d)).val = M.prescribed i d

def H (rows : ℕ → ℕ → List I) (m : ℕ) (x : M.Raw) (n : ℕ) :=
  scan x.val M.term (rows m n)

theorem H_cont (rows : ℕ → ℕ → List I) (m n : ℕ) :
    Continuous (fun x : M.Raw => M.H rows m x n) :=
  (scan_continuous M.term M.term_cont (rows m n)).comp continuous_subtypeVal

theorem H_nonneg (rows : ℕ → ℕ → List I) (m : ℕ) (x : M.Raw) (n : ℕ) :
    0 ≤ M.H rows m x n := by
  unfold H
  induction (rows m n) with
  | nil => exact le_refl _
  | cons i l ih => exact add_nonneg (M.term_ge _) ih

def outputLaw (m : ℕ) (x : M.Raw) : Law :=
  fun n => (M.output m n).map x.val

def lawRate (l : Law) := rate (fun n => mass M.term (l n))

theorem outputLaw_rate (m : ℕ) (x : M.Raw) :
    M.lawRate (M.outputLaw m x) = rate (M.H M.output m x) := by
  simp only [lawRate, outputLaw, mass_map]
  rfl

/-- Entropy subadditivity across input rows is an explicit input. -/
def Ceiling : Prop := ∀ m (x : M.Raw), (∀ i, i ≤ m → M.marginal i x) →
  rate (M.H M.input m x) ≤ M.cap m

def system (upper : M.Ceiling) : ComponentLimit.System M.Raw Law ℝ where
  marginal := M.marginal
  prefixEntropy := fun m x => rate (M.H M.input m x)
  cap := M.cap
  subadditive := upper
  sumLaw := M.outputLaw
  entropy := M.lawRate

variable (upper : M.Ceiling)

theorem closed_marginal (i : ℕ) : IsClosed {x | M.marginal i x} := by
  apply closed_all
  intro d
  exact isClosed_eq
    (continuous_subtypeVal.comp ((continuous_apply (M.coord i d)).comp
      (continuous_subtypeVal : Continuous (fun x : M.Raw => x.val)))) continuous_const

theorem closed_threshold (m : ℕ) : IsClosed {x : M.Raw | M.cap m ≤ rate (M.H M.input m x)} := by
  have eq : {x : M.Raw | M.cap m ≤ rate (M.H M.input m x)} =
      {x : M.Raw | ∀ n, M.cap m ≤ slope (M.H M.input m x) n} := by
    ext x
    exact lower_rate (M.H_nonneg M.input m x)
  rw [eq]
  apply closed_all
  intro n
  exact isClosed_le continuous_const ((M.H_cont M.input m (n+1)).div_const _)

theorem closed_eligible : IsClosed {x | (M.system upper).Eligible x} := by
  have eq : {x | (M.system upper).Eligible x} =
      {x : M.Raw | ∀ i, M.marginal i x} ∩
      {x : M.Raw | ∀ m, M.cap m ≤ rate (M.H M.input m x)} := by
    ext x
    constructor
    · rintro ⟨hm, he⟩
      exact ⟨hm, fun m => le_of_eq (he m).symm⟩
    · rintro ⟨hm, hl⟩
      exact ⟨hm, fun m => le_antisymm (upper m x (fun i _ => hm i)) (hl m)⟩
  rw [eq]
  exact (closed_all M.closed_marginal).inter (closed_all M.closed_threshold)

theorem compact_joinings : CompactSpace (M.system upper).Joining :=
  isCompact_iff_compactSpace.mp (M.closed_eligible upper).isCompact

theorem conditional_continuous (m n : ℕ) :
    Continuous (fun j : (M.system upper).Joining =>
      M.H M.joint m j.val n - M.H M.output m j.val n) :=
  ((M.H_cont M.joint m n).sub (M.H_cont M.output m n)).comp continuous_subtypeVal

end Model

/-- Use the actual topology of the subtype. -/
def proofTopology (X : Type) [TopologicalSpace X] : JoiningUniformity.Topology X where
  IsOpen := fun U => IsOpen {x | U x}
  full := by simpa only [ofPred_true] using (isOpen_univ : IsOpen (Set.univ : Set X))
  inter := fun _ _ hu hv => IsOpen.inter hu hv
  union := by
    intro E U h
    have eq : {x | ∃ i, U i x} = ⋃ i, {x | U i x} := by ext x; simp
    rw [eq]
    exact isOpen_iUnion h

theorem proofCompact (X : Type) [TopologicalSpace X] [CompactSpace X] :
    JoiningUniformity.Compact (proofTopology X) := by
  intro E U op covers
  classical
  let sets := fun e => {x : X | U e x}
  have cov : (Set.univ : Set X) ⊆ ⋃ e, sets e :=
    fun x _ => Set.mem_iUnion.mpr (covers x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover sets op cov
  refine ⟨s.toList, fun x => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hmem, hu⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, Finset.mem_toList.mpr hmem, hu⟩

theorem limit_iff {u : ℕ → ℝ} {v : ℝ} :
    ComponentLimit.OrderLimit u v ↔ Tendsto u atTop (𝓝 v) := by
  rw [tendsto_order]
  simp only [ComponentLimit.OrderLimit, Filter.eventually_atTop]

#print axioms Model.closed_eligible
#print axioms Model.compact_joinings
#print axioms Model.conditional_continuous
#print axioms proofCompact
#print axioms limit_iff
end CylinderSpace
