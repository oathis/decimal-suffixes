import CircleDigits
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# Stationary two-sided trajectories of an invariant circle law

Every finite window is drawn from a single circle point with law ν,
starting at the earliest observed time or zero, whichever comes first.
Invariance makes the window laws projective. Kolmogorov extension gives
a measure on all integer-indexed paths. Its neighboring coordinates obey
the recursion simultaneously almost everywhere. This also proves shift
invariance, by uniqueness of the projective limit.
-/

open MeasureTheory Filter CircleDigits
noncomputable section
namespace CircleExtension

set_option synthInstance.maxSize 1024

/-- The invertible time shift on all trajectories. -/
def leftShift : (ℤ → Point) ≃ᵐ (ℤ → Point) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  measurable_toFun := Measurable.of_eval (fun i => measurable_pi_apply (i + 1))
  measurable_invFun := Measurable.of_eval (fun i => measurable_pi_apply (i - 1))

def start (J : Finset ℤ) : ℤ := (insert 0 J).min' (Finset.insert_nonempty _ _)

theorem start_le (J : Finset ℤ) (i : J) : start J ≤ i.val :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem i.property)

theorem start_mono {I J : Finset ℤ} (h : J ⊆ I) : start I ≤ start J :=
  Finset.min'_subset (Finset.insert_nonempty 0 J) (Finset.insert_subset_insert 0 h)

def window (a : ℕ) (J : Finset ℤ) (x : Point) (i : J) : Point :=
  (times a)^[(i.val - start J).toNat] x

theorem window_meas (a : ℕ) (J : Finset ℤ) : Measurable (window a J) :=
  Measurable.of_eval (fun i => (measurable_times a).iterate (i.val - start J).toNat)

theorem window_restrict (a : ℕ) {I J : Finset ℤ} (h : J ⊆ I) :
    Finset.restrict₂ (π := fun _ => Point) h ∘ window a I =
      window a J ∘ (times a)^[(start J - start I).toNat] := by
  funext x i
  change (times a)^[(i.val - start I).toNat] x =
    (times a)^[(i.val - start J).toNat] ((times a)^[(start J - start I).toNat] x)
  rw [← Function.iterate_add_apply]
  have h1 := start_le J i
  have h2 := start_mono h
  rw [show (i.val - start J).toNat + (start J - start I).toNat =
    (i.val - start I).toNat by omega]

def laws (a : ℕ) (ν : Measure Point) (J : Finset ℤ) : Measure (J → Point) :=
  ν.map (window a J)

variable {a : ℕ} (ν : Measure Point) [IsProbabilityMeasure ν]

instance laws_probability (a : ℕ) (ν : Measure Point) [IsProbabilityMeasure ν] (J : Finset ℤ) :
    IsProbabilityMeasure (laws a ν J) :=
  (Measure.isProbabilityMeasure_map_iff (window_meas a J).aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure ν] in
theorem laws_projective (inv : MeasurePreserving (times a) ν ν) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ => Point) (laws a ν) := by
  intro I J h
  unfold laws
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ => Point) h) (window_meas a I),
    window_restrict a h, ← Measure.map_map (window_meas a J) (inv.iterate _).measurable,
    (inv.iterate _).map_eq]

theorem exists_path_law (inv : MeasurePreserving (times a) ν ν) :
    ∃ κ : Measure (ℤ → Point), IsProbabilityMeasure κ ∧
      IsProjectiveLimit (α := fun _ : ℤ => Point) κ (laws a ν) := by
  have hg : IsGδ Point := by
    rw [Point, ← Set.Ici_inter_Iio]
    exact isClosed_Ici.isGδ.inter isOpen_Iio.isGδ
  let : TopologicalSpace.IsCompletelyMetrizableSpace Point := hg.isCompletelyMetrizableSpace
  have hp := isProjectiveLimit_projectiveLimit (laws_projective ν inv)
  exact ⟨_, hp.isProbabilityMeasure, hp⟩

variable (κ : Measure (ℤ → Point))
  (hp : IsProjectiveLimit (α := fun _ : ℤ => Point) κ (laws a ν))

include hp in
omit [IsProbabilityMeasure ν] in
theorem marginal (inv : MeasurePreserving (times a) ν ν) (i : ℤ) :
    MeasurePreserving (fun x : ℤ → Point => x i) κ ν := by
  let J : Finset ℤ := {i}
  let j : J := ⟨i, Finset.mem_singleton_self _⟩
  let f : (J → Point) → Point := fun w => w j
  have hm : Measurable f := measurable_pi_apply j
  refine ⟨measurable_pi_apply i, ?_⟩
  change κ.map (f ∘ Finset.restrict (π := fun _ => Point) J) = ν
  rw [← Measure.map_map hm J.measurable_restrict, hp J, laws,
    Measure.map_map hm (window_meas a J)]
  exact (inv.iterate (i - start J).toNat).map_eq

include hp in
omit [IsProbabilityMeasure ν] in
theorem trajectories : ∀ᵐ x ∂κ, ∀ i : ℤ, x (i+1) = times a (x i) := by
  apply ae_all_iff.mpr
  intro i
  let J : Finset ℤ := {i, i+1}
  let j : J := ⟨i, by simp [J]⟩
  let k : J := ⟨i+1, by simp [J]⟩
  let P : (J → Point) → Prop := fun w => w k = times a (w j)
  have hm : MeasurableSet {w | P w} := measurableSet_eq_fun (measurable_pi_apply k)
    ((measurable_times a).comp (measurable_pi_apply j))
  have hre : Measurable (J.restrict (π := fun _ => Point)) := J.measurable_restrict
  change ∀ᵐ x ∂κ, P (J.restrict x)
  rw [← ae_map_iff hre.aemeasurable hm, hp J, laws,
    ae_map_iff (window_meas a J).aemeasurable hm]
  refine Eventually.of_forall fun x => ?_
  have hj : start J ≤ i := start_le J j
  change (times a)^[(i+1 - start J).toNat] x =
    times a ((times a)^[(i - start J).toNat] x)
  rw [show (i+1 - start J).toNat = (i - start J).toNat + 1 by omega,
    Function.iterate_succ_apply']

include hp in
theorem stationary (inv : MeasurePreserving (times a) ν ν) :
    MeasurePreserving leftShift κ κ := by
  refine ⟨leftShift.measurable, IsProjectiveLimit.unique ?_ hp⟩
  intro J
  let F (w : J → Point) (i : J) := times a (w i)
  have hm : Measurable F :=
    Measurable.of_eval fun i => (measurable_times a).comp (measurable_pi_apply i)
  have hr : Measurable (J.restrict (π := fun _ => Point)) := J.measurable_restrict
  have he : J.restrict ∘ leftShift =ᵐ[κ] F ∘ J.restrict := by
    filter_upwards [trajectories ν κ hp] with x hx
    exact funext fun i => hx i.val
  have heq : F ∘ window a J = window a J ∘ times a := by
    funext x i
    let d := (i.val - start J).toNat
    change times a ((times a)^[d] x) = (times a)^[d] (times a x)
    rw [← Function.iterate_succ_apply' (times a) d x, Function.iterate_succ_apply]
  rw [Measure.map_map hr leftShift.measurable, Measure.map_congr he,
    ← Measure.map_map hm hr, hp J, laws, Measure.map_map hm (window_meas a J),
    heq, ← Measure.map_map (window_meas a J) inv.measurable, inv.map_eq]

#print axioms window_restrict
#print axioms laws_projective
#print axioms exists_path_law
#print axioms marginal
#print axioms trajectories
#print axioms stationary
end CircleExtension
