import CircleDigits
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The digit array lift and projection of real circle laws

Here a circle point is represented by its unique member of [0,1),
using the Borel sets and explicit reduction modulo one. In each array
the output at index m represents the sum of the first m+1 inputs.

We prove closedness and compactness of the support constraints on
individual arrays, and construct the equivariant lift of a law. These
facts are distinct from compactness of a family of probability measures,
entropy identities and ergodic decomposition.
-/

open CircleDigits SymbolicCarries MeasureTheory
noncomputable section
namespace CircleArrays
variable {a : ℕ}

abbrev Inputs := ℕ → Point
abbrev Arrays (a : ℕ) := (ℕ → Digits a) × (ℕ → Digits a)

def sumAt (m : ℕ) (x : Inputs) := sumPoint ((List.range (m+1)).map x)

def transform (a : ℕ) (x : Inputs) : Inputs := fun i => times a (x i)
def advance (w : Arrays a) : Arrays a := (shift ∘ w.1, shift ∘ w.2)

def project (w : Arrays a) : Inputs := fun i => imagePoint (w.1 i)
def output (m : ℕ) (w : Arrays a) := imagePoint (w.2 m)

def lift (ha : 2 ≤ a) (x : Inputs) : Arrays a :=
  (fun i => encode ha (x i), fun m => encode ha (sumAt m x))

def Support (w : Arrays a) : Prop := ∀ m, sumAt m (project w) = output m w

theorem project_lift (ha : 2 ≤ a) (x : Inputs) : project (lift ha x) = x :=
  funext (fun i => right_inverse ha (x i))

theorem support_lift (ha : 2 ≤ a) (x : Inputs) : Support (lift ha x) := by
  intro m
  rw [project_lift]
  exact (right_inverse ha (sumAt m x)).symm

def streams (m : ℕ) (w : Arrays a) : List (Digits a) := (List.range (m+1)).map w.1

theorem support_sum (ha : 2 ≤ a) {w : Arrays a} (hw : Support w) (m : ℕ) :
    IsSum ((streams m w).map (row ha)) (row ha (w.2 m)) := by
  rw [isSum_iff, streams, List.map_map]
  exact hw m

/-- Reduction modulo one has discontinuities as a real-valued map.
The support is nevertheless closed since the sum minus the output has to
lie in the closed set of integer translates of zero. -/
theorem closed_support (ha : 2 ≤ a) : IsClosed {w : Arrays a | Support w} := by
  let f := fun (m : ℕ) (w : Arrays a) =>
    ((List.range (m+1)).map (fun i => value (w.1 i))).sum - value (w.2 m)
  have eq : {w : Arrays a | Support w} =
      ⋂ m, f m ⁻¹' (Set.range (Int.cast : ℤ → ℝ)) := by
    ext w
    rw [Set.mem_iInter]
    apply forall_congr'
    intro m
    change sumPoint ((List.range (m+1)).map (project w)) = imagePoint (w.2 m) ↔
      ∃ z : ℤ, (z : ℝ) = f m w
    have h : (List.range (m+1)).map (project w) = (streams m w).map imagePoint := by
      rw [streams, List.map_map]
      rfl
    rw [h, sum_mod_one, imagePoint, reduce_eq]
    apply exists_congr
    intro z
    simp only [streams, List.map_map, Function.comp_def, f, eq_sub_iff_add_eq,
      add_comm (z : ℝ), eq_comm]
  rw [eq]
  apply isClosed_iInter
  intro m
  apply Int.isClosedEmbedding_coe_real.isClosed_range.preimage
  have h : Continuous (fun w : Arrays a =>
      ((List.range (m+1)).map (fun i => value (w.1 i))).sum) :=
    continuous_list_sum (f := fun i (w : Arrays a) => value (w.1 i)) _
      (fun i _ => (continuous_value ha).comp ((continuous_apply i).comp continuous_fst))
  exact h.sub ((continuous_value ha).comp ((continuous_apply m).comp continuous_snd))

theorem compact_support (ha : 2 ≤ a) : IsCompact {w : Arrays a | Support w} :=
  (closed_support ha).isCompact

theorem transform_sum (a m : ℕ) (x : Inputs) :
    sumAt m (transform a x) = times a (sumAt m x) := by
  suffices h : ∀ is : List ℕ, sumPoint (is.map (transform a x)) =
      times a (sumPoint (is.map x)) from h _
  intro is
  let r := (is.map (fun i => (x i).val)).sum
  have eq : Int.fract ((a : ℝ) * Int.fract r) = Int.fract ((a : ℝ) * r) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨(a : ℤ) * (-⌊r⌋), ?_⟩
    rw [← mul_sub, Int.fract_sub_self, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  apply Subtype.ext
  unfold sumPoint times reduce transform
  simp only [List.map_map, Function.comp_def]
  rw [eq]
  unfold r
  rw [← List.sum_map_mul_left]
  clear eq r
  change Int.fract (is.map (fun i => Int.fract ((a : ℝ) * (x i).val))).sum =
    Int.fract (is.map (fun i => (a : ℝ) * (x i).val)).sum
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_comm, Int.fract_add_fract, add_comm, ← Int.fract_add_fract,
      ih, Int.fract_add_fract]

theorem lift_transform (ha : 2 ≤ a) (x : Inputs) :
    advance (lift ha x) = lift ha (transform a x) := by
  refine Prod.ext (funext fun i => (encode_times ha (x i)).symm) ?_
  funext m
  change shift (encode ha (sumAt m x)) = encode ha (sumAt m (transform a x))
  rw [transform_sum, encode_times]

theorem project_advance (ha : 2 ≤ a) (w : Arrays a) :
    project (advance w) = transform a (project w) := funext fun _ => shift_factor ha _

theorem support_advance (ha : 2 ≤ a) {w : Arrays a} (h : Support w) :
    Support (advance w) := by
  intro m
  rw [project_advance ha, transform_sum, h m]
  exact (shift_factor ha (w.2 m)).symm

theorem measurable_sumAt (m : ℕ) : Measurable (sumAt m) := by
  have h (is : List ℕ) : Measurable (fun x : Inputs => (is.map (fun i => (x i).val)).sum) := by
    induction is with
    | nil => exact measurable_const
    | cons i is ih =>
      simpa only [List.map_cons, List.sum_cons, id_eq] using
        (Measurable.eval (a := i) measurable_id).subtypeVal.fun_add ih
  unfold sumAt sumPoint
  simp only [List.map_map, Function.comp_def]
  exact measurable_reduce.comp (h _)

theorem measurable_transform (a : ℕ) : Measurable (transform a) :=
  Measurable.of_eval fun _ => (measurable_times a).comp measurable_id.eval

theorem measurable_lift (ha : 2 ≤ a) : Measurable (lift ha) :=
  by
    unfold lift
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurable_encode ha).comp (measurable_id.eval (a := i))
    · exact Measurable.of_eval fun m => (measurable_encode ha).comp (measurable_sumAt m)

theorem continuous_advance : Continuous (advance (a := a)) :=
  by
    unfold advance
    apply Continuous.prodMk
    · exact continuous_pi_iff.mpr fun i =>
        continuous_shift.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_pi_iff.mpr fun i =>
        continuous_shift.comp ((continuous_apply i).comp continuous_snd)

theorem measurable_advance : Measurable (advance (a := a)) := by
  unfold advance
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i =>
      continuous_shift.measurable.comp (measurable_fst.eval (a := i))
  · exact Measurable.of_eval fun i =>
      continuous_shift.measurable.comp (measurable_snd.eval (a := i))

theorem measurable_project (ha : 2 ≤ a) : Measurable (project (a := a)) :=
  Measurable.of_eval fun _ => (measurable_imagePoint ha).comp measurable_fst.eval

theorem measurable_output (ha : 2 ≤ a) (m : ℕ) :
    Measurable (output (a := a) m) := (measurable_imagePoint ha).comp measurable_snd.eval

/-! ## Pushforwards for arbitrary laws -/

theorem lift_probability (ha : 2 ≤ a) (μ : Measure Inputs) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (lift ha)) := by
  constructor
  rw [Measure.map_apply (measurable_lift ha) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem lift_support_ae (ha : 2 ≤ a) (μ : Measure Inputs) :
    ∀ᵐ w ∂μ.map (lift ha), Support w :=
  (ae_map_iff (measurable_lift ha).aemeasurable (closed_support ha).measurableSet).mpr
    (Filter.Eventually.of_forall (support_lift ha))

theorem recover (ha : 2 ≤ a) (μ : Measure Inputs) :
    (μ.map (lift ha)).map project = μ := by
  rw [Measure.map_map (measurable_project ha) (measurable_lift ha),
    show project ∘ lift ha = id from funext (project_lift ha), Measure.map_id]

theorem lift_invariant (ha : 2 ≤ a) (μ : Measure Inputs) (inv : μ.map (transform a) = μ) :
    (μ.map (lift ha)).map advance = μ.map (lift ha) := by
  rw [Measure.map_map measurable_advance (measurable_lift ha),
    show advance ∘ lift ha = lift ha ∘ transform a from funext (lift_transform ha),
    ← Measure.map_map (measurable_lift ha) (measurable_transform a), inv]

theorem project_invariant (ha : 2 ≤ a) (μ : Measure (Arrays a)) (inv : μ.map advance = μ) :
    (μ.map project).map (transform a) = μ.map project := by
  rw [Measure.map_map (measurable_transform a) (measurable_project ha),
    show transform a ∘ project = project ∘ advance from
      (funext (project_advance ha)).symm,
    ← Measure.map_map (measurable_project ha) measurable_advance, inv]

theorem lift_marginal (ha : 2 ≤ a) (μ : Measure Inputs) (ν : Measure Point)
    (i : ℕ) (marginal : μ.map (fun x => x i) = ν) :
    (μ.map (lift ha)).map (fun w => w.1 i) = ν.map (encode ha) := by
  have hm : Measurable (fun x : Inputs => x i) := measurable_id.eval
  rw [Measure.map_map measurable_fst.eval (measurable_lift ha), ← marginal,
    Measure.map_map (measurable_encode ha) hm]
  rfl

theorem lift_output (ha : 2 ≤ a) (μ : Measure Inputs) (m : ℕ) :
    (μ.map (lift ha)).map (fun w => w.2 m) = (μ.map (sumAt m)).map (encode ha) := by
  rw [Measure.map_map measurable_snd.eval (measurable_lift ha),
    Measure.map_map (measurable_encode ha) (measurable_sumAt m)]
  rfl

theorem output_law (ha : 2 ≤ a) (μ : Measure (Arrays a))
    (supported : ∀ᵐ w ∂μ, Support w) (m : ℕ) :
    μ.map (output m) = (μ.map project).map (sumAt m) := by
  rw [Measure.map_map (measurable_sumAt m) (measurable_project ha)]
  exact Measure.map_congr (supported.mono fun _ h => (h m).symm)

#print axioms support_sum
#print axioms compact_support
#print axioms lift_transform
#print axioms support_advance
#print axioms measurable_lift
#print axioms lift_probability
#print axioms lift_support_ae
#print axioms recover
#print axioms lift_invariant
#print axioms project_invariant
#print axioms lift_marginal
#print axioms lift_output
#print axioms output_law
end CircleArrays
