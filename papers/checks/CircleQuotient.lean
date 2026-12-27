import ConvolutionTheorem
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hausdorff dimension on the metric quotient circle

Although the canonical interval coordinates have a jump at the cut, the
quotient map is isometric on each half. Thus no regularity of the sets
is needed to compare dimensions, and the lower dimensions of all laws
agree under the measurable change of coordinates.
-/
open HeavyCells MeasureTheory CircleDigits CircleRefinement CircleJoinings Set Filter
open scoped Topology
noncomputable section
namespace CircleQuotient
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

abbrev Circle := AddCircle (1:ℝ)

private def interval : Point ≃ᵐ Ico (0 : ℝ) (0 + 1) where
  toFun x := ⟨x.val, by simp⟩
  invFun y := ⟨y.val, by simpa using y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by apply Measurable.subtype_mk; exact measurable_subtypeVal
  measurable_invFun := by apply Measurable.subtype_mk; exact measurable_subtypeVal

def wrap : Point ≃ᵐ Circle := interval.trans (AddCircle.measurableEquivIco 1 0).symm

theorem wrap_apply (x : Point) : wrap x = (x.val : Circle) := by
  change (AddCircle.equivIco (1:ℝ) 0).symm (interval x) = _
  rw [Equiv.symm_apply_eq]
  exact (AddCircle.equivIco_coe_eq (show x.val ∈ Ico (0:ℝ) (0+1) by simp)).symm

theorem piece (E : Set Point) (h : ∀ x ∈ E, ∀ y ∈ E, |x.val - y.val| ≤ 1 / 2) :
    dimH (wrap '' E) = dimH (Subtype.val '' E : Set ℝ) := by
  have w : Isometry (fun x : E => wrap x.val) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, wrap_apply, wrap_apply, ← AddCircle.coe_sub,
      Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one]; exact h x.val x.property y.val y.property)
  have v : Isometry (fun x : E => x.val.val) :=
    isometry_subtypeVal.comp isometry_subtypeVal
  have eq (Y : Type) (f : Point → Y) : (fun x : E => f x.val) '' univ = f '' E := by
    ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,trivial,rfl⟩
  rw [← eq _ wrap, ← eq _ Subtype.val, w.dimH_image, v.dimH_image]

theorem dim_image (E : Set Point) :
    dimH (wrap '' E) = dimH (Subtype.val '' E : Set ℝ) := by
  let A := {x ∈ E | x.val ≤ 1 / 2}
  let B := {x ∈ E | 1 / 2 ≤ x.val}
  have e : E = A ∪ B := by
    ext x
    exact ⟨fun hx => (le_total x.val (1 / 2)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩),
      fun h => h.elim (fun ha => ha.1) (fun hb => hb.1)⟩
  have a : dimH (wrap '' A) = dimH (Subtype.val '' A : Set ℝ) := by
    apply piece
    intro x hx y hy
    rw [abs_le]
    constructor <;> linarith only [x.property.1, y.property.1, hx.2, hy.2]
  have b : dimH (wrap '' B) = dimH (Subtype.val '' B : Set ℝ) := by
    apply piece
    intro x hx y hy
    rw [abs_le]
    constructor <;> linarith only [x.property.2, y.property.2, hx.2, hy.2]
  rw [e, image_union, image_union, dimH_union, dimH_union, a, b]

def lower (σ : Measure Circle) : ℝ :=
  sInf {r : ℝ | ∃ E : Set Circle, MeasurableSet E ∧ 0 < σ E ∧ r = (dimH E).toReal}

theorem lower_map (σ : Measure Point) : lower (σ.map wrap) = lowerDim σ := by
  unfold lower lowerDim
  congr 1
  ext r
  constructor
  · rintro ⟨E, he, hp, rfl⟩
    rw [Measure.map_apply wrap.measurable he] at hp
    refine ⟨wrap ⁻¹' E, he.preimage wrap.measurable, hp, ?_⟩
    rw [← dim_image, image_preimage_eq E wrap.surjective]
  · rintro ⟨E, he, hp, rfl⟩
    have hw := wrap.measurableSet_image.mpr he
    refine ⟨wrap '' E, hw, ?_, by rw [dim_image]⟩
    rwa [Measure.map_apply wrap.measurable hw, preimage_image_eq E wrap.injective]

theorem main {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
    (he : Ergodic (times a) ν) (hp : 0 < circleRate ha ν) :
    Tendsto (fun m => lower ((finitePower ν m).map wrap)) atTop (𝓝 1) := by
  simp only [lower_map]
  exact ConvolutionTheorem.main ha ν he hp

#print axioms wrap
#print axioms dim_image
#print axioms lower_map
#print axioms main
end CircleQuotient
