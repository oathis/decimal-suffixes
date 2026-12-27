import CanonicalTails

/-!
# Stationary transport to an increasing sequence of past partitions

The forward cell at depth j and the tail at time j become the last j
digits before the present and the fixed current point, respectively.
For an invertible measure-preserving system this change of variables
preserves the exact conditional ratios and their L¹ discrepancies.
The past cells refine by taking the suffix of the longer word.
-/

noncomputable section
open Finset MeasureTheory Filter CircleDigits CircleRefinement
open scoped Topology
namespace PrefixTree

section Coding
variable {Θ : Type*} [MeasurableSpace Θ] {a : ℕ} (ha : 2 ≤ a)
  (T : Θ ≃ᵐ Θ) (X : Θ → Point)

/-- A label for the past j digits, ending immediately before time zero. -/
def pastKey (j : ℕ) (θ : Θ) : ℕ := (cell ha j (X ((T.symm)^[j] θ))).val

theorem past_shift (j : ℕ) (θ : Θ) :
    pastKey ha T X j (T^[j] θ) = (cell ha j (X θ)).val := by
  have left : Function.LeftInverse T.symm T := T.symm_apply_apply
  rw [pastKey, left.iterate j θ]

theorem past_finite (j : ℕ) : (Set.range (pastKey ha T X j)).Finite :=
  circle_finite ha (fun θ => X ((T.symm)^[j] θ)) j

theorem past_fibers (hX : Measurable X) (j r : ℕ) :
    MeasurableSet {θ | pastKey ha T X j θ = r} :=
  circle_fibers ha (fun θ => X ((T.symm)^[j] θ))
    (hX.comp (T.symm.measurable.iterate j)) j r

omit [MeasurableSpace Θ] in
theorem circle_suffix (x : Point) (i k : ℕ) :
    (cell ha (i+k) x).val % a^i = (cell ha i ((times a)^[k] x)).val := by
  have e := circle_digits ha (i+k) x
  rw [pow_add, mul_assoc, circle_digits ha k x, mul_add,
    circle_digits ha i ((times a)^[k] x), Function.iterate_add_apply] at e
  have h : ((cell ha (i+k) x).val:ℝ) =
      (a:ℝ)^i * (cell ha k x).val + (cell ha i ((times a)^[k] x)).val := by
    linarith only [e]
  have hn : (cell ha (i+k) x).val =
      a^i * (cell ha k x).val + (cell ha i ((times a)^[k] x)).val := by exact_mod_cast h
  rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (cell ha i ((times a)^[k] x)).isLt]

theorem orbit_factor (equiv : ∀ θ, X (T θ) = times a (X θ)) (j : ℕ) (θ : Θ) :
    X (T^[j] θ) = (times a)^[j] (X θ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', equiv, ih, Function.iterate_succ_apply']

theorem past_nested (equiv : ∀ θ, X (T θ) = times a (X θ))
    {i j : ℕ} (hij : i ≤ j) (θ : Θ) :
    pastKey ha T X i θ = pastKey ha T X j θ % a^i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have right : Function.LeftInverse T T.symm := T.apply_symm_apply
  have e : T^[k] ((T.symm)^[i+k] θ) = (T.symm)^[i] θ := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact right.iterate k _
  rw [pastKey, pastKey, circle_suffix, ← orbit_factor T X equiv, e]

section Integrals
variable (κ : Measure Θ)

theorem integral_shift (hT : MeasurePreserving T κ κ) (j : ℕ) (F : Θ → ℝ) :
    (∫ θ, F (T^[j] θ) ∂κ) = ∫ θ, F θ ∂κ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (hT.integral_comp' (fun t => F (T^[j] t))).trans ih

/-- Pointwise equality of the two ratios, also on null cells. -/
theorem ratio_shift (hT : MeasurePreserving T κ κ)
    (j : ℕ) (key : Θ → ℕ) (hk : ∀ r, MeasurableSet {θ | key θ = r})
    (Y : Θ → ℝ) (r : ℕ) :
    ratio κ (fun θ => key (T^[j] θ)) (fun θ => Y (T^[j] θ)) r = ratio κ key Y r := by
  let s := {θ | key θ = r}
  have hs : MeasurableSet s := hk r
  have h := hT.iterate j
  change (∫ θ in T^[j] ⁻¹' s, Y (T^[j] θ) ∂κ) / κ.real (T^[j] ⁻¹' s) =
    (∫ θ in s, Y θ ∂κ) / κ.real s
  rw [h.measureReal_preimage hs.nullMeasurableSet, ← integral_indicator (hs.preimage h.measurable),
    ← integral_indicator hs, ← integral_shift T κ hT j (s.indicator Y)]
  apply congrArg (· / κ.real s)
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  by_cases e : T^[j] θ ∈ s <;> simp [Set.indicator, e]
end Integrals
end Coding

variable {Θ : Type*} [MeasurableSpace Θ] (κ : Measure Θ) {a : ℕ} (ha : 2 ≤ a)
  (T : Θ ≃ᵐ Θ) (X : Θ → Point)

/-- Conditional mean of a fixed power of the present coordinate, given
the last j observations of its past. -/
def pastMoment (k j : ℕ) (θ : Θ) :=
  ratio κ (pastKey ha T X j) (fun t => (X t).val ^ k) (pastKey ha T X j θ)

theorem past_measurable (hX : Measurable X) (k j : ℕ) :
    Measurable (pastMoment κ ha T X k j) :=
  ratio_measurable κ _ (past_finite ha T X j) (past_fibers ha T X hX j) _

theorem past_integrable [IsProbabilityMeasure κ] (hX : Measurable X) (k j : ℕ) :
    Integrable (pastMoment κ ha T X k j) κ :=
  ratio_integrable κ _ (past_finite ha T X j) (past_fibers ha T X hX j) _

theorem present_integrable [IsProbabilityMeasure κ] (hX : Measurable X) (k : ℕ) :
    Integrable (fun t => (X t).val ^ k) κ := by
  apply Integrable.of_bound ((measurable_subtypeVal.comp hX).pow_const k).aestronglyMeasurable 1
  refine Eventually.of_forall fun θ => ?_
  have h := (X θ).property
  change ‖(X θ).val^k‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 _)]
  exact pow_le_one₀ h.1 h.2.le

theorem past_test [IsProbabilityMeasure κ] (hX : Measurable X)
    (k j : ℕ) (W : ℕ → ℝ) :
    (∫ θ, W (pastKey ha T X j θ) * pastMoment κ ha T X k j θ ∂κ) =
      ∫ θ, W (pastKey ha T X j θ) * (X θ).val^k ∂κ :=
  ratio_test κ _ (past_finite ha T X j) (past_fibers ha T X hX j) _
    (present_integrable κ X hX k) W

/-- Exact finite tower identity for the fixed observable at nested past
depths. -/
theorem past_tower [IsProbabilityMeasure κ] (hX : Measurable X)
    (equiv : ∀ θ, X (T θ) = times a (X θ)) (k : ℕ) {i j : ℕ} (hij : i ≤ j) (θ : Θ) :
    ratio κ (pastKey ha T X i) (pastMoment κ ha T X k j) (pastKey ha T X i θ) =
      pastMoment κ ha T X k i θ := by
  have e := ratio_tower κ _ (past_finite ha T X j) (past_fibers ha T X hX j)
    _ (past_fibers ha T X hX i) (fun r => r % a^i) (past_nested ha T X equiv hij)
    _ (present_integrable κ X hX k)
  exact congrFun e (pastKey ha T X i θ)

theorem circleMoment_past (hT : MeasurePreserving T κ κ) (hX : Measurable X)
    (equiv : ∀ θ, X (T θ) = times a (X θ)) (k j : ℕ) (θ : Θ) :
    circleMoment κ ha X k j (cell ha j (X θ)).val = pastMoment κ ha T X k j (T^[j] θ) := by
  have e := ratio_shift T κ hT j _ (past_fibers ha T X hX j)
    (fun t => (X t).val ^ k) (cell ha j (X θ)).val
  simp only [past_shift, orbit_factor T X equiv] at e
  rw [pastMoment, past_shift]
  exact e

theorem past_error (hT : MeasurePreserving T κ κ) (hX : Measurable X)
    (equiv : ∀ θ, X (T θ) = times a (X θ)) (m : Θ → ℝ) (k j : ℕ) :
    (∫ θ, |m (T^[j] θ) - circleMoment κ ha X k j (cell ha j (X θ)).val| ∂κ) =
      ∫ θ, |m θ - pastMoment κ ha T X k j θ| ∂κ := by
  simp only [circleMoment_past κ ha T X hT hX equiv]
  exact integral_shift T κ hT j (fun θ => |m θ - pastMoment κ ha T X k j θ|)

/-- Only the limits for the fixed powers of the present coordinate on
the increasing past partitions remain as moment inputs. -/
def FullMoments.ofStationaryPast [IsProbabilityMeasure κ]
    (p : ∀ n, Fin (a^n) → ℝ) (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
    (U : Θ ≃ᵐ Θ) (hU : MeasurePreserving U κ κ) (Z : Θ → Point) (hZ : Measurable Z)
    (equiv : ∀ θ, Z (U θ) = times a (Z θ)) (m1 m2 : Θ → ℝ)
    (limit1 : Tendsto (fun j => ∫ θ, |m1 θ - pastMoment κ ha U Z 1 j θ| ∂κ) atTop (𝓝 0))
    (limit2 : Tendsto (fun j => ∫ θ, |m2 θ - pastMoment κ ha U Z 2 j θ| ∂κ) atTop (𝓝 0)) :
    FullMoments κ ha p nn tot (fun n θ => cell ha n (Z θ))
      (fun j θ => m1 (U^[j] θ)) (fun j θ => m2 (U^[j] θ)) :=
  FullMoments.ofRatios κ ha p nn tot Z hZ _ _
    (by simpa only [past_error κ ha U Z hU hZ equiv] using limit1)
    (by simpa only [past_error κ ha U Z hU hZ equiv] using limit2)

#print axioms past_nested
#print axioms ratio_shift
#print axioms past_measurable
#print axioms past_integrable
#print axioms past_tower
#print axioms past_error
#print axioms FullMoments.ofStationaryPast
end PrefixTree
