import CircleTails

/-!
# Canonical prefix conditional expectations

A finite measurable observation can be a cell label, a tuple of digits
including past observations, or any other finite-range key. The conditional
mean on a key is the ratio of the restricted integral to the mass. We
verify the weighted testing identity, the set integral identity for every
union of fibers, and the tower identity for nested observations.
The circle specialization applies these results to both tail moments.
-/
noncomputable section
open Finset MeasureTheory Filter CircleDigits CircleRefinement
open scoped Topology
namespace PrefixTree

variable {Θ I J : Type*} [MeasurableSpace Θ] (κ : Measure Θ)

/-- The value on a null fiber is zero by the field's division convention. -/
def ratio (key : Θ → I) (Y : Θ → ℝ) (r : I) : ℝ :=
  (∫ θ in {θ | key θ = r}, Y θ ∂κ) / κ.real {θ | key θ = r}

section FiniteKeys

variable (key : Θ → I) (finite : (Set.range key).Finite)
  (fibers : ∀ r, MeasurableSet {θ | key θ = r})

omit [MeasurableSpace Θ] in
private theorem split_key (F : I → Θ → ℝ) :
    (fun θ => F (key θ) θ) =
      fun θ => ∑ r ∈ finite.toFinset, {θ | key θ = r}.indicator (F r) θ := by
  classical
  funext θ
  have h : key θ ∈ finite.toFinset := finite.mem_toFinset.mpr (Set.mem_range_self θ)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, sum_ite_eq, ite_eq_left h]

include fibers in
private theorem split_integral (F : I → Θ → ℝ) (h : ∀ r, Integrable (F r) κ) :
    (∫ θ, F (key θ) θ ∂κ) =
      ∑ r ∈ finite.toFinset, ∫ θ in {θ | key θ = r}, F r θ ∂κ := by
  rw [split_key key finite F, integral_finsetSum _ (fun r _ => (h r).indicator (fibers r))]
  exact sum_congr rfl (fun r _ => integral_indicator (fibers r))

include finite fibers in
theorem ratio_measurable (Y : Θ → ℝ) : Measurable (fun θ => ratio κ key Y (key θ)) := by
  rw [split_key key finite (fun r _ => ratio κ key Y r)]
  exact Finset.measurable_fun_sum _ (fun r _ => measurable_const.indicator (fibers r))

variable [IsFiniteMeasure κ]

include finite fibers in
theorem ratio_integrable (Y : Θ → ℝ) : Integrable (fun θ => ratio κ key Y (key θ)) κ := by
  rw [split_key key finite (fun r _ => ratio κ key Y r)]
  exact integrable_finsetSum _ (fun r _ => (integrable_const _).indicator (fibers r))

theorem ratio_mass (Y : Θ → ℝ) (r : I) :
    κ.real {θ | key θ = r} * ratio κ key Y r = ∫ θ in {θ | key θ = r}, Y θ ∂κ := by
  by_cases hz : κ.real {θ | key θ = r} = 0
  · rw [hz, zero_mul, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz),
      integral_zero_measure]
  exact mul_div_cancel₀ _ hz

include finite fibers in
theorem ratio_test (Y : Θ → ℝ) (hy : Integrable Y κ) (W : I → ℝ) :
    (∫ θ, W (key θ) * ratio κ key Y (key θ) ∂κ) = ∫ θ, W (key θ) * Y θ ∂κ := by
  rw [split_integral κ key finite fibers (fun r _ => W r * ratio κ key Y r)
    (fun _ => integrable_const _), split_integral κ key finite fibers
    (fun r θ => W r * Y θ) (fun r => hy.const_mul _)]
  apply sum_congr rfl
  intro r _
  rw [setIntegral_const, smul_eq_mul, mul_left_comm, ratio_mass, integral_const_mul]

include finite fibers in
theorem ratio_conditional (Y : Θ → ℝ) (hy : Integrable Y κ)
    (s : Set I) (hs : MeasurableSet (key ⁻¹' s)) :
    (∫ θ in key ⁻¹' s, ratio κ key Y (key θ) ∂κ) = ∫ θ in key ⁻¹' s, Y θ ∂κ := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs]
  have aux (G : Θ → ℝ) : (key ⁻¹' s).indicator G =
      fun θ => (if key θ ∈ s then (1:ℝ) else 0) * G θ := by
    funext θ
    by_cases h : key θ ∈ s <;> simp [Set.indicator, h]
  rw [aux, aux]
  exact ratio_test κ key finite fibers Y hy (fun r => if r ∈ s then 1 else 0)

include finite fibers in
/-- If a finer observation determines a coarser observation, averaging
its conditional means over a coarser fiber recovers the coarser mean. -/
theorem ratio_tower (small : Θ → J) (hsmall : ∀ r, MeasurableSet {θ | small θ = r})
    (project : I → J) (refines : ∀ θ, small θ = project (key θ))
    (Y : Θ → ℝ) (hy : Integrable Y κ) :
    ratio κ small (fun θ => ratio κ key Y (key θ)) = ratio κ small Y := by
  funext r
  let s := {i | project i = r}
  have hs : {θ | small θ = r} = key ⁻¹' s := by
    ext θ
    change small θ = r ↔ project (key θ) = r
    rw [refines]
  have eq := ratio_conditional κ key finite fibers Y hy s (hs ▸ hsmall r)
  rw [← hs] at eq
  exact congrArg (· / κ.real {θ | small θ = r}) eq

end FiniteKeys

section Circle

variable {a : ℕ} (ha : 2 ≤ a) (X : Θ → Point)

/-- Exact finite conditional moment of the time-j circle tail given the
integer prefix observed at time zero. -/
def circleMoment (k j r : ℕ) : ℝ :=
  ratio κ (fun θ => (cell ha j (X θ)).val) (fun θ => ((times a)^[j] (X θ)).val^k) r

omit [MeasurableSpace Θ] in
theorem circle_finite (j : ℕ) : (Set.range (fun θ => (cell ha j (X θ)).val)).Finite := by
  apply (Set.finite_range (fun x : Fin (a^j) => x.val)).subset
  rintro _ ⟨θ, rfl⟩
  exact ⟨cell ha j (X θ), rfl⟩

theorem circle_fibers (hX : Measurable X) (j r : ℕ) :
    MeasurableSet {θ | (cell ha j (X θ)).val = r} :=
  (measurableSet_singleton r).preimage
    ((measurable_of_finite (fun i : Fin (a^j) => i.val)).comp (circle_meas ha X hX j))

variable [IsProbabilityMeasure κ]

theorem circle_test (hX : Measurable X) (k j : ℕ) (W : ℕ → ℝ) :
    (∫ θ, W (cell ha j (X θ)).val * circleMoment κ ha X k j (cell ha j (X θ)).val ∂κ) =
      ∫ θ, W (cell ha j (X θ)).val * ((times a)^[j] (X θ)).val^k ∂κ := by
  have hi : Integrable (fun θ => ((times a)^[j] (X θ)).val^k) κ := by
    apply Integrable.of_bound ((circle_tail_meas a X hX j).pow_const k).aestronglyMeasurable 1
    refine Eventually.of_forall fun θ => ?_
    have h := ((times a)^[j] (X θ)).property
    change ‖((times a)^[j] (X θ)).val^k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 _)]
    exact pow_le_one₀ h.1 h.2.le
  exact ratio_test κ _ (circle_finite ha X j) (circle_fibers ha X hX j) _ hi W

end Circle

theorem circle_nested {a : ℕ} (ha : 2 ≤ a) (x : Point)
    {i j : ℕ} (hij : i ≤ j) :
    (cell ha i x).val = (cell ha j x).val / a^(j-i) := by
  have e : (((cell ha i x).val:ℝ) + ((times a)^[i] x).val) * (a:ℝ)^(j-i) =
      ((cell ha j x).val:ℝ) + ((times a)^[j] x).val := by
    rw [← circle_digits, ← circle_digits, mul_right_comm, ← pow_add, Nat.add_sub_of_le hij]
  have hq : 0 < (a:ℝ)^(j-i) := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have h := ((times a)^[i] x).property
  have k := ((times a)^[j] x).property
  have lo : ((cell ha i x).val:ℝ) * (a:ℝ)^(j-i) < ((cell ha j x).val:ℝ) + 1 := by
    linarith only [mul_nonneg h.1 hq.le, k.2, e]
  have hi : ((cell ha j x).val:ℝ) < (((cell ha i x).val:ℝ) + 1) * (a:ℝ)^(j-i) := by
    linarith only [mul_lt_mul_of_pos_right h.2 hq, k.1, e]
  symm
  apply Nat.div_eq_of_lt_le
  · apply Nat.lt_add_one_iff.mp
    exact_mod_cast lo
  · exact_mod_cast hi

/-- Tower law for a common observable and the actual nested cell labels.
The target Y is fixed when the partition is refined. -/
theorem circle_tower [IsProbabilityMeasure κ] {a : ℕ} (ha : 2 ≤ a)
    (X : Θ → Point) (hX : Measurable X) {i j : ℕ} (hij : i ≤ j)
    (Y : Θ → ℝ) (hy : Integrable Y κ) :
    ratio κ (fun θ => (cell ha i (X θ)).val)
      (fun θ => ratio κ (fun t => (cell ha j (X t)).val) Y (cell ha j (X θ)).val) =
    ratio κ (fun θ => (cell ha i (X θ)).val) Y :=
  ratio_tower κ _ (circle_finite ha X j) (circle_fibers ha X hX j)
    _ (circle_fibers ha X hX i) (fun r => r / a^(j-i))
    (fun θ => circle_nested ha (X θ) hij) Y hy

/-- With the two L¹ limits as inputs, the testing identities and every
finite truncation estimate are consequences of the canonical ratios. -/
def FullMoments.ofRatios [IsProbabilityMeasure κ] {a : ℕ} (ha : 2 ≤ a)
    (p : ∀ n, Fin (a^n) → ℝ) (nn : ∀ n x, 0 ≤ p n x) (tot : ∀ n, ∑ x, p n x = 1)
    (X : Θ → Point) (hX : Measurable X) (m1 m2 : ℕ → Θ → ℝ)
    (limit1 : Tendsto (fun j =>
      ∫ θ, |m1 j θ - circleMoment κ ha X 1 j (cell ha j (X θ)).val| ∂κ) atTop (𝓝 0))
    (limit2 : Tendsto (fun j =>
      ∫ θ, |m2 j θ - circleMoment κ ha X 2 j (cell ha j (X θ)).val| ∂κ) atTop (𝓝 0)) :
    FullMoments κ ha p nn tot (fun n θ => cell ha n (X θ)) m1 m2 :=
  FullMoments.ofCircle κ ha p nn tot X hX m1 m2 (circleMoment κ ha X 1) (circleMoment κ ha X 2)
    (fun j W => by simpa only [pow_one] using circle_test κ ha X hX 1 j W)
    (circle_test κ ha X hX 2) limit1 limit2

#print axioms ratio_measurable
#print axioms ratio_integrable
#print axioms ratio_test
#print axioms ratio_conditional
#print axioms ratio_tower
#print axioms circle_tower
#print axioms FullMoments.ofRatios
end PrefixTree
