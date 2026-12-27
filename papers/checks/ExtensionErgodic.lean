import CircleErgodic

open CircleDigits CircleJoinings MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace CircleExtension
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

/-! Ergodicity of a two-sided natural extension.

On paths satisfying the orbit identity, any finite family of observations
is a measurable function of its earliest coordinate. The sets determined
a.e. by one such observation therefore form a generating π-system. -/

private abbrev Paths := ℤ → Point

private def coord (i : ℤ) (x : Paths) := x i

private theorem coord_meas (i : ℤ) : Measurable (coord i) := measurable_id.eval

private def cylinders (κ : Measure Paths) : Set (Set Paths) :=
  {S | MeasurableSet S ∧ ∃ i : ℤ, ∃ B : Set Point, MeasurableSet B ∧ S =ᵐ[κ] coord i ⁻¹' B}

private theorem generates (κ : Measure Paths) :
    (inferInstance : MeasurableSpace Paths) = MeasurableSpace.generateFrom (cylinders κ) := by
  apply le_antisymm
  · change (⨆ i : ℤ, MeasurableSpace.comap (coord i) inferInstance) ≤ _
    refine iSup_le (fun i => ?_)
    intro S hS
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hB.preimage (coord_meas i),i,B,hB,Eventually.of_forall (fun _ => Iff.rfl)⟩
  · exact MeasurableSpace.generateFrom_le fun _ h => h.1

variable {a : ℕ} {κ : Measure Paths}

private theorem iterate_coordinates {x : Paths} (hx : ∀ i, x (i+1) = times a (x i))
    (i : ℤ) (n : ℕ) : x (i+n) = (times a)^[n] (x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, hx, ih, Function.iterate_succ_apply']

private theorem earlier
    (horbit : ∀ᵐ x ∂κ, ∀ i : ℤ, x (i+1) = times a (x i))
    {i j : ℤ} (h : i ≤ j) (B : Set Point) (hB : MeasurableSet B) :
    ∃ C : Set Point, MeasurableSet C ∧ coord j ⁻¹' B =ᵐ[κ] coord i ⁻¹' C := by
  let n := (j-i).toNat
  have e : i + (n:ℤ) = j := by dsimp [n]; omega
  refine ⟨(times a)^[n] ⁻¹' B, hB.preimage ((measurable_times _).iterate n), ?_⟩
  filter_upwards [horbit] with x hx
  have he := iterate_coordinates hx i n
  rw [e] at he
  exact Iff.of_eq (congrArg (fun z => z ∈ B) he)

private theorem cylinders_pi
    (horbit : ∀ᵐ x ∂κ, ∀ i : ℤ, x (i+1) = times a (x i)) :
    IsPiSystem (cylinders κ) := by
  rintro S ⟨hS,i,B,hB,h1⟩ U ⟨hU,j,C,hC,h2⟩ _
  obtain ⟨B',hb',hb⟩ := earlier horbit (min_le_left i j) B hB
  obtain ⟨C',hc',hc⟩ := earlier horbit (min_le_right i j) C hC
  exact ⟨hS.inter hU, min i j, B' ∩ C', hb'.inter hc', (h1.trans hb).inter (h2.trans hc)⟩

private theorem stationary_coordinate {μ : Measure Paths} {T : Paths → Paths}
    (hT : MeasurePreserving T μ μ) (hshift : ∀ x i, T x i = x (i+1))
    (i : ℤ) : μ.map (coord i) = μ.map (coord 0) := by
  have step (j : ℤ) : μ.map (coord (j+1)) = μ.map (coord j) := by
    have e : coord (j+1) = coord j ∘ T := funext fun x => (hshift x j).symm
    rw [e, ← Measure.map_map (coord_meas _) hT.measurable, hT.map_eq]
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (step _).trans ih
  | pred n ih => exact (step (-(n:ℤ)-1)).symm.trans (by rw [sub_add_cancel]; exact ih)

private theorem restriction_factor
    (ν : Measure Point) [IsProbabilityMeasure ν] (he : Ergodic (times a) ν)
    (κ : Measure Paths) [IsProbabilityMeasure κ] (T : Paths → Paths)
    (hT : MeasurePreserving T κ κ) (hshift : ∀ x i, T x i = x (i+1))
    (hzero : MeasurePreserving (coord 0) κ ν)
    (horbit : ∀ᵐ x ∂κ, ∀ i : ℤ, x (i+1) = times a (x i))
    (A : Set Paths) (hA : MeasurableSet A) (hi : T ⁻¹' A = A) :
    κ.restrict A = κ A • κ := by
  let μ := κ.restrict A
  have inv : MeasurePreserving T μ μ := by
    have h := hT.restrict_preimage hA
    rw [hi] at h
    exact h
  have sub : μ.map (coord 0) ≤ ν :=
    (Measure.map_mono Measure.restrict_le_self (coord_meas 0)).trans_eq hzero.map_eq
  have st : (μ.map (coord 0)).map (times a) = μ.map (coord 0) := by
    have e : times a ∘ coord 0 =ᵐ[μ] coord 0 ∘ T := by
      filter_upwards [ae_restrict_of_ae (s := A) horbit] with x hx
      exact (hx 0).symm.trans (hshift x 0).symm
    rw [Measure.map_map (measurable_times _) (coord_meas _), Measure.map_congr e,
      ← Measure.map_map (coord_meas 0) inv.measurable, inv.map_eq]
  have factor := extreme_of_ergodic ν he _ sub st
  rw [Measure.map_apply (coord_meas _) MeasurableSet.univ, preimage_univ,
    show μ univ = κ A from Measure.restrict_apply_univ _] at factor
  have atom (i : ℤ) (B : Set Point) (hb : MeasurableSet B) :
      μ (coord i ⁻¹' B) = κ A * κ (coord i ⁻¹' B) := by
    rw [← Measure.map_apply (coord_meas i) hb, stationary_coordinate inv hshift i,
        factor, smul_apply, smul_eq_mul,
        ← Measure.map_apply (coord_meas i) hb, stationary_coordinate hT hshift i,
        hzero.map_eq]
  refine ext_of_generate_finite _ (generates κ) (cylinders_pi horbit) ?_ ?_
  · rintro S ⟨_,i,B,hB,h⟩
    have ha : S =ᵐ[κ.restrict A] coord i ⁻¹' B := ae_restrict_of_ae h
    rw [measure_congr ha, smul_apply, smul_eq_mul, measure_congr h]
    exact atom i B hB
  · rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, measure_univ, mul_one]

theorem shift_ergodic (ν : Measure Point) [IsProbabilityMeasure ν] (he : Ergodic (times a) ν)
    (κ : Measure (ℤ → Point)) [IsProbabilityMeasure κ]
    (T : (ℤ → Point) → (ℤ → Point)) (hT : MeasurePreserving T κ κ)
    (hshift : ∀ x i, T x i = x (i+1))
    (hzero : MeasurePreserving (fun x : ℤ → Point => x 0) κ ν)
    (horbit : ∀ᵐ x ∂κ, ∀ i : ℤ, x (i+1) = times a (x i)) : Ergodic T κ := by
  refine Ergodic.of_preimage_eq hT ?_
  intro A hA hi
  have e := restriction_factor ν he κ T hT hshift hzero horbit A hA hi
  have hz : κ A * κ Aᶜ = 0 := by
    rw [← smul_eq_mul, ← smul_apply, ← e,
      Measure.restrict_apply hA.compl, compl_inter_self, measure_empty]
  rw [eventuallyEmptyOrUniv_iff']
  simpa using (mul_eq_zero.mp hz)

#print axioms shift_ergodic
end CircleExtension
