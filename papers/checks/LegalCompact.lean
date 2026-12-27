import DigitClopen

/-! Stationarity, admissibility and entropy floors are closed conditions.
All residue constraints are imposed simultaneously, including time zero. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

theorem clopen_ext (μ ν : Measure Seq) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ E : Set Seq, IsClopen E → μ.real E = ν.real E) : μ = ν := by
  let C : Set (Set Seq) := {E | IsClopen E}
  have hg : (inferInstance : MeasurableSpace Seq) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (⨆ i : ℤ, MeasurableSpace.comap (fun x : Seq => x i) inferInstance) ≤ _
      refine iSup_le fun i => ?_
      intro E hE
      obtain ⟨B,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE
      exact MeasurableSpace.measurableSet_generateFrom ((isClopen_discrete B).preimage
        (continuous_apply i) : IsClopen _)
    · exact MeasurableSpace.generateFrom_le fun _ hE => (show IsClopen _ from hE).1.measurableSet
  have pi : IsPiSystem C := fun _ hE _ hF _ => IsClopen.inter hE hF
  exact ext_of_generate_finite C hg pi (fun E hE =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h E hE))
    (by rw [measure_univ, measure_univ])

theorem invariant_iff (μ : PM) :
    MeasurePreserving S μ μ ↔ ∀ E : Set Seq, IsClopen E → mass (S ⁻¹' E) μ = mass E μ := by
  refine ⟨fun h _ hE => h.measureReal_preimage hE.1.measurableSet.nullMeasurableSet, fun h => ?_⟩
  have : IsProbabilityMeasure ((μ : Measure Seq).map S) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable.aemeasurable).mpr inferInstance
  refine ⟨S.measurable, clopen_ext _ _ (fun E hE => ?_)⟩
  rw [Measure.real_def, Measure.map_apply S.measurable hE.1.measurableSet]
  exact h E hE

theorem admissible_iff (M : Marking) (μ : PM) :
    Admissible μ S digit M ↔ ∀ t w p : ℕ, M.A p = true → mass (fails t w p) μ = 0 := by
  unfold Admissible
  simp only [ae_all_iff, digit_iterate]
  refine forall_congr' (fun t => forall_congr' (fun w => forall_congr' (fun p =>
    forall_congr' (fun _ => ?_))))
  rw [ae_iff, mass, measureReal_eq_zero_iff]
  rfl

theorem legal_iff (M : Marking) (μ : PM) :
    legal M μ ↔ (∀ E : Set Seq, IsClopen E → mass (S ⁻¹' E) μ = mass E μ) ∧
      ∀ t w p : ℕ, M.A p = true → mass (fails t w p) μ = 0 :=
  and_congr (invariant_iff μ) (admissible_iff M μ)

theorem legal_closed (M : Marking) : IsClosed {μ : PM | legal M μ} := by
  simp only [legal_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter (fun E => isClosed_iInter (fun hE => ?_)))
    (isClosed_iInter (fun t => isClosed_iInter (fun w => isClosed_iInter (fun p =>
      isClosed_iInter (fun _ => ?_)))))
  · exact isClosed_eq (continuous_mass _ (hE.preimage S_cont)) (continuous_mass _ hE)
  · exact isClosed_eq (continuous_mass _ (fails_clopen t w p)) continuous_const

def level (M : Marking) (h : ℝ) := {μ : PM | legal M μ ∧ high μ h}

theorem level_closed (M : Marking) (h : ℝ) : IsClosed (level M h) := by
  unfold level high
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (legal_closed M).inter (isClosed_iInter fun n =>
    isClosed_le continuous_const (continuous_H n))

theorem maximize (M : Marking) {r : ℝ} (ne : (level M r).Nonempty) :
    ∃ h : ℝ, r ≤ h ∧ (level M h).Nonempty ∧
      ∀ μ : Measure Seq, ∀ [IsProbabilityMeasure μ], legal M μ → ∀ t, high μ t → t ≤ h := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image (continuous_H 1)).bddAbove
  have bound (μ : PM) (t : ℝ) (h : high μ t) : t ≤ C := by
    have z := h 1
    rw [Nat.cast_one,one_mul] at z
    exact z.trans (hC ⟨μ,Set.mem_univ _,rfl⟩)
  let D := {q : PM × ℝ | legal M q.1 ∧ high q.1 q.2}
  have dc : IsClosed D := by
    unfold D high
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact ((legal_closed M).preimage continuous_fst).inter (isClosed_iInter fun n =>
      isClosed_le (continuous_const.mul continuous_snd) ((continuous_H n).comp continuous_fst))
  let K := (Set.univ : Set PM) ×ˢ Set.Icc r C
  have hc : IsCompact (K ∩ D) := (isCompact_univ.prod isCompact_Icc).inter_right dc
  obtain ⟨ν,hν⟩ := ne
  have hn : (K ∩ D).Nonempty := ⟨(ν,r),⟨Set.mem_univ _,le_rfl,bound ν r hν.2⟩,hν⟩
  obtain ⟨⟨μ,h⟩,hm,best⟩ := hc.exists_isMaxOn hn continuous_snd.continuousOn
  refine ⟨h,hm.1.2.1,⟨μ,hm.2⟩, ?_⟩
  intro ρ hρ legalρ t ht
  rcases le_total t r with le|le
  · exact le.trans hm.1.2.1
  · let p : PM := ⟨ρ,hρ⟩
    exact best (a := (p,t)) ⟨⟨Set.mem_univ _,le,bound p t ht⟩,legalρ,ht⟩

#print axioms clopen_ext
#print axioms legal_closed
#print axioms level_closed
#print axioms maximize
end PathSource
