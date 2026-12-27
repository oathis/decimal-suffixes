import ShiftSpace

/-!
# Conditioning a stationary path law on an invariant event

If the legal shift is not ergodic it has an invariant event of strictly
intermediate probability. Normalizing its restrictions gives two
distinct legal probability laws and an exact convex decomposition.
-/

noncomputable section
open MeasureTheory Filter Set ActualDigits
open scoped ENNReal
namespace PathSource

namespace Split

private def part (μ : Measure Seq) (A : Set Seq) : Measure Seq :=
  (μ A)⁻¹ • μ.restrict A

variable {μ : Measure Seq} [IsProbabilityMeasure μ] {A : Set Seq} {M : Marking}

private theorem unit (hn : μ A ≠ 0) : IsProbabilityMeasure (part μ A) := by
  constructor
  rw [part, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

omit [IsProbabilityMeasure μ] in
private theorem keep (hl : legal M μ) (hm : MeasurableSet A) (hi : S ⁻¹' A = A) :
    legal M (part μ A) := by
  have h := hl.1.restrict_preimage hm
  rw [hi] at h
  refine ⟨h.smul_measure _, ?_⟩
  have law := hl.2
  unfold ActualDigits.Admissible at law ⊢
  have e := ae_iff.mp (ae_restrict_of_ae (s:=A) law)
  rw [ae_iff, part, smul_apply, smul_eq_mul, e, mul_zero]

private theorem positive (h : μ A ≠ 0) : 0 < μ.real A :=
  lt_of_le_of_ne measureReal_nonneg
    (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr h))

private theorem weight (hn : μ A ≠ 0) (E : Set Seq) (he : MeasurableSet E) :
    μ.real A * (part μ A).real E = μ.real (E ∩ A) := by
  rw [Measure.real_def, Measure.real_def, part, smul_apply, smul_eq_mul,
    Measure.restrict_apply he, ← ENNReal.toReal_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hn (measure_ne_top _ _), one_mul]
  rfl

omit [IsProbabilityMeasure μ] in
private theorem event (hs : MeasurePreserving S μ μ) (bad : ¬ Ergodic S μ) :
    ∃ A : Set Seq, MeasurableSet A ∧ S ⁻¹' A = A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
  by_contra h
  apply bad
  apply Ergodic.of_preimage_eq hs
  intro B hB inv
  rw [eventuallyEmptyOrUniv_iff']
  by_cases e : μ B = 0
  · left
    simpa using e
  · have f : μ Bᶜ = 0 := by
      by_contra f
      exact h ⟨B,hB,inv,e,f⟩
    right
    simpa using f

theorem decompose (hl : legal M μ) (bad : ¬ Ergodic S μ) :
    ∃ ν ξ : Measure Seq, IsProbabilityMeasure ν ∧ IsProbabilityMeasure ξ ∧
      legal M ν ∧ legal M ξ ∧ ν ≠ ξ ∧ ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ∀ E, MeasurableSet E → μ.real E = p * ν.real E + (1-p) * ξ.real E := by
  obtain ⟨A, hm, hi, hn, hc⟩ := event hl.1 bad
  have hci : S ⁻¹' Aᶜ = Aᶜ := by rw [preimage_compl,hi]
  have hcomp : μ.real Aᶜ = 1 - μ.real A := by rw [measureReal_compl hm, probReal_univ]
  have distinct : part μ A ≠ part μ Aᶜ := by
    intro eq
    have e := weight hn A hm
    have f := weight hc A hm
    rw [inter_self, eq] at e
    rw [inter_compl_self, measureReal_empty] at f
    have z := (mul_eq_zero.mp f).resolve_left (positive hc).ne'
    rw [z, mul_zero] at e
    exact (positive hn).ne e
  refine ⟨part μ A, part μ Aᶜ, unit hn, unit hc, keep hl hm hi, keep hl hm.compl hci,
    distinct, μ.real A, positive hn, sub_pos.mp ((positive hc).trans_eq hcomp), ?_⟩
  intro E he
  rw [← hcomp, weight hn E he, weight hc E he]
  exact (measureReal_inter_add_sdiff hm (measure_ne_top μ E)).symm

#print axioms decompose
end Split
end PathSource
