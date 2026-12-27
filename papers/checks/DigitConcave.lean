import DigitEntropy

/-!
# Concavity of stationary word entropy

Two overlapping words of length i+1 determine the word of length i+2.
Their common i-digit part is a coarsening of each. Strong subadditivity
on the corresponding finite tables then gives decreasing increments.
The construction uses only measure preservation.
-/

open CircleRefinement MeasureTheory Finset PrefixTree FiniteEntropy
noncomputable section
namespace DigitReversal

variable {a : ℕ} (ha : 2 ≤ a) {Θ : Type} [MeasurableSpace Θ]
  (κ : Measure Θ) [IsProbabilityMeasure κ] (T : Θ ≃ᵐ Θ) (he : Ergodic T κ)
  (D : Θ → Fin a) (hD : Measurable D)

theorem H_zero : H (law ha κ T D hD 0).p = 0 := by
  unfold H
  apply sum_eq_zero
  intro i _
  have eq : {θ | U T D 0 θ = i} = Set.univ := by
    ext θ
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    exact iff_of_true (show U T D 0 θ = i from Fin.ext (by simp [U_val, hi])) trivial
  change -(κ.real {θ | U T D 0 θ = i} * Real.log (κ.real {θ | U T D 0 θ = i})) = 0
  rw [eq, probReal_univ, Real.log_one, mul_zero, neg_zero]

theorem law_score (n : ℕ) (P : Table κ (U T D n)) :
    H (law ha κ T D hD n).p = -score P.probs := by
  classical
  let A := univ.image P.label
  have absent (i : Fin (a^n)) (hi : i ∉ A) : (law ha κ T D hD n).p i = 0 := by
    have h : {θ | U T D n θ = i} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro θ hθ
      obtain ⟨j, hj⟩ := P.covers θ
      exact hi (mem_image.mpr ⟨j, mem_univ _, hj.trans hθ⟩)
    change κ.real {θ | U T D n θ = i} = 0
    rw [h, Measure.real_def, measure_empty, ENNReal.toReal_zero]
  rw [H, ← sum_subset (subset_univ A) (fun i _ hi => by rw [absent i hi, zero_mul, neg_zero]),
    score, ← sum_neg_distrib]
  unfold A
  rw [sum_image P.injective.injOn]
  apply sum_congr rfl
  intro j _
  rw [P.weight]
  rfl

include ha in
theorem head_eq (n : ℕ) (x y : Θ) (h : U T D (n+1) x = U T D (n+1) y) :
    U T D n x = U T D n y := by
  apply (U_eq_iff T D ha _ _ _).mpr
  exact fun k hk => (U_eq_iff T D ha _ _ _).mp h k (by omega)

include ha in
theorem tail_eq (n : ℕ) (x y : Θ) (h : U T D (n+1) x = U T D (n+1) y) :
    U T D n (T x) = U T D n (T y) := by
  apply (U_eq_iff T D ha _ _ _).mpr
  intro k hk
  exact (U_eq_iff T D ha _ _ _).mp h (k+1) (by omega)

include ha in
theorem overlap_eq (n : ℕ) (x y : Θ) (head : U T D (n+1) x = U T D (n+1) y)
    (tail : U T D (n+1) (T x) = U T D (n+1) (T y)) :
    U T D (n+2) x = U T D (n+2) y := by
  apply (U_eq_iff T D ha _ _ _).mpr
  intro k hk
  cases k with
  | zero => exact (U_eq_iff T D ha _ _ _).mp head 0 (Nat.succ_pos _)
  | succ k => exact (U_eq_iff T D ha _ _ _).mp tail k (by omega)

private def identity (p : Row) : Projection p p where
  f := id
  push j := by simp [sum_filter]

include ha in
theorem overlap_split (inv : MeasurePreserving T κ κ) (i : ℕ)
    (P : Table κ (U T D (i+2))) (Q : Table κ (U T D (i+1))) (S : Table κ (U T D i)) :
    Nonempty (Split P.probs S.probs Q.probs S.probs Q.probs S.probs) := by
  obtain ⟨L, hL⟩ := P.factor Q id measurable_id Measure.map_id (head_eq ha T D (i+1))
  obtain ⟨R, hR⟩ := P.factor Q T inv.measurable inv.map_eq (tail_eq ha T D (i+1))
  obtain ⟨A, hA⟩ := Q.factor S T inv.measurable inv.map_eq (tail_eq ha T D i)
  obtain ⟨B, hB⟩ := Q.factor S id measurable_id Measure.map_id (head_eq ha T D i)
  refine ⟨⟨L, R, L.thenProj A, A, B, identity _, identity _, fun _ => rfl, ?_, ?_⟩⟩
  · intro j
    obtain ⟨x, rfl⟩ := P.key_surj j
    change B.f (R.f (P.key x)) = A.f (L.f (P.key x))
    rw [hR, hB, hL, hA]
    rfl
  · intro j k hjk
    obtain ⟨x, rfl⟩ := P.key_surj j
    obtain ⟨y, rfl⟩ := P.key_surj k
    simp only [hL, hR, id_eq, Prod.mk.injEq, Table.key_eq] at hjk
    exact (P.key_eq _ _).mpr (overlap_eq ha T D i x y hjk.1 hjk.2)

theorem concave_of_stationary (i : ℕ) (inv : MeasurePreserving T κ κ) :
    H (law ha κ T D hD (i+2)).p - H (law ha κ T D hD (i+1)).p ≤
      H (law ha κ T D hD (i+1)).p - H (law ha κ T D hD i).p := by
  let P := enumerate κ (U_measurable T D ha hD (i+2))
  let Q := enumerate κ (U_measurable T D ha hD (i+1))
  let S := enumerate κ (U_measurable T D ha hD i)
  obtain ⟨G⟩ := overlap_split ha κ T D inv i P Q S
  have h := gibbs P.unit (fun j => G.weight (G.traceMap j)) (fun _ => G.nonneg _)
    G.positive (G.weight_sum P.unit)
  rw [G.cross] at h
  rw [law_score ha κ T D hD _ P, law_score ha κ T D hD _ Q, law_score ha κ T D hD _ S]
  linarith only [h]

include he in
theorem concave (i : ℕ) :
    H (law ha κ T D hD (i+2)).p - H (law ha κ T D hD (i+1)).p ≤
      H (law ha κ T D hD (i+1)).p - H (law ha κ T D hD i).p :=
  concave_of_stationary ha κ T D hD i he.toMeasurePreserving

#print axioms H_zero
#print axioms law_score
#print axioms overlap_split
#print axioms concave_of_stationary
#print axioms concave

end DigitReversal
