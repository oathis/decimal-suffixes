import SampleGrids

/-! Reindexing a reduced rational grid does not change its power sum.
A symmetric sum on ordered pairs off the diagonal counts each increasing
pair exactly twice. -/
noncomputable section
open Finset FourierHit FourierBlocks
namespace SampleModes
variable {I : Type} [Fintype I] {M : ℕ}

noncomputable def reindex (S : RationalGrid.Samples I M) :
    RationalGrid.Samples (Fin (Fintype.card I)) M where
  pos := S.pos
  u i := S.u ((Fintype.equivFin I).symm i)
  p i := S.p ((Fintype.equivFin I).symm i)
  below _ := S.below _
  bound _ := S.bound _
  cop _ := S.cop _
  distinct := S.distinct.comp (Fintype.equivFin I).symm.injective

noncomputable def package (S : RationalGrid.Samples I M) {P : Law} {k r : ℕ} {X s : ℝ}
    (hs : s = S.total P k) (limit : (M : ℝ)^2 ≤ 16 * X^r) :
    DecimalSmoothing.Sampling P X r k s where
  size := Fintype.card I
  M := M
  samples := reindex S
  match_total := hs.trans ((Equiv.sum_comp (Fintype.equivFin I).symm
    (fun i => ‖S.evaluate (fun x => (P.p x : ℂ)) i‖ ^ (2*k))).symm)
  limit := limit

theorem unordered {m : ℕ} (f : Fin m → Fin m → ℝ) (sym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if i ≠ j then f i j else 0) / 2 =
      ∑ s : Pairs m, f s.val.1 s.val.2 := by
  have triangle : (∑ s : Pairs m, f s.val.1 s.val.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← sum_subtype (p := fun s : Fin m × Fin m => s.1 < s.2)
      (univ.filter fun s => s.1 < s.2) (by simp) (fun s => f s.1 s.2)]
    rw [sum_filter, Fintype.sum_prod_type]
  rw [triangle]
  have e : (∑ i, ∑ j, if i ≠ j then f i j else 0) =
      (∑ i, ∑ j, if i < j then f i j else 0) +
      (∑ j, ∑ i, if j < i then f j i else 0) := by
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with l|rfl|l
    · simp [l, l.ne, not_lt.mpr l.le]
    · simp
    · simp [l, l.ne', not_lt.mpr l.le, sym i j]
  rw [e]
  ring

#print axioms package
#print axioms unordered
end SampleModes
