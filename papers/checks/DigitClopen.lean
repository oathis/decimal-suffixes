import ShiftSpace
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Clopen tests on the two-sided shift

The forbidden-prefix event includes the initial residue. It is determined
by the finite window, so its probability is continuous for weak convergence.
-/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open SharedWindows VisitBounds DecimalVisits

abbrev PM := ProbabilityMeasure Seq
def mass (E : Set Seq) (μ : PM) := (μ : Measure Seq).real E

theorem continuous_mass (E : Set Seq) (h : IsClopen E) : Continuous (mass E) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact NNReal.tendsto_coe.mpr
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (show Tendsto (fun ν : PM => ν) (𝓝 μ) (𝓝 μ) from tendsto_id) h)

theorem finite_clopen (n : ℕ) (E : Set Seq)
    (det : ∀ x y : Seq, (∀ i : ℕ, i < n → x i = y i) → x ∈ E → y ∈ E) :
    IsClopen E := by
  let F : Seq → (Fin n → Fin 10) := fun x i => x (i.val:ℤ)
  have c : Continuous F := continuous_pi fun i => continuous_apply _
  have eq : E = F ⁻¹' (F '' E) := by
    ext x
    refine ⟨fun h => ⟨x,h,rfl⟩, ?_⟩
    rintro ⟨y,hy,he⟩
    exact det y x (fun i hi => congrFun he ⟨i,hi⟩) hy
  exact ((congrArg IsClopen eq).mpr ((isClopen_discrete (F '' E)).preimage c))

theorem word_clopen (n : ℕ) (i : Fin (10^n)) :
    IsClopen {x | U S digit n x = i} := by
  apply finite_clopen n
  intro x y h hx
  have e := (U_eq_iff S digit DecimalSmoothing.ten n x y).mpr
    (fun j hj => by simpa only [digit_iterate] using h j hj)
  exact e.symm.trans hx

theorem continuous_H (n : ℕ) :
    Continuous (fun μ : PM => blockH μ n) := by
  unfold blockH PrefixTree.H
  apply continuous_finsetSum
  intro i _
  exact ShannonTerm.numerator_continuous.comp
    ((continuous_mass _ (word_clopen n i)).subtype_mk
      (fun _ => ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩))

def fails (t w p : ℕ) : Set Seq :=
  {x | ¬ (survivors (fun j => (x (↑(t+j : ℕ))).val) w p).Nonempty}

theorem agree {D B : ℕ → ℕ} {w : ℕ} (he : ∀ j < w, D j = B j) (p : ℕ) :
    survivors D w p = survivors B w p := by
  by_cases hp : 0 < p
  · have h (j : ℕ) (hj : j ≤ w) : DecimalAudit.block D 0 j = DecimalAudit.block B 0 j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [DecimalAudit.block, DecimalAudit.block, ih (by omega),
          Nat.zero_add, he j (by omega)]
    have e : pool (label D p hp) (w+1) = pool (label B p hp) (w+1) := by
      suffices ∀ n ≤ w+1, pool (label D p hp) n = pool (label B p hp) n from this _ le_rfl
      intro n hn
      induction n with
      | zero => rfl
      | succ j ih =>
        rw [pool, pool, ih (by omega)]
        have l : label D p hp j = label B p hp j := Fin.ext (congrArg (· % p) (h j (by omega)))
        rw [l]
    simp only [survivors, dite_eq_left hp, e]
  · simp [survivors,hp]

theorem fails_clopen (t w p : ℕ) : IsClopen (fails t w p) := by
  refine finite_clopen (t+w) _ ?_
  intro x y h hx
  unfold fails at hx ⊢
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [agree (D := fun j => (y (↑(t+j : ℕ))).val) (B := fun j => (x (↑(t+j : ℕ))).val)
    (fun j hj => congrArg Fin.val (h (t+j) (by omega)).symm)]
  exact hx

#print axioms continuous_mass
#print axioms continuous_H
#print axioms agree
#print axioms fails_clopen
end PathSource
