import SamplePackaging

/-! The two finite grids recover the sums of powers of Fourier magnitudes
used by the retained-product estimate, including its ordered-pair factor. -/
noncomputable section
open Finset FourierHit FourierBlocks
namespace SampleModes.Valid
variable {m n k : ℕ} {T : Fin m → Target} {X : ℝ}
  {W : BlockTransfer.Words n} {i : Fin W.histories} {U : Fin W.count → ℕ}
  {P Q : Law}
  (h : Valid T X) (law : Product W i U k P Q)
  (cop : ∀ j, (T j).q.Coprime 10)

theorem first_match :
    (∑ j, (law.first (cop j)).power) = h.singleGrid.total P k := by
  unfold RationalGrid.Samples.total
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  unfold SieveFourier.Factors.power
  apply sum_congr rfl
  intro a _
  change ‖P.transform (FourierBlocks.single (cop j)) a‖ ^ (2*k) =
    ‖∑ x, (P.p x : ℂ) * (FourierHit.root (T j).q ^ x.val) ^ a.val‖ ^ (2*k)
  simp only [Law.transform, FourierBlocks.single, Target.freq, h.root]

theorem pair_symmetric (j l : Fin m) :
    (law.second (cop j) (cop l)).power = (law.second (cop l) (cop j)).power := by
  unfold SieveFourier.Factors.power
  apply Fintype.sum_equiv (Equiv.prodComm _ _) _ _
  intro a
  change ‖Q.transform (paired (cop j) (cop l)) a‖ ^ (2*k) =
    ‖Q.transform (paired (cop l) (cop j)) (a.2,a.1)‖ ^ (2*k)
  simp only [Law.transform, paired, mul_comm ((T j).freq _ _)]

theorem second_match :
    ((∑ j, ∑ l, if j ≠ l then (law.second (cop j) (cop l)).power else 0) / 2) =
    h.pairGrid.total Q k := by
  rw [unordered _ (pair_symmetric law cop)]
  unfold RationalGrid.Samples.total
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  unfold SieveFourier.Factors.power
  apply sum_congr rfl
  intro a _
  let j := s.val.1
  let l := s.val.2
  change ‖Q.transform (paired (cop j) (cop l)) a‖ ^ (2*k) =
    ‖∑ x, (Q.p x : ℂ) * (FourierHit.root ((T j).q * (T l).q) ^ x.val) ^
      numerator (T j).q (T l).q a.1.val a.2.val‖ ^ (2*k)
  simp only [Law.transform, paired, Target.freq, h.root, product_freq (T j).positive (T l).positive]

noncomputable def first :
    DecimalSmoothing.Sampling P X 2 k (∑ j, (law.first (cop j)).power) :=
  package h.singleGrid (h.first_match law cop) (by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (show 0 ≤ 2 * X by linarith [h.large])) 2)
    nlinarith [sq_nonneg X])

noncomputable def second :
    DecimalSmoothing.Sampling Q X 4 k
      ((∑ j, ∑ l, if j ≠ l then (law.second (cop j) (cop l)).power else 0) / 2) :=
  package h.pairGrid (h.second_match law cop) (by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (show 0 ≤ 4 * X^2 by positivity)) 2)
    exact (show (4 * X^2)^2 = 16 * X^4 by ring).le)

#print axioms first_match
#print axioms second_match
#print axioms first
#print axioms second
end SampleModes.Valid
