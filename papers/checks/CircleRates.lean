import CircleSubadditive

/-!
# The entropy difference formula on a lifted invariant law

All entropy rates here are defined from finite probability tables of
the actual input, output and joint digit blocks. The infimum formula
requires no pointwise joining theorem.
-/
open MeasureTheory CircleArrays CylinderSpace
open scoped Topology
noncomputable section
namespace CircleRefinement

variable {a : ℕ} (ν : Measure (Sample a)) [IsProbabilityMeasure ν] (ha : 2 ≤ a) (m : ℕ)

def inputH (n : ℕ) := mass (ShannonTerm.term a) (coarse ν ha m n)
def outputH (n : ℕ) := mass (ShannonTerm.term a) (outputRow ν ha m n)
def jointH (n : ℕ) := mass (ShannonTerm.term a) (fine ν ha m n)
def condH (n : ℕ) := jointH ν ha m n - outputH ν ha m n

include ha in
theorem nonneg_entropy (p : FiniteEntropy.Row) : 0 ≤ mass (ShannonTerm.term a) p := by
  induction p with
  | nil => exact le_refl _
  | cons x _ ih => exact add_nonneg (ShannonTerm.term_ge ha x) ih

theorem cond_limit (inv : ν.map (move ha) = ν) :
    ComponentLimit.OrderLimit (RealBlocks.arith.rate (condH ν ha m))
      (rate (inputH ν ha m) - rate (outputH ν ha m)) := by
  apply RealBlocks.arith.conditional_limit (joint := jointH ν ha m)
    (Y := outputH ν ha m) (input := inputH ν ha m)
    (Real.log (↑(m+1+2 : ℕ) : ℝ) / Real.log a)
  · exact fun n _ => entropy_bound ν ha m n
  · exact fun _ _ => (sub_add_cancel _ _).symm
  · exact RealBlocks.converge (fun _ => nonneg_entropy ha _)
      (fun i n _ _ => input_bound ha m inv i n)
  · exact RealBlocks.converge (fun _ => nonneg_entropy ha _)
      (fun i n _ _ => output_bound ha m inv i n)

theorem cond_formula (inv : ν.map (move ha) = ν) :
    rate (outputH ν ha m) =
      rate (inputH ν ha m) - rate (condH ν ha m) := by
  have h := RealBlocks.arith.infimum_of_limit
    (fun i n _ _ => conditional_bound ha m inv i n) (cond_limit ν ha m inv)
  let B := Set.range (slope (condH ν ha m))
  have low : ∀ x ∈ B, rate (inputH ν ha m) - rate (outputH ν ha m) ≤ x := by
    rintro _ ⟨n, rfl⟩
    exact h.1 n
  have eq : rate (condH ν ha m) =
      rate (inputH ν ha m) - rate (outputH ν ha m) := by
    apply le_antisymm
    · exact h.2 _ (fun n => csInf_le ⟨_, low⟩ (Set.mem_range_self n))
    · exact le_csInf (Set.range_nonempty _) low
  rw [eq, sub_sub_cancel]

theorem circle_formula (law : Measure Inputs) [IsProbabilityMeasure law]
    (inv : law.map (transform a) = law) :
    let ξ := law.map (sampleLift ha)
    rate (outputH ξ ha m) =
      rate (inputH ξ ha m) - rate (condH ξ ha m) :=
  cond_formula _ ha m (stationary_lift ha law inv)


def single (i n : ℕ) (w : Sample a) := symbol n (w.val.1 i)

include ha in
theorem measurable_single (i n : ℕ) : Measurable (single (a := a) i n) :=
  (continuous_symbol ha n).measurable.comp (measurable_subtypeVal.fst.eval (a := i))

def singleH (i n : ℕ) :=
  mass (ShannonTerm.term a) (enumerate ν (measurable_single ha i n)).probs

theorem first_le (n : ℕ) : inputH ν ha 0 n ≤ singleH ν ha 0 n := by
  let P := enumerate ν (measurable_single ha 0 n)
  let Q := enumerate ν (measurable_input ha 0 n)
  obtain ⟨F, _⟩ := P.factor Q id measurable_id Measure.map_id (by
    intro x y e
    funext i
    have hi : i = 0 := Fin.ext (by simp)
    rw [hi]
    exact e)
  unfold inputH singleH
  change mass (ShannonTerm.term a) Q.probs ≤ mass (ShannonTerm.term a) P.probs
  unfold ShannonTerm.term
  rw [FiniteEntropy.mass_score, FiniteEntropy.mass_score]
  exact div_le_div_of_nonneg_right (neg_le_neg F.monotone) (ShannonTerm.log_base_pos ha).le

theorem next_le (n : ℕ) :
    inputH ν ha (m+1) n ≤ inputH ν ha m n + singleH ν ha (m+1) n := by
  let P := enumerate ν (measurable_input ha (m+1) n)
  let Q := enumerate ν (measurable_input ha m n)
  let R := enumerate ν (measurable_single ha (m+1) n)
  obtain ⟨L, hl⟩ := P.factor Q id measurable_id Measure.map_id (by
    intro x y e
    funext i
    exact congrFun e i.castSucc)
  obtain ⟨K, hk⟩ := P.factor R id measurable_id Measure.map_id (by
    intro x y e
    exact congrFun e (Fin.last (m+1)))
  have inj : Function.Injective (fun i => (L.f i, K.f i)) := by
    intro j k eq
    obtain ⟨x, rfl⟩ := P.key_surj j
    obtain ⟨y, rfl⟩ := P.key_surj k
    simp only [hl, hk, Prod.mk.injEq, Table.key_eq, id_eq] at eq
    apply (P.key_eq x y).mpr
    funext i
    by_cases hi : i.val < m+1
    · exact congrFun eq.1 ⟨i.val, hi⟩
    · have h : i = Fin.last (m+1) := Fin.ext (by simp; omega)
      rw [h]
      exact eq.2
  exact FiniteEntropy.pair a ha L K P.unit inj

theorem prefix_le (n : ℕ) {s : ℝ} (common : ∀ i, i ≤ m → singleH ν ha i n = s) :
    inputH ν ha m n ≤ (↑(m+1 : ℕ) : ℝ) * s := by
  induction m with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_one, one_mul, common 0 (le_refl _)] using first_le ν ha n
  | succ m ih =>
    apply (next_le ν ha m n).trans
    rw [common (m+1) (le_refl _), Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (fun i h => common i (Nat.le_succ_of_le h))) _

#print axioms first_le
#print axioms next_le
#print axioms prefix_le

#print axioms cond_limit
#print axioms cond_formula
#print axioms circle_formula
end CircleRefinement
