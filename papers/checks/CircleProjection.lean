import CircleContinuity

/-!
# Finite entropy rates of actual circle projections

The depth-n cells are the canonical base-a partition of the half-open
unit interval, including any endpoint or wrap-around atoms. We use a
joint table with both the original prefix and the canonical prefix, to
bound the discrepancy uniformly at every depth. The circle rate used here
is a digit-partition rate. Identifying it with a different definition
of dynamical entropy or with Hausdorff dimension needs separate input.
-/

open MeasureTheory CircleArrays CircleDigits CylinderSpace FiniteEntropy
noncomputable section
namespace CircleRefinement

section Fibers

variable {Ω Y Z : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → Y} {h : Ω → Z} {a : ℕ} {k : ℕ}

theorem Table.few (T : Table μ h) (U : Table μ f) (g : Ω → ℕ)
    (ha : 2 ≤ a) (pair : ∀ x y, h x = h y ↔ f x = f y ∧ g x = g y)
    (choices : Y → List ℕ) (size : ∀ y, (choices y).length ≤ k) (pos : 0 < k)
    (mem : ∀ x, g x ∈ choices (f x)) :
    let H := mass (ShannonTerm.term a)
    H U.probs ≤ H T.probs ∧ H T.probs ≤ H U.probs + Real.log k / Real.log a := by
  obtain ⟨P, hp⟩ := T.factor U id measurable_id Measure.map_id
    (fun x y e => ((pair x y).mp e).1)
  apply carry a ha P T.unit pos
  intro j
  let S := Finset.univ.filter (fun i => P.f i = j)
  choose s hs using T.key_surj
  have hf (i : Idx T.probs) (hi : i ∈ S) : f (s i) = U.label j := by
    have e := hp (s i)
    rw [hs, (Finset.mem_filter.mp hi).2] at e
    exact (U.key_label (s i)).symm.trans (congrArg U.label e.symm)
  have inj : Set.InjOn (g ∘ s) ↑S := by
    intro i hi l hl eq
    have e := (pair (s i) (s l)).mpr ⟨(hf i hi).trans (hf l hl).symm, eq⟩
    have key := (T.key_eq _ _).mpr e
    rwa [hs i, hs l] at key
  calc
    S.card = (S.image (g ∘ s)).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (choices (U.label j)).toFinset.card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rw [List.mem_toFinset, ← hf i hi]
      exact mem (s i)
    _ ≤ k := (List.toFinset_card_le _).trans (size _)

end Fibers

variable {a : ℕ}

/-- Index of the containing half-open cell. -/
def cell (ha : 2 ≤ a) (n : ℕ) (x : Point) := symbol n (encode ha x)

theorem cell_floor (ha : 2 ≤ a) (n : ℕ) (x : Point) :
    (cell ha n x).val = ⌊(↑(a^n : ℕ) : ℝ) * x.val⌋₊ := prefix_floor ha x n

def circleH (ha : 2 ≤ a) (μ : Measure Point) (n : ℕ) : ℝ :=
  ∑ j : Word a n, (fun p : ℝ => -(p * Real.log p) / Real.log a)
    (μ.real {x | cell ha n x = j})

def circleRate (ha : 2 ≤ a) (μ : Measure Point) := rate (circleH ha μ)

def observed (ha : 2 ≤ a) (m n : ℕ) (w : Sample a) := cell ha n (output m w.val)

theorem measurable_observed (ha : 2 ≤ a) (m n : ℕ) :
    Measurable (observed ha m n) :=
  (continuous_symbol ha n).measurable.comp ((measurable_encode ha).comp
    ((measurable_output ha m).comp measurable_subtypeVal))

theorem observed_choices (ha : 2 ≤ a) (m n : ℕ) (w : Sample a) :
    (observed ha m n w).val ∈ SymbolicCarries.cellChoices (a^n) (out m n w).val ∧
    (out m n w).val ∈ SymbolicCarries.digitChoices (a^n) (observed ha m n w).val := by
  let r := row ha (w.val.2 m)
  have he : (observed ha m n w).val = SymbolicCarries.canonical n r :=
    canonical_prefix ha n r
  rw [he]
  exact SymbolicCarries.two_choices ha n r (SymbolicCarries.canonical_isCell ha n r)

theorem encode_advance (ha : 2 ≤ a) (m i : ℕ) (w : Sample a) (k : ℕ) :
    encode ha (output m (step ha i w).val) k =
      encode ha (output m w.val) (k+i) := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    have e : output m (step ha (i+1) w).val = times a (output m (step ha i w).val) :=
      shift_factor ha _
    rw [e, encode_times, shift, ih (k+1), show k+1+i = k+(i+1) from by omega]

theorem split_observed (ha : 2 ≤ a) (m i n : ℕ) :
    Separates (observed ha m) (step ha i) i n :=
  fun x y => split_symbol ha i n (encode_advance ha m i x) (encode_advance ha m i y)

variable (ν : Measure (Sample a)) [IsProbabilityMeasure ν] (ha : 2 ≤ a) (m : ℕ)

def observedH (n : ℕ) :=
  mass (ShannonTerm.term a) (enumerate ν (measurable_observed ha m n)).probs

theorem observed_push (n : ℕ) :
    observedH ν ha m n = circleH ha (ν.map (fun w => output m w.val)) n := by
  unfold observedH circleH
  rw [Table.as_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hm : Measurable (fun w : Sample a => output m w.val) :=
    (measurable_output ha m).comp measurable_subtypeVal
  have hs : MeasurableSet {x | cell ha n x = j} :=
    (measurableSet_singleton j).preimage ((continuous_symbol ha n).measurable.comp
      (measurable_encode ha))
  rw [Measure.real_def, Measure.map_apply hm hs]
  rfl

theorem observed_bound (inv : ν.map (move ha) = ν) (i n : ℕ) :
    observedH ν ha m (i+n) ≤ observedH ν ha m i + observedH ν ha m n := by
  obtain ⟨P, _⟩ := halves (fun l => enumerate ν (measurable_observed ha m l))
    (step ha i) i n (measurable_step ha i) (stationary_step ha inv i) (split_observed ha m i n)
  exact P.bound ha

def doubleH (n : ℕ) :=
  mass (ShannonTerm.term a) (enumerate ν
    ((measurable_out ha m n).prodMk (measurable_observed ha m n))).probs

theorem double_output (n : ℕ) :
    outputH ν ha m n ≤ doubleH ν ha m n ∧
    doubleH ν ha m n ≤ outputH ν ha m n + Real.log 2 / Real.log a := by
  let T := enumerate ν ((measurable_out ha m n).prodMk (measurable_observed ha m n))
  let U := enumerate ν (measurable_out ha m n)
  have e := T.few U (fun w => (observed ha m n w).val) ha
    (fun _ _ => by simp only [Prod.mk.injEq, Fin.val_injective.eq_iff])
    (fun y => SymbolicCarries.cellChoices (a^n) y.val)
    (fun _ => le_refl 2) (by decide) (fun w => (observed_choices ha m n w).1)
  rw [Nat.cast_ofNat] at e
  exact e

theorem double_observed (n : ℕ) :
    observedH ν ha m n ≤ doubleH ν ha m n ∧
    doubleH ν ha m n ≤ observedH ν ha m n + Real.log 2 / Real.log a := by
  let T := enumerate ν ((measurable_out ha m n).prodMk (measurable_observed ha m n))
  let U := enumerate ν (measurable_observed ha m n)
  have e := T.few U (fun w => (out m n w).val) ha
    (fun _ _ => by simp only [Prod.mk.injEq, Fin.val_injective.eq_iff, and_comm])
    (fun y => SymbolicCarries.digitChoices (a^n) y.val)
    (fun _ => le_refl 2) (by decide) (fun w => (observed_choices ha m n w).2)
  rw [Nat.cast_ofNat] at e
  exact e

/-- The normalized entropies converge to a common rate since the joint
table has entropy within log_a 2 of each table at every block length. -/
theorem output_rate (inv : ν.map (move ha) = ν) :
    rate (outputH ν ha m) = circleRate ha (ν.map (fun w => output m w.val)) := by
  have b₁ : ComponentLimit.OrderLimit (RealBlocks.arith.rate (doubleH ν ha m))
      (rate (outputH ν ha m)) :=
    RealBlocks.arith.joint_limit (input := outputH ν ha m) (Real.log 2 / Real.log a)
      (fun n _ => double_output ν ha m n)
      (RealBlocks.converge (fun _ => nonneg_entropy ha _)
        (fun i n _ _ => output_bound ha m inv i n))
  have b₂ : ComponentLimit.OrderLimit (RealBlocks.arith.rate (doubleH ν ha m))
      (rate (observedH ν ha m)) :=
    RealBlocks.arith.joint_limit (input := observedH ν ha m) (Real.log 2 / Real.log a)
      (fun n _ => double_observed ν ha m n)
      (RealBlocks.converge (fun _ => nonneg_entropy ha _)
        (fun i n _ _ => observed_bound ν ha m inv i n))
  rw [circleRate, ← funext (observed_push ν ha m)]
  exact tendsto_nhds_unique (limit_iff.mp b₁) (limit_iff.mp b₂)

theorem lifted_rate (law : Measure Inputs) [IsProbabilityMeasure law] (ha : 2 ≤ a)
    (m : ℕ) (inv : law.map (transform a) = law) :
    rate (outputH (law.map (sampleLift ha)) ha m) = circleRate ha (law.map (sumAt m)) := by
  have hm : Measurable (fun w : Sample a => output m w.val) :=
    (measurable_output ha m).comp measurable_subtypeVal
  have h : (fun w : Sample a => output m w.val) ∘ sampleLift ha = sumAt m :=
    funext fun x => right_inverse ha (sumAt m x)
  rw [output_rate _ ha m (stationary_lift ha law inv),
    Measure.map_map hm (measurable_sampleLift ha), h]

#print axioms Table.few
#print axioms cell_floor
#print axioms observed_choices
#print axioms observed_push
#print axioms observed_bound
#print axioms double_output
#print axioms double_observed
#print axioms output_rate
#print axioms lifted_rate
end CircleRefinement
