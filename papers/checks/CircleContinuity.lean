import CircleRates

/-!
# Continuity of finite entropy tables

For a family of probability measures whose clopen probabilities vary
continuously, all the input and output block entropies are continuous.
Their definitions use tables enumerating attainable labels. Here we
identify them with ordinary finite sums over the entire alphabet.
-/

open CircleArrays CircleDigits MeasureTheory CylinderSpace FiniteEntropy
noncomputable section
namespace CircleRefinement

variable {Ω Y : Type} [MeasurableSpace Ω]

def atom (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Y) (y : Y) : Prob :=
  ⟨μ.real {x | f x = y}, ENNReal.toReal_nonneg, measureReal_le_one⟩

theorem mass_as_sum (p : Row) (h : Prob → ℝ) :
    mass h p = ∑ i : Idx p, h (p.get i) := by
  induction p with
  | nil => simp [mass, Idx]
  | cons x p ih =>
    rw [mass, ih]
    exact (Fin.sum_univ_succ (n := p.length) (fun i => h ((x :: p).get i))).symm

theorem Table.as_sum {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype Y] {f : Ω → Y}
    (T : Table μ f) (a : ℕ) :
    mass (ShannonTerm.term a) T.probs = ∑ y, ShannonTerm.term a (atom μ f y) := by
  classical
  rw [mass_as_sum]
  calc
    _ = ∑ i : Idx T.probs, ShannonTerm.term a (atom μ f (T.label i)) :=
      Finset.sum_congr rfl fun i _ =>
        congrArg (ShannonTerm.term a) (Subtype.ext (T.weight i))
    _ = ∑ y ∈ Finset.univ.image T.label, ShannonTerm.term a (atom μ f y) :=
      by rw [Finset.sum_image T.injective.injOn]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      have h : {x | f x = y} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨i, hi⟩ := T.covers x
        exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.trans hx⟩)
      apply ShannonTerm.term_zero
      change μ.real {x | f x = y} = 0
      rw [Measure.real_def, h, measure_empty, ENNReal.toReal_zero]

theorem Table.continuous {X : Type} [TopologicalSpace X] [TopologicalSpace Ω]
    [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y]
    (ν : X → Measure Ω) [∀ x, IsProbabilityMeasure (ν x)]
    (cont : ∀ U : Set Ω, IsClopen U → Continuous (fun x => (ν x).real U))
    {f : Ω → Y} (hf : Continuous f) (T : ∀ x, Table (ν x) f) (a : ℕ) :
    Continuous (fun x => mass (ShannonTerm.term a) (T x).probs) := by
  simp only [Table.as_sum]
  apply continuous_finsetSum
  intro y _
  have h : Continuous (fun x => atom (ν x) f y) :=
    (cont _ ((isClopen_discrete ({y} : Set Y)).preimage hf)).subtype_mk _
  exact (ShannonTerm.term_cont a).comp h

variable {a : ℕ}

theorem singleH_eq (μ ν : Measure (Sample a)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 2 ≤ a) (i j n : ℕ)
    (h : μ.map (fun w => w.val.1 i) = ν.map (fun w => w.val.1 j)) :
    singleH μ ha i n = singleH ν ha j n := by
  unfold singleH
  rw [Table.as_sum, Table.as_sum]
  have hi : Measurable (fun w : Sample a => w.val.1 i) := measurable_subtypeVal.fst.eval
  have hj : Measurable (fun w : Sample a => w.val.1 j) := measurable_subtypeVal.fst.eval
  apply Finset.sum_congr rfl
  intro y _
  have evt := (measurableSet_singleton y).preimage (continuous_symbol ha n).measurable
  have e := congrArg (fun ξ : Measure (SymbolicCarries.Digits a) => ξ (symbol n ⁻¹' {y})) h
  rw [Measure.map_apply hi evt, Measure.map_apply hj evt] at e
  exact congrArg (ShannonTerm.term a) (Subtype.ext (congrArg ENNReal.toReal e))

section Family
variable {X : Type} [TopologicalSpace X]
    (ν : X → Measure (Sample a)) [∀ x, IsProbabilityMeasure (ν x)]
    (cont : ∀ U : Set (Sample a), IsClopen U → Continuous (fun x => (ν x).real U))
    (ha : 2 ≤ a) (m n : ℕ)

include ha in
theorem continuous_single : Continuous (single (a := a) m n) :=
  (continuous_symbol ha n).comp ((continuous_apply m).comp continuous_subtypeVal.fst)

include ha in
theorem continuous_input : Continuous (input (a := a) m n) :=
  continuous_pi_iff.mpr fun i => continuous_single ha i.val n

include ha in
theorem continuous_out : Continuous (out (a := a) m n) :=
  (continuous_symbol ha n).comp ((continuous_apply m).comp continuous_subtypeVal.snd)

include ha in
theorem continuous_joint : Continuous (joint (a := a) m n) :=
  (continuous_input ha m n).prodMk (continuous_out ha m n)

include cont

theorem singleH_continuous : Continuous (fun x => singleH (ν x) ha m n) :=
  Table.continuous ν cont (continuous_single ha m n)
    (fun x => enumerate (ν x) (measurable_single ha m n)) a

theorem inputH_continuous : Continuous (fun x => inputH (ν x) ha m n) :=
  Table.continuous ν cont (continuous_input ha m n)
    (fun x => enumerate (ν x) (measurable_input ha m n)) a

theorem jointH_continuous : Continuous (fun x => jointH (ν x) ha m n) :=
  Table.continuous ν cont (continuous_joint ha m n)
    (fun x => enumerate (ν x) (measurable_joint ha m n)) a

theorem outputH_continuous : Continuous (fun x => outputH (ν x) ha m n) :=
  Table.continuous ν cont (continuous_out ha m n)
    (fun x => enumerate (ν x) (measurable_out ha m n)) a

end Family

#print axioms Table.as_sum
#print axioms Table.continuous
#print axioms singleH_eq
#print axioms singleH_continuous
#print axioms inputH_continuous
#print axioms jointH_continuous
#print axioms outputH_continuous
end CircleRefinement
