import CircleMixtures
import HeavyCarry
import PrefixCopies

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! Finite event masses for circle product laws. -/

section Events
variable {Ω X : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem preimage_mass [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : Ω → X) (hf : Measurable f) (F : Finset X) :
    μ.real {x | f x ∈ F} = ∑ y ∈ F, μ.real {x | f x = y} := by
  let E := fun y => {x | f x = y}
  have d : (F : Set X).PairwiseDisjoint E := by
    intro y _ z _ hyz
    exact Set.disjoint_left.mpr fun x hy hz => hyz ((show f x = y from hy).symm.trans hz)
  have e : {x | f x ∈ F} = ⋃ y ∈ F, E y := by
    ext x
    simp [E]
  rw [e, Measure.real_def, measure_biUnion_finset d
    (fun y _ => (measurableSet_singleton y).preimage hf),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rfl

theorem cover (A : Set Ω) (F : Finset X) (E : X → Set Ω) (U : ℝ)
    (cov : ∀ x ∈ A, ∃ y ∈ F, x ∈ E y)
    (mass : ∀ y ∈ F, μ.real (E y) ≤ U) : μ.real A ≤ (F.card : ℝ) * U := by
  have sub : A ⊆ ⋃ y ∈ F, E y := by
    intro x hx
    obtain ⟨y,hy,h⟩ := cov x hx
    exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, h⟩⟩
  have le := (measure_mono (μ := μ) sub).trans (measure_biUnion_finset_le F E)
  have ne : ∀ y ∈ F, μ (E y) ≠ ⊤ := fun _ _ => measure_ne_top _ _
  have r := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr ne) le
  rw [ENNReal.toReal_sum ne] at r
  refine r.trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul F _ _ mass

theorem split_mass (A B C : Set Ω) (h : A ⊆ B ∪ C) :
    μ.real A ≤ μ.real B + μ.real C := by
  have le := (measure_mono (μ := μ) h).trans (measure_union_le B C)
  have nb := measure_ne_top μ B
  have nc := measure_ne_top μ C
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨nb,nc⟩) le
  rw [ENNReal.toReal_add nb nc] at r
  exact r

theorem compl_mass (A : Set Ω) (h : MeasurableSet A) :
    μ.real Aᶜ = 1 - μ.real A := by
  rw [eq_sub_iff_add_eq, add_comm, Measure.real_def, Measure.real_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    measure_add_measure_compl h, measure_univ, ENNReal.toReal_one]

end Events

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]
  (η : Measure Inputs) [IsProbabilityMeasure η] (prod : ProductLaw ν η)
  (m n : ℕ) (R : Tree (Fin (a^n)) a n)
  (hp : ∀ x, R.p x = ν.real {z | cell ha n z = x}) (G : Finset (Fin (a^n)))

theorem meas_cell (n : ℕ) : Measurable (cell ha n) :=
  (continuous_symbol ha n).measurable.comp (measurable_encode ha)

include prod hp in
omit [IsProbabilityMeasure ν] in
theorem block_mass (F : Finset (Block a m n)) :
    η.real {x | circleBlock ha m n x ∈ F} = ∑ w ∈ F, R.joint w := by
  rw [preimage_mass η _ (measurable_circleBlock ha m n)]
  apply sum_congr rfl
  intro w _
  rw [rectangles ha ν η prod m n w, Tree.joint]
  exact prod_congr rfl fun i _ => (hp _).symm

include prod hp in
theorem rejection :
    η.real {x | ¬ ∀ i, circleBlock ha m n x i ∈ G} ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ j ∈ G, R.p j) := by
  let A := {z | cell ha n z ∈ G}
  have hA : MeasurableSet A := G.measurableSet.preimage (meas_cell ha n)
  have r : ν.real Aᶜ = 1 - ∑ j ∈ G, R.p j := by
    rw [compl_mass _ A hA]
    unfold A
    rw [preimage_mass _ _ (meas_cell ha n)]
    simp only [hp]
  conv_rhs => rw [← Fintype.card_fin (m+1), ← card_univ]
  refine cover η _ _ (fun i : Fin (m+1) => {x | x i.val ∈ Aᶜ}) _ ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact ⟨i,mem_univ _,hi⟩
  · intro i _
    have hi : Measurable (fun x : Inputs => x i.val) := measurable_id.eval
    have e := congrArg (fun μ : Measure Point => μ.real Aᶜ) (product_common ν η prod i.val)
    rw [r, Measure.real_def, Measure.map_apply hi hA.compl] at e
    exact e.le

#print axioms block_mass
#print axioms rejection

variable (U H : ℝ) (hU : 0 < U) (hH : 0 < H)
  (small : ∀ u : ℕ, (∑ w : Fin (m+1) → Fin (a^n) with
    (∑ i, (w i).val) = u ∧ ∀ i, w i ∈ G, R.joint w) ≤ U)

include prod hp hU small in
omit [IsProbabilityMeasure ν] in
/-- A retained output cell is covered by at most (m+1)^2 retained prefix sums.
The tail carry may be arbitrarily dependent on the prefix sum. -/
theorem retained_cell (y : Word a n) :
    η.real {x | cell ha n (sumAt m x) = y ∧ ∀ i, circleBlock ha m n x i ∈ G} ≤
      (↑(m+1 : ℕ) : ℝ)^2 * U := by
  let C := CarryCells.candidates (m+1) (a^n) y.val
  let F := fun u : ℕ => univ.filter (fun w : Block a m n =>
    (∑ i, (w i).val) = u ∧ ∀ i, w i ∈ G)
  have hc : (C.toFinset.card : ℝ) ≤ (↑(m+1 : ℕ) : ℝ)^2 := by
    have h := List.toFinset_card_le C
    rw [show C.length = (m+1)*(m+1) from CarryCells.candidates_length _ _ _, ← sq] at h
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hU.le)
  refine cover η _ C.toFinset (fun u => {x | circleBlock ha m n x ∈ F u}) U ?_ ?_
  · intro x hx
    obtain ⟨hy,hg⟩ := hx
    have e := carry ha m n x
    rw [hy] at e
    exact ⟨_,List.mem_toFinset.mpr e, mem_filter.mpr ⟨mem_univ _,rfl,hg⟩⟩
  · intro u _
    rw [block_mass ha ν η prod m n R hp (F u)]
    exact small u

include prod hp hU small in
/-- A bound uniform over all collections of output cells. -/
theorem collection (F : Finset (Word a n)) :
    (η.map (sumAt m)).real {z | cell ha n z ∈ F} ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ x ∈ G, R.p x) +
      (F.card : ℝ) * ((↑(m+1 : ℕ) : ℝ)^2 * U) := by
  have hF : MeasurableSet {z | cell ha n z ∈ F} :=
    F.measurableSet.preimage (meas_cell ha n)
  rw [Measure.real_def, Measure.map_apply (measurable_sumAt m) hF]
  let B := {x | ¬ ∀ i, circleBlock ha m n x i ∈ G}
  let C := {x | cell ha n (sumAt m x) ∈ F ∧ ∀ i, circleBlock ha m n x i ∈ G}
  have sub : sumAt m ⁻¹' {z | cell ha n z ∈ F} ⊆ B ∪ C := by
    intro x hx
    by_cases h : ∀ i, circleBlock ha m n x i ∈ G
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl h
  refine (split_mass η _ B C sub).trans (add_le_add (rejection ha ν η prod m n R hp G) ?_)
  exact cover η C F
    (fun y => {x | cell ha n (sumAt m x) = y ∧ ∀ i, circleBlock ha m n x i ∈ G}) _
    (fun _ hx => ⟨_, hx.1, rfl, hx.2⟩)
    (fun y _ => retained_cell ha ν η prod m n R hp G U hU small y)


def heavy (σ : Measure Point) (n : ℕ) (H : ℝ) :=
  univ.filter (fun y : Word a n => H ≤ σ.real {z | cell ha n z = y})

theorem heavy_count (σ : Measure Point) [IsProbabilityMeasure σ] (n : ℕ)
    (H : ℝ) (hH : 0 < H) :
    ((heavy ha σ n H).card : ℝ) ≤ 1 / H := by
  rw [le_div_iff₀ hH]
  calc
    _ = ∑ _y ∈ heavy ha σ n H, H := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ heavy ha σ n H, σ.real {z | cell ha n z = y} :=
      sum_le_sum (fun _ hy => (mem_filter.mp hy).2)
    _ ≤ 1 := by
      rw [← preimage_mass σ _ (meas_cell ha n)]
      exact measureReal_le_one

include prod hp hU hH small in
/-- Real mass of the heavy cells of the actual circle sum. -/
theorem bound :
    (η.map (sumAt m)).real {z | H ≤ (η.map (sumAt m)).real
      {z' | cell ha n z' = cell ha n z}} ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ x ∈ G, R.p x) + (↑(m+1 : ℕ) : ℝ)^2 * U / H := by
  let σ := η.map (sumAt m)
  let : IsProbabilityMeasure σ :=
    ⟨by rw [show σ = η.map (sumAt m) from rfl, Measure.map_apply (measurable_sumAt m)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have eq : {z | H ≤ σ.real {z' | cell ha n z' = cell ha n z}} =
      {z | cell ha n z ∈ heavy ha σ n H} := by
    ext z
    simp [heavy]
  change σ.real {z | H ≤ σ.real {z' | cell ha n z' = cell ha n z}} ≤ _
  rw [eq]
  refine (collection ha ν η prod m n R hp G U hU small (heavy ha σ n H)).trans ?_
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_right (heavy_count ha σ n H hH)
    (mul_nonneg (sq_nonneg _) hU.le)).trans_eq (by ring)

include prod hp hU hH small in
theorem sum_bound :
    (∑ y ∈ heavy ha (η.map (sumAt m)) n H, (η.map (sumAt m)).real
      {z | cell ha n z = y}) ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ x ∈ G, R.p x) + (↑(m+1 : ℕ) : ℝ)^2 * U / H := by
  let : IsProbabilityMeasure (η.map (sumAt m)) :=
    ⟨by rw [Measure.map_apply (measurable_sumAt m) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [← preimage_mass _ _ (meas_cell ha n)]
  simpa only [heavy, mem_filter, mem_univ, true_and] using
    bound ha ν η prod m n R hp G U H hU hH small

#print axioms retained_cell
#print axioms collection
#print axioms heavy_count
#print axioms bound
#print axioms sum_bound
end HeavyCells
