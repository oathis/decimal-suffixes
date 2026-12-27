import CircleComponents

/-!
# A common conull set for equal finite measures

A countably generated sigma algebra suffices. Finite intersections of
generator sets are indexed by lists, including the empty intersection.
-/
open MeasureTheory MeasurableSpace Set
namespace CountableLaws
variable {Y : Type} [MeasurableSpace Y] [CountablyGenerated Y]
  {Θ : Type} [MeasurableSpace Θ]

def test (l : List (countableGeneratingSet Y)) : Set Y :=
  {y | ∀ U ∈ l, y ∈ U.val}

theorem test_append (l r : List (countableGeneratingSet Y)) :
    test (l ++ r) = test l ∩ test r := by
  ext y
  simp only [test, mem_ofPred_eq, mem_inter_iff, List.mem_append]
  exact ⟨fun h => ⟨fun U hu => h _ (.inl hu), fun U hu => h _ (.inr hu)⟩,
    fun h U hu => hu.elim (h.1 U) (h.2 U)⟩

theorem measurable_test (l : List (countableGeneratingSet Y)) : MeasurableSet (test l) := by
  induction l with
  | nil => simp [test]
  | cons U l ih =>
    have eq : test (U :: l) = U.val ∩ test l := by
      ext y
      simp [test]
    rw [eq]
    exact (measurableSet_countableGeneratingSet U.property).inter ih

theorem generating :
    ‹MeasurableSpace Y› = generateFrom (range (test (Y := Y))) := by
  apply le_antisymm
  · apply le_trans (generateFrom_countableGeneratingSet (α := Y)).ge
    apply generateFrom_mono
    intro U hu
    refine ⟨[⟨U,hu⟩], ?_⟩
    ext y
    simp [test]
  · apply generateFrom_le
    rintro _ ⟨l, rfl⟩
    exact measurable_test l

theorem simultaneously (κ : Measure Θ) (ν : Θ → Measure Y) [∀ θ, IsFiniteMeasure (ν θ)]
    (ρ : Measure Y) (h : ∀ S, MeasurableSet S → ∀ᵐ θ ∂κ, ν θ S = ρ S) :
    ∀ᵐ θ ∂κ, ν θ = ρ := by
  let : Countable (countableGeneratingSet Y) := countable_countableGeneratingSet.to_subtype
  have allTest : ∀ᵐ θ ∂κ, ∀ l, ν θ (test l) = ρ (test l) :=
    ae_all_iff.mpr (fun l => h _ (measurable_test l))
  apply allTest.mono
  intro θ eq
  apply Measure.ext_of_generateFrom_of_iUnion (range test) (fun _ => univ) generating _
    (iUnion_const _) _ (fun _ => measure_ne_top _ _)
  · rintro _ ⟨l, rfl⟩
    exact eq l
  · rintro _ ⟨l, rfl⟩ _ ⟨r, rfl⟩ _
    exact ⟨_, test_append l r⟩
  · intro _
    exact ⟨[], by ext; simp [test]⟩

#print axioms test_append
#print axioms measurable_test
#print axioms generating
#print axioms simultaneously
end CountableLaws
