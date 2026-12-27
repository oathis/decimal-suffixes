import CodeSplit

/-! A prescribed code cannot be expensive for many points with small cell mass.
All masses refer to the original probability law on the circle. -/

open CircleDigits CircleRefinement MeasureTheory Finset Real
noncomputable section
namespace HeavyCells

variable {a : ℕ} (ha : 2 ≤ a) (σ : Measure Point) [IsProbabilityMeasure σ]

theorem mass_from_code {n : ℕ} {F : Point → ℝ}
    (hf : LocalAt ha n F) (hnn : ∀ x, 0 ≤ F x) (hp : price ha n F ≤ 1) (s u : ℝ) :
    σ.real {x | threshold a u n ≤ F x} ≤
      σ.real (event ha σ s n) + threshold a s n / threshold a u n := by
  let C := univ.filter (fun i : Word a n => threshold a u n ≤ F (rep ha n i) ∧
    σ.real {z | cell ha n z = i} < threshold a s n)
  let A := {x | cell ha n x ∈ C}
  have sub : {x | threshold a u n ≤ F x} ⊆ event ha σ s n ∪ A := by
    intro x hx
    rcases le_or_gt (threshold a s n) (atomMass ha σ n x) with h|h
    · exact Or.inl h
    · right
      change cell ha n x ∈ C
      exact mem_filter.mpr ⟨mem_univ _,
        le_trans hx (hf x _ (cell_rep ha n _).symm).le, h⟩
  refine (split_mass σ _ _ _ sub).trans (add_le_add le_rfl ?_)
  have hu : 0 < threshold a u n := exp_pos _
  have hr := div_pos (show 0 < threshold a s n from exp_pos _) hu
  have p : (∑ i ∈ C, F (rep ha n i)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun _ _ _ => hnn _)).trans hp
  calc
    σ.real A = ∑ i ∈ C, σ.real {z | cell ha n z = i} :=
      preimage_mass σ _ (meas_cell ha n) C
    _ ≤ ∑ i ∈ C, threshold a s n / threshold a u n * F (rep ha n i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
      exact h2.le.trans ((div_mul_cancel₀ _ hu.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left h1 hr.le))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hr.le p

theorem code_bound {n : ℕ} {F : Point → ℝ}
    (hf : LocalAt ha n F) (hnn : ∀ x, 0 ≤ F x) (hp : price ha n F ≤ 1) (s u : ℝ)
    (E : Set Point) (hE : ∀ x ∈ E, threshold a u n ≤ F x) :
    σ.real E ≤ σ.real (event ha σ s n) + threshold a s n / threshold a u n :=
  le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (show E ⊆ {x | threshold a u n ≤ F x} from fun x hx => hE x hx)))
    (mass_from_code ha σ hf hnn hp s u)

#print axioms mass_from_code
#print axioms code_bound
end HeavyCells
