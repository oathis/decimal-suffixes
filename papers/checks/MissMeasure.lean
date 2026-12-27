import HeavyRecurrence

/-!
# Counting visits to a measurable exceptional set

A uniform bound on the mass of simultaneous membership in A and a
shifted exceptional event controls the probability of many such visits.
No independence or stationarity is used here.
-/

open CircleDigits MeasureTheory Finset
noncomputable section
namespace HeavyCells

def miss (a : ℕ) (B : Set Point) (n : ℕ) (x : Point) : ℝ :=
  ∑ j ∈ range n, B.indicator (fun _ => (1 : ℝ)) ((times a)^[j] x)

theorem miss_nonneg (a : ℕ) (B : Set Point) (n : ℕ) (x : Point) :
    0 ≤ miss a B n x := by
  apply sum_nonneg
  intro j _
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem miss_add (a : ℕ) (B : Set Point) (l n : ℕ) (x : Point) :
    miss a B (l+n) x = miss a B l x + miss a B n ((times a)^[l] x) := by
  unfold miss
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm l j, Function.iterate_add_apply]

theorem miss_one (a : ℕ) (B : Set Point) (x : Point) (hx : x ∈ B) :
    miss a B 1 x = 1 := by
  simp [miss, hx]

theorem missed (a : ℕ) (σ : Measure Point) [IsProbabilityMeasure σ]
    (A B : Set Point) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {δ ε : ℝ} (hd : 0 < δ)
    (lim : ∀ j : ℕ, σ.real (A ∩ ((times a)^[j]) ⁻¹' B) ≤ ε)
    (n : ℕ) (hn : 0 < n) :
    σ.real A ≤ σ.real {x | miss a B n x ≤ δ * n} + ε / δ := by
  let S (j : ℕ) := A ∩ ((times a)^[j]) ⁻¹' B
  let F (j : ℕ) := (S j).indicator (fun _ => (1 : ℝ))
  have hs (j : ℕ) : MeasurableSet (S j) :=
    hA.inter (hB.preimage ((measurable_times a).iterate j))
  have hi : ∀ j ∈ range n, Integrable (F j) σ :=
    fun j _ => (integrable_const _).indicator (hs j)
  have h0 : 0 ≤ᵐ[σ] (fun x => ∑ j ∈ range n, F j x) :=
    Filter.Eventually.of_forall fun x =>
      sum_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have h := mul_meas_ge_le_integral_of_nonneg h0 (integrable_finsetSum _ hi) (δ * n)
  rw [integral_finsetSum _ hi] at h
  have hsum : ∑ j ∈ range n, (∫ x, F j x ∂σ) ≤ (n : ℝ) * ε := by
    have he (j : ℕ) : (∫ x, F j x ∂σ) = σ.real (S j) := integral_indicator_one (hs j)
    have hu := sum_le_sum (s := range n) fun j _ => (he j).le.trans (lim j)
    rwa [sum_const, card_range, nsmul_eq_mul] at hu
  let E := {x | δ * n ≤ ∑ j ∈ range n, F j x}
  have he : σ.real E ≤ ε / δ := by
    rw [le_div_iff₀ hd, ← mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
    change _ ≤ (n : ℝ) * ε
    exact le_trans (le_of_eq (by unfold E; ring)) (h.trans hsum)
  refine le_trans (split_mass σ A _ E ?_) (add_le_add_right he _)
  intro x hx
  by_cases hg : miss a B n x ≤ δ * n
  · exact Or.inl hg
  right
  have heq : ∑ j ∈ range n, F j x = miss a B n x := by
    apply sum_congr rfl
    intro j _
    classical
    simp [F, S, Set.indicator_apply, hx]
  exact (le_of_not_ge hg).trans_eq heq.symm

#print axioms miss_nonneg
#print axioms miss_add
#print axioms miss_one
#print axioms missed
end HeavyCells
