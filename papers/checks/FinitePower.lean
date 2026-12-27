import FinitePowerCore

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real Smoothing
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! Heavy-cell bounds using only finite-dimensional product measures. -/

variable {a : ℕ} (ha : 2 ≤ a)
section Finite
variable (ν : Measure Point) [IsProbabilityMeasure ν] (m n : ℕ)
  (R : Tree (Fin (a^n)) a n)
  (hp : ∀ x, R.p x = ν.real {z | cell ha n z = x}) (G : Finset (Fin (a^n)))
  (U H : ℝ) (hU : 0 < U) (hH : 0 < H)
  (small : ∀ u : ℕ, (∑ w : Fin (m+1) → Fin (a^n) with
    (∑ i, (w i).val) = u ∧ ∀ i, w i ∈ G, R.joint w) ≤ U)

include hp hU small in
/-- A retained output cell is covered by at most (m+1)^2 retained prefix sums.
The tail carry may be arbitrarily dependent on the prefix sum. -/
theorem tuple_retained_cell (y : Word a n) :
    (tuples ν m).real {x | cell ha n (addPoints m x) = y ∧ ∀ i, readCells ha m n x i ∈ G} ≤
      (↑(m+1 : ℕ) : ℝ)^2 * U := by
  let C := CarryCells.candidates (m+1) (a^n) y.val
  let F := fun u : ℕ => univ.filter (fun w : Block a m n =>
    (∑ i, (w i).val) = u ∧ ∀ i, w i ∈ G)
  have hc : (C.toFinset.card : ℝ) ≤ (↑(m+1 : ℕ) : ℝ)^2 := by
    have h := List.toFinset_card_le C
    rw [show C.length = (m+1)*(m+1) from CarryCells.candidates_length _ _ _, ← sq] at h
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hU.le)
  refine cover (tuples ν m) _ C.toFinset (fun u => {x | readCells ha m n x ∈ F u}) U ?_ ?_
  · intro x hx
    obtain ⟨hy,hg⟩ := hx
    have e := carry_finite ha m n x
    rw [hy] at e
    exact ⟨_,List.mem_toFinset.mpr e, mem_filter.mpr ⟨mem_univ _,rfl,hg⟩⟩
  · intro u _
    rw [tuple_mass ha ν m n R hp (F u)]
    exact small u


include hp hU hH small in
theorem finite_bound :
    (finitePower ν m).real {z | H ≤ atomMass ha (finitePower ν m) n z} ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ x ∈ G, R.p x) + (↑(m+1 : ℕ) : ℝ)^2 * U / H := by
  let F := heavy ha (finitePower ν m) n H
  have hF : MeasurableSet {z | cell ha n z ∈ F} :=
    F.measurableSet.preimage (meas_cell ha n)
  have eq : {z | H ≤ atomMass ha (finitePower ν m) n z} = {z | cell ha n z ∈ F} := by
    ext z
    simp [F, heavy, atomMass]
  rw [eq, Measure.real_def, finitePower, Measure.map_apply (addPoints_meas m) hF]
  let B := {x | ¬ ∀ i, readCells ha m n x i ∈ G}
  let C := {x | cell ha n (addPoints m x) ∈ F ∧ ∀ i, readCells ha m n x i ∈ G}
  have sub : addPoints m ⁻¹' {z | cell ha n z ∈ F} ⊆ B ∪ C := by
    intro x hx
    by_cases h : ∀ i, readCells ha m n x i ∈ G
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl h
  refine (split_mass (tuples ν m) _ B C sub).trans
    (add_le_add (tuple_reject ha ν m n R hp G) ?_)
  have h := cover (tuples ν m) C F
    (fun y => {x | cell ha n (addPoints m x) = y ∧ ∀ i, readCells ha m n x i ∈ G}) _
    (fun _ hx => ⟨_, hx.1, rfl, hx.2⟩)
    (fun y _ => tuple_retained_cell ha ν m n R hp G U hU small y)
  exact h.trans ((mul_le_mul_of_nonneg_right
    (heavy_count ha (finitePower ν m) n H hH)
    (mul_nonneg (sq_nonneg _) hU.le)).trans_eq (by ring))

end Finite

variable (P : ∀ n, WordLaw a n) (ν : Measure Point) [IsProbabilityMeasure ν]
  (hp : ∀ n x, (P n).p x = ν.real {z | cell ha n z = x})

include hp in
theorem finite_vanish {m : ℕ} {s t v : ℝ} (h : Smooth ha P s v (m+1)) (ht : t < s) :
    Tendsto (fun n => (finitePower ν m).real (event ha (finitePower ν m) t n))
      atTop (𝓝 0) := by
  let K : ℝ := ↑(m+1 : ℕ)
  have r := ((tendsto_const_nhds (x := (1:ℝ))).sub h.limit).const_mul K
  have q := (threshold_ratio ha ht).const_mul (K^2)
  have lim := r.add q
  rw [sub_self, mul_zero, mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
  filter_upwards [h.untrimmed ha P] with n hn
  have e := finite_bound ha ν m n ((P n).tree ha) (hp n) ((P n).safe ha s v)
    (threshold a s n) (threshold a t n) (exp_pos _) (exp_pos _) hn
  rw [mul_div_assoc] at e
  exact e

#print axioms tuple_retained_cell
#print axioms finite_bound
#print axioms finite_vanish
end HeavyCells
