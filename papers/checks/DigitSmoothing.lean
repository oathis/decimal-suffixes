import DigitReversal
import DigitEntropy
import SmoothConclusion

/-!
# Smoothing for actual stationary ergodic digits

The digit at time i has place value a^i in U. The hypotheses concern
the original stationary digit process and its block entropy. Reversal,
the auxiliary circle law and all smoothing data are constructed.
-/
open CircleDigits MeasureTheory Filter Finset PrefixTree HeavyCells Smoothing
open scoped Topology
noncomputable section
namespace DigitReversal
set_option maxHeartbeats 1400000

variable {a : ℕ} (ha : 2 ≤ a) {Θ : Type} [MeasurableSpace Θ]
  (κ : Measure Θ) [IsProbabilityMeasure κ] (T : Θ ≃ᵐ Θ) (he : Ergodic T κ)
  (D : Θ → Fin a) (hD : Measurable D)

include he in
theorem dynamics (hp : PositiveRate ha κ T D hD) :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_i : IsProbabilityMeasure μ),
      Nonempty (Dynamics ha (law ha κ T D hD) μ) := by
  obtain ⟨ν,hν,e,m⟩ := exists_law ha κ T he D hD (not_maximal ha κ T D hD hp)
  let _ : IsProbabilityMeasure ν := hν
  have eq := law_transfer ha κ T D hD ν m
  rw [← eq]
  exact exists_dynamics ha ν e (rate_transfer ha κ T D hD ν eq hp)

include he in
theorem smoothing (hp : PositiveRate ha κ T D hD) (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha (law ha κ T D hD) s v k := by
  obtain ⟨Ω,m,μ,i,⟨A⟩⟩ := dynamics ha κ T he D hD hp
  exact A.smoothing s hs hu

open DecimalSmoothing
variable (d : Θ → Fin 10) (hd : Measurable d)

include he in
theorem decimal (hp : PositiveRate ten κ T d hd) :
    ∃ v : ℝ, 0 < v ∧ ∃ k : ℕ, ∃ hk : 0 < k,
      Tendsto (fun n => (law ten κ T d hd n).mass ten exponent v) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, Atoms (law ten κ T d hd) v n k hk := by
  obtain ⟨Ω,m,μ,i,⟨A⟩⟩ := dynamics ten κ T he d hd hp
  exact smoothing_decimal _ A

include he in
theorem lemma_two (hp : PositiveRate ten κ T d hd) :
    let p := fun n (i : Fin (10^n)) => κ.real {θ | U T d n θ = i}
    ∃ (k : ℕ) (G : ∀ n : ℕ, Finset (Fin (10^n))), 0 < k ∧
      (∀ n, 0 < ∑ i ∈ G n, p n i) ∧
      Tendsto (fun n => ∑ i ∈ G n, p n i) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, ∀ m : ℕ,
        (∑ w : Fin k → Fin (10^n) with (∑ i, (w i).val) = m,
           ∏ i, (if w i ∈ G n then p n (w i) else 0) / (∑ x ∈ G n, p n x)) ≤
          Real.exp (-(3/4 * ((n:ℝ)*Real.log 10))) := by
  obtain ⟨v,_,k,H⟩ := smoothing ten κ T he d hd hp exponent
    (by norm_num [exponent]) (by norm_num [exponent])
  refine ⟨k, fun n => (law ten κ T d hd n).safe ten exponent v, H.positive,
    fun n => (law ten κ T d hd n).mass_pos ten, H.limit, ?_⟩
  filter_upwards [H.bound] with n hn
  intro m
  have h := hn m
  norm_num only [Nat.cast_ofNat] at h
  apply le_trans _ h
  apply le_of_eq
  rw [WordLaw.sumProb]
  refine sum_congr rfl (fun w _ => ?_)
  unfold Tree.trimJoint
  apply prod_congr rfl
  intro i _
  unfold Tree.trim
  split <;> rfl

#print axioms dynamics
#print axioms smoothing
#print axioms decimal
#print axioms lemma_two
end DigitReversal
