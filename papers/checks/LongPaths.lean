import Empirical
import PathWitness

/-! Finite path ensembles with explicit errors for stationarity,
admissibility and entropy, all for the same probability law. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open DecimalTransfer

def speed (b : ℕ) := Real.log ((b:ℝ) + 1) - Real.log b

theorem speed_pos {b : ℕ} (hb : 0 < b) : 0 < speed b :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

theorem path_lower {b N K : ℕ} (hb : 0 < b) (ineq : (b+1)^N < K * b^N) :
    0 < K ∧ (N:ℝ) * speed b < Real.log (K:ℝ) := by
  have hk : 0 < K := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at ineq
  have he : ((b:ℝ)+1)^N < (K:ℝ) * (b:ℝ)^N := by exact_mod_cast ineq
  have h := Real.log_lt_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  refine ⟨hk, ?_⟩
  unfold speed
  linarith only [h]

theorem approximate (G : ℕ → Sieve) {b : ℕ} (hb : 0 < b)
    (bad : Sieve.FamilyBadBase G b) (n : ℕ) :
    ∃ μ : PM, (∀ E, IsClopen E → |mass (S ⁻¹' E) μ - mass E μ| ≤ 1 / (↑(n+1:ℕ):ℝ)) ∧
    (∀ t w p : ℕ, Nat.Prime p → p ∣ (G n).q →
      mass (fails t w p) μ ≤ (↑(t+w:ℕ) : ℝ) / (↑(n+1:ℕ):ℝ)) ∧
    (∀ l : ℕ, 0 < l → (l:ℝ) * speed b ≤ blockH μ l +
      (l:ℝ)^2 * Real.log 10 / (↑(n+1:ℕ):ℝ)) := by
  have hn := Nat.succ_pos n
  obtain ⟨x,_,hi⟩ := bad n (n+1) hn
  obtain ⟨W,e,inj,ok⟩ := path_words (G n) (n+1) x
  rw [← e] at hi
  obtain ⟨pos,bound⟩ := path_lower hb hi
  have hw := card_pos.mp pos
  obtain ⟨μ,avg⟩ := empirical W hw (n+1) hn
  refine ⟨μ,fun E h => average_shift W hw _ hn μ avg E h.1.measurableSet,?_,?_⟩
  · intro t w p hp dvd
    apply average_tail W hw _ hn μ avg _ (fails_clopen t w p).1.measurableSet (t+w)
    intro j hj y hy
    have eq (i : ℕ) : (↑(t+i:ℕ):ℤ) + ↑j = ↑(j+t+i:ℕ) := by omega
    intro fail
    simp only [fails,Set.mem_ofPred_eq,coord_iterate,eq] at fail
    exact fail (ok y hy (j+t) w (by omega) p hp dvd)
  · intro l hl
    have ent := averaged_entropy_sharp W hw _ hn inj μ avg l hl
    have np : 0 < (↑(n+1:ℕ):ℝ) := Nat.cast_pos.mpr hn
    apply (mul_le_mul_iff_right₀ np).mp
    rw [mul_add,mul_div_cancel₀ _ np.ne']
    linarith only [mul_le_mul_of_nonneg_left bound.le (Nat.cast_nonneg l : 0 ≤ (l:ℝ)),ent]

#print axioms speed_pos
#print axioms path_lower
#print axioms approximate
end PathSource
