import SieveConclusion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer of rare retained events, paper A, Section 7

The same finite atom set carries a true law p and a comparison law q.
Atoms of either law may have zero mass. The only support requirement is
that p gives zero mass to q-null atoms. When the sample in the final
experiment is longer than the prefix under comparison, the two laws here
live on the shorter words. Only the probability of the corresponding miss
event is identified across the two sample spaces.

The proof tilts q on the retained miss event by exp(δ log X). This avoids
dividing by the probability of the event and treats a null event directly.
The separate binary estimate gives the formula stated in the paper.
-/
noncomputable section
namespace BadTransfer
open SieveConclusion Finset

/-- True and reference masses, with retention and low-score flags. -/
structure Table where
  size : ℕ
  p : Fin size → ℝ
  q : Fin size → ℝ
  p_nn : ∀ i, 0 ≤ p i
  q_nn : ∀ i, 0 ≤ q i
  p_one : ∑ i, p i = 1
  q_one : ∑ i, q i = 1
  supp : ∀ i, 0 < p i → 0 < q i
  retained : Fin size → Bool
  miss : Fin size → Bool

namespace Table
variable (T : Table)

def kl : ℝ := ∑ i, T.p i * (Real.log (T.p i) - Real.log (T.q i))

def event (a : Fin T.size → ℝ) (B : Fin T.size → Bool) : ℝ :=
  ∑ i, if B i then a i else 0

def keptMiss (i : Fin T.size) := T.retained i && T.miss i

def discarded := T.event T.p (fun i => ! T.retained i)

theorem split_miss : T.event T.p T.miss ≤ T.event T.p T.keptMiss + T.discarded := by
  unfold discarded event
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases h : T.retained i <;> cases g : T.miss i <;> simp [keptMiss, h, g, T.p_nn i]

theorem ref_null (B : Fin T.size → Bool) (h : T.event T.q B = 0) :
    T.event T.p B = 0 := by
  have hn (i : Fin T.size) (_ : i ∈ univ) : 0 ≤ if B i then T.q i else 0 := by
    split
    · exact T.q_nn i
    · exact le_refl _
  have vanish := (sum_eq_zero_iff_of_nonneg hn).mp h
  apply sum_eq_zero
  intro i hi
  specialize vanish i hi
  cases e : B i with
  | false => simp
  | true =>
    simp only [e, ite_true] at vanish ⊢
    exact le_antisymm (le_of_not_gt (fun hp => (T.supp i hp).ne' vanish)) (T.p_nn i)

/-- Finite entropy inequality obtained by summing log u ≤ u − 1. -/
theorem tilted (g : Fin T.size → ℝ) (K : ℝ) (pos : 0 < K)
    (budget : ∑ i, T.q i * Real.exp (g i) ≤ K) :
    ∑ i, T.p i * g i ≤ T.kl + Real.log K := by
  let a := fun i => T.q i * Real.exp (g i) / K
  have hs : ∑ i, a i ≤ 1 := by
    simp only [a, div_eq_mul_inv, ← sum_mul]
    rw [mul_inv_le_iff₀ pos, one_mul]
    exact budget
  have step (i : Fin T.size) :
      T.p i * g i ≤ T.p i * (Real.log (T.p i) - Real.log (T.q i)) +
        T.p i * Real.log K + (a i - T.p i) := by
    rcases (T.p_nn i).eq_or_lt with h|h
    · have hn : 0 ≤ a i :=
        div_nonneg (mul_nonneg (T.q_nn i) (Real.exp_pos _).le) pos.le
      simpa only [← h, zero_mul, add_zero, zero_add, sub_zero] using hn
    · have hq := T.supp i h
      have ha := mul_pos hq (Real.exp_pos (g i))
      have hi : 0 < a i := div_pos ha pos
      have l := mul_le_mul_of_nonneg_right
        (Real.log_le_sub_one_of_pos (div_pos hi h)) h.le
      rw [Real.log_div hi.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at l
      have loga : Real.log (a i) = Real.log (T.q i) + g i - Real.log K := by
        rw [show a i = T.q i * Real.exp (g i) / K from rfl, Real.log_div ha.ne' pos.ne',
          Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [loga] at l
      linarith
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, T.p_one, one_mul] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr hs))

theorem kl_nonneg : 0 ≤ T.kl := by
  have h := T.tilted (fun _ => 0) 1 zero_lt_one (by simp [T.q_one])
  simpa using h

/-- The bound depends on an upper estimate for the reference probability
and stays valid when that probability is exactly zero. -/
theorem transfer (B : Fin T.size → Bool) (r C : ℝ) (c : 0 ≤ C)
    (small : T.event T.q B * Real.exp r ≤ C) :
    T.event T.p B * r ≤ T.kl + Real.log (1+C) := by
  let g := fun i => if B i then r else 0
  have z : ∑ i, T.q i * Real.exp (g i) ≤ 1+C := by
    refine le_trans ?_ (add_le_add (le_of_eq T.q_one) small)
    unfold event
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    cases h : B i with
    | false => simp [g, h]
    | true => simpa [g, h] using le_add_of_nonneg_left (a := T.q i * Real.exp r) (T.q_nn i)
  have eq : T.event T.p B * r = ∑ i, T.p i * g i := by
    unfold event
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    cases h : B i <;> simp [h, g]
  rw [eq]
  exact T.tilted g _ (add_pos_of_pos_of_nonneg zero_lt_one c) z

theorem binary (B : Fin T.size → Bool) (h : 0 < T.event T.q B) :
    T.event T.p B * Real.log (1 / T.event T.q B) ≤ T.kl + Real.log 2 := by
  have hit : T.event T.q B * Real.exp (Real.log (1 / T.event T.q B)) ≤ 1 := by
    rw [Real.exp_log (one_div_pos.mpr h), one_div, mul_inv_cancel₀ h.ne']
  simpa only [one_add_one_eq_two] using T.transfer B _ 1 zero_le_one hit

theorem miss_bound (r C : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ C)
    (rare : T.event T.q T.keptMiss ≤ C * Real.exp (-r)) :
    T.event T.p T.miss * r ≤ T.kl + Real.log (1+C) + T.discarded * r := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at rare
  refine (mul_le_mul_of_nonneg_right T.split_miss hr).trans ?_
  rw [add_mul]
  exact add_le_add (T.transfer T.keptMiss r C hc rare) (le_refl _)

end Table

variable {D : Experiments ℝ}

abbrev Times (D : Experiments ℝ) (n : ℕ) := (D.atScale n).Time

def missMass (D : Experiments ℝ) (n : ℕ) (w : Times D n) :=
  (D.atScale n).P.E (fun x => (D.atScale n).miss D.params.τ x w)

/-- One table for each scale n and history length w. The same constants
and thresholds must work simultaneously for every w at that scale. -/
structure Data (D : Experiments ℝ) where
  atTime : ∀ n, Times D n → Table
  link : ∀ n w, missMass D n w = (atTime n w).event (atTime n w).p (atTime n w).miss
  X : ℕ → ℝ
  growth : ∀ M : ℝ, Eventually fun n => M ≤ X n
  δ : ℝ
  C : ℝ
  pos : 0 < δ
  nn : 0 ≤ C
  rare : Eventually fun n => ∀ w,
    let T := atTime n w
    T.event T.q T.keptMiss ≤ C * Real.exp (-(δ * Real.log (X n)))
  information : ArbitrarilySmall fun ε n => ∀ w, (atTime n w).kl ≤ ε * Real.log (X n)
  trim : ArbitrarilySmall fun ε n => ∀ w, (atTime n w).discarded ≤ ε

/-- Equation (7), including the discarded mass and the uniform quantifier
over the times of the final experiment. -/
theorem Data.bad (H : Data D) : D.BadHistories := by
  intro ε he
  have h3 : (0 : ℝ) < 3 := by norm_num
  have third : 0 < ε / 3 := div_pos he h3
  have hd : 0 < ε / 3 * H.δ := mul_pos third H.pos
  let L := Real.log (1+H.C)
  let t := max 1 (L / (ε / 3 * H.δ))
  obtain ⟨k₁, h₁⟩ := H.growth (Real.exp t)
  obtain ⟨k₂, h₂⟩ := H.rare
  obtain ⟨k₃, h₃⟩ := H.information _ hd
  obtain ⟨k₄, h₄⟩ := H.trim _ third
  refine ⟨k₁+k₂+k₃+k₄, ?_⟩
  intro n hn w
  have hl : t ≤ Real.log (H.X n) := by
    rw [← Real.log_exp t]
    exact Real.log_le_log (Real.exp_pos _) (h₁ n (by omega))
  have hl' : 0 < Real.log (H.X n) :=
    zero_lt_one.trans_le ((le_max_left _ _).trans hl)
  have hL : L ≤ ε / 3 * H.δ * Real.log (H.X n) :=
    (div_le_iff₀' hd).mp ((le_max_right _ _).trans hl)
  have r := mul_pos H.pos hl'
  let T := H.atTime n w
  change missMass D n w ≤ ε
  rw [H.link]
  apply le_of_mul_le_mul_right _ r
  have h := T.miss_bound _ _ r.le H.nn (h₂ n (by omega) w)
  refine h.trans ?_
  have hkl := h₃ n (by omega) w
  have htrim := mul_le_mul_of_nonneg_right (h₄ n (by omega) w) r.le
  exact (add_le_add (add_le_add hkl hL) htrim).trans (le_of_eq (by ring))

#print axioms Table.ref_null
#print axioms Table.tilted
#print axioms Table.binary
#print axioms Table.miss_bound
#print axioms Data.bad
end BadTransfer
