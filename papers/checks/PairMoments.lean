import BlockTransfer

/-!
# Second moment from single and double hit bounds, Section 7

All integrals in this file are finite unnormalized sums over one history
and the retained event under the product reference law. No division by
their mass is used. The score is the sum of indicators divided by their
respective reference densities, then divided by the number of selected
primes. The hypotheses on single and paired hits are the one-sided
versions of the normalized Fourier estimates. The finite budget aggregates
their errors. Its asymptotic justification by the large sieve is external.
-/
noncomputable section
namespace PairMoments
open SieveConclusion BlockTransfer Finset

variable {k : ℕ} {W : Words k} {h : Fin W.histories} {r : ℝ}

def weight (W : Words k) (i : Fin W.count) := if W.retained i then W.q i else 0

def E (W : Words k) (h : Fin W.histories) (f : Fin W.count → ℝ) :=
  ∑ i with W.history i = h, weight W i * f i

def mass (W : Words k) (h : Fin W.histories) :=
  ∑ i with W.history i = h, weight W i

theorem w_nn (i : Fin W.count) : 0 ≤ weight W i := by
  unfold weight
  split
  · exact W.q_nn i
  · exact le_refl _

theorem mass_nn (W : Words k) (h : Fin W.histories) : 0 ≤ mass W h :=
  sum_nonneg fun i _ => w_nn i

theorem mass_le (W : Words k) (h : Fin W.histories) :
    mass W h ≤ ∑ i with W.history i = h, W.q i := by
  apply sum_le_sum
  intro i _
  unfold weight
  split
  · exact le_refl _
  · exact W.q_nn i

theorem e_one : E W h (fun _ => 1) = mass W h := by
  simp only [E, mul_one, mass]

theorem e_scale (c : ℝ) (f : Fin W.count → ℝ) :
    E W h (fun i => c * f i) = c * E W h f := by
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem e_add (f g : Fin W.count → ℝ) :
    E W h (fun i => f i + g i) = E W h f + E W h g := by
  simp only [E, mul_add, sum_add_distrib]

theorem e_sub (f g : Fin W.count → ℝ) :
    E W h (fun i => f i - g i) = E W h f - E W h g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem e_sum {m : ℕ} (f : Fin m → Fin W.count → ℝ) :
    E W h (fun i => ∑ j, f j i) = ∑ j, E W h (f j) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem e_mono {f g : Fin W.count → ℝ} (hf : ∀ i, f i ≤ g i) :
    E W h f ≤ E W h g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (w_nn i)

/-- Normalized indicator J/ρ, with the inverse density given explicitly. -/
def hit {n : ℕ} (J : Fin n → Bool) (b : ℝ) (i : Fin n) := if J i then b else 0

/-- The single and pair inequalities are multiplied by the retained mass.
Take b = 1/ρ, R = 2X/(survivor cutoff), A = A_p, and F = A_{pp'}.
Use F p p = 0 and count both orders of each off-diagonal pair. -/
structure Evidence (W : Words k) (h : Fin W.histories) (r : ℝ) where
  m : ℕ
  positive : 0 < m
  J : Fin m → Fin W.count → Bool
  b : Fin m → ℝ
  R : ℝ
  bp : ∀ j, 0 ≤ b j
  cap : ∀ j, b j ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, hit (J j) (b j) i
  A : Fin m → ℝ
  F : Fin m → Fin m → ℝ
  ann : ∀ j, 0 ≤ A j
  fnn : ∀ j l, 0 ≤ F j l
  single : ∀ j, |E W h (hit (J j) (b j)) - mass W h| ≤ mass W h * A j
  pair : ∀ j l, j ≠ l →
    E W h (fun i => hit (J j) (b j) i * hit (J l) (b l) i) ≤
      mass W h * (1 + A j + A l + F j l)
  budget : (m : ℝ) * (R + 1) + (R + 4 * (m : ℝ)) * (∑ j, A j) +
    (∑ j, ∑ l, F j l) ≤ (m : ℝ)^2 * r

namespace Evidence
variable (V : Evidence W h r)

def Y (j : Fin V.m) := hit (V.J j) (V.b j)

def B (j : Fin V.m) (i : Fin W.count) := V.Y j i - 1

theorem diag (j : Fin V.m) :
    E W h (fun i => V.B j i * V.B j i) ≤ mass W h * (V.R * (1+V.A j) + 1) := by
  have point (i : Fin W.count) : V.B j i * V.B j i ≤ V.R * V.Y j i + 1 := by
    unfold B Y hit
    split
    · nlinarith [V.bp j, mul_le_mul_of_nonneg_right (V.cap j) (V.bp j)]
    · norm_num
  have step := e_mono (h := h) point
  rw [e_add, e_scale, e_one] at step
  have high : E W h (V.Y j) - mass W h ≤ mass W h * V.A j := (abs_le.mp (V.single j)).2
  have Rnn := (V.bp j).trans (V.cap j)
  linarith [mul_le_mul_of_nonneg_left high Rnn]

theorem off (j l : Fin V.m) (ne : j ≠ l) :
    E W h (fun i => V.B j i * V.B l i) ≤ mass W h * (2*V.A j + 2*V.A l + V.F j l) := by
  have eq : (fun i => V.B j i * V.B l i) =
      (fun i => V.Y j i * V.Y l i - V.Y j i - V.Y l i + 1) := by
    funext i
    unfold B
    ring
  rw [eq, e_add, e_sub, e_sub, e_one]
  have a : -(mass W h * V.A j) ≤ E W h (V.Y j) - mass W h := (abs_le.mp (V.single j)).1
  have b : -(mass W h * V.A l) ≤ E W h (V.Y l) - mass W h := (abs_le.mp (V.single l)).1
  have c : E W h (fun i => V.Y j i * V.Y l i) ≤
      mass W h * (1 + V.A j + V.A l + V.F j l) := V.pair j l ne
  linarith

theorem term (j l : Fin V.m) :
    E W h (fun i => V.B j i * V.B l i) ≤
    mass W h * ((if l = j then V.R * (1+V.A j)+1 else 0) + (2*V.A j + 2*V.A l + V.F j l)) := by
  by_cases e : l = j
  · subst l
    rw [ite_eq_left rfl]
    apply (V.diag j).trans
    apply mul_le_mul_of_nonneg_left _ (mass_nn W h)
    exact le_add_of_nonneg_right (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (V.ann _)) (mul_nonneg (by norm_num) (V.ann _)))
      (V.fnn _ _))
  · rw [ite_eq_right e, zero_add]
    exact V.off j l (Ne.symm e)

theorem expand :
    (∑ j, ∑ l, E W h (fun i => V.B j i * V.B l i)) =
      (V.m : ℝ)^2 * ∑ i with W.history i = h, W.moment i := by
  have exchange (j : Fin V.m) :
      (∑ l, E W h (fun i => V.B j i * V.B l i)) =
        E W h (fun i => ∑ l, V.B j i * V.B l i) :=
    (e_sum (fun l i => V.B j i * V.B l i)).symm
  simp only [exchange]
  rw [← e_sum (fun j i => ∑ l, V.B j i * V.B l i)]
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hhist := (mem_filter.mp hi).2
  by_cases keep : W.retained i = true
  · have score := V.score i hhist keep
    have total : (∑ j, V.B j i) = (V.m : ℝ) * (W.z i - 1) := by
      simp only [B, Y, sum_sub_distrib, ← score, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
    simp only [weight, Words.moment, keep, ite_true, ← mul_sum, ← sum_mul, total]
    ring
  · simp [weight, Words.moment, keep]

theorem aggregate :
    (∑ j, ∑ l, E W h (fun i => V.B j i * V.B l i)) ≤
      mass W h * ((V.m : ℝ)^2 * r) := by
  have s := sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun l _ => V.term j l))
  refine s.trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left V.budget (mass_nn W h))


include V in
theorem moment (hr : 0 ≤ r) :
    ∑ i with W.history i = h, W.moment i ≤
      r * ∑ i with W.history i = h, W.q i := by
  have ht := V.aggregate
  rw [V.expand] at ht
  have hm : (0 : ℝ) < V.m := Nat.cast_pos.mpr V.positive
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  refine ht.trans ?_
  calc
    _ = (V.m : ℝ)^2 * (r * mass W h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass_le W h) hr)
      (pow_pos hm 2).le

end Evidence

variable {D : Experiments ℝ}

/-- Equation (7) from the normalized hit estimates and a scalar budget.
The eventual bound is uniform over the history lengths and high histories. -/
structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Evidence (words n w) h (C * Real.exp (-(δ * Real.log (X n)))))

namespace Data

def second (A : Data D) : BlockTransfer.Data D where
  toSource := A.toSource
  moment := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    refine ⟨n₀, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n hn w h high
    exact V.moment (mul_nonneg A.nn (Real.exp_pos _).le)

theorem bad (A : Data D) : D.BadHistories := A.second.bad

end Data

#print axioms Evidence.diag
#print axioms Evidence.off
#print axioms Evidence.expand
#print axioms Evidence.aggregate
#print axioms Evidence.moment
#print axioms Data.bad

end PairMoments
