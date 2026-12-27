import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predictable smoothing over all offsets

Finite probability version of the offset argument from A and B. A local
conditional estimate is tested against every nonnegative prefix weight.
All b terminal weights are controlled under the original law before
making a pointwise choice on the event. The sliding window identity adds
the logarithms of the reciprocal factors exactly once for each complete
start, giving a sharper exponent before the final simplification.
-/

noncomputable section
open Finset
namespace SmoothOffsets

def factor (g d L : ℝ) (b : ℕ) (bad : Bool) : ℝ :=
  Real.exp (if bad then d*b*L else -(g*b)*L)

/-- The relation `same j` records agreement of observed prefixes at j.
Only constancy of earlier decisions on these classes enters the proof.
The field `step` is a single conditional estimate, independent of the
event on which the final probability will be bounded. -/
structure Data (Ω : Type) [Fintype Ω] where
  n : ℕ
  b : ℕ
  hb : 0 < b
  size : 3*b ≤ n
  g : ℝ
  d : ℝ
  L : ℝ
  g_nn : 0 ≤ g
  d_nn : 0 ≤ d
  L_pos : 0 < L
  p : Ω → ℝ
  p_nn : ∀ ω, 0 ≤ p ω
  p_one : ∑ ω, p ω = 1
  Q : ℕ → Ω → ℝ
  Q_nn : ∀ j ω, 0 ≤ Q j ω
  Q_le : ∀ j ω, Q j ω ≤ 1
  bad : ℕ → Ω → Bool
  same : ℕ → Ω → Ω → Prop
  predictable : ∀ i j, i ≤ j → ∀ x y, same j x y → bad i x = bad i y
  step : ∀ j, j+b ≤ n → ∀ W : Ω → ℝ,
    (∀ ω, 0 ≤ W ω) → (∀ x y, same j x y → W x = W y) →
    (∑ ω, p ω * W ω * Q (j+b) ω / factor g d L b (bad j ω)) ≤ ∑ ω, p ω * W ω * Q j ω

namespace Data
variable {Ω : Type} [Fintype Ω] (D : Data Ω)

/-- Logarithm of the reciprocal factor. -/
def score (j : ℕ) (ω : Ω) :=
  (D.b:ℝ) * ((D.g - (D.g + D.d) * (if D.bad j ω then 1 else 0)) * D.L)

theorem exp_score (j : ℕ) (ω : Ω) :
    Real.exp (D.score j ω) = (factor D.g D.d D.L D.b (D.bad j ω))⁻¹ := by
  rw [score, factor, ← Real.exp_neg]
  congr 1
  cases D.bad j ω <;> simp <;> ring

/-- Sum of reciprocal log factors along the offset ending at j. -/
def total (j : ℕ) (ω : Ω) : ℝ :=
  if _h : D.b ≤ j then total (j-D.b) ω + D.score (j-D.b) ω else 0
termination_by j
decreasing_by exact Nat.sub_lt (D.hb.trans_le _h) D.hb

theorem total_initial {j : ℕ} (hj : j < D.b) (ω : Ω) : D.total j ω = 0 := by
  rw [total, dite_eq_right (not_le_of_gt hj)]

theorem total_add (j : ℕ) (ω : Ω) :
    D.total (j+D.b) ω = D.total j ω + D.score j ω := by
  rw [total, dite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem total_same {j : ℕ} {x y : Ω} (e : D.same j x y) (t : ℕ) (ht : t ≤ j) :
    D.total t x = D.total t y := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases lt_or_ge t D.b with h | h
    · rw [D.total_initial h, D.total_initial h]
    have hlt := Nat.sub_lt (D.hb.trans_le h) D.hb
    have hle := hlt.le.trans ht
    conv => lhs; rw [total, dite_eq_left h]
    conv => rhs; rw [total, dite_eq_left h]
    rw [ih _ hlt hle, score, score, D.predictable _ _ hle x y e]

def term (j : ℕ) (ω : Ω) := D.p ω * Real.exp (D.total j ω) * D.Q j ω

theorem term_nn (j : ℕ) (ω : Ω) : 0 ≤ D.term j ω :=
  mul_nonneg (mul_nonneg (D.p_nn ω) (Real.exp_pos _).le) (D.Q_nn _ _)

theorem term_step (j : ℕ) (hj : j+D.b ≤ D.n) :
    ∑ ω, D.term (j+D.b) ω ≤ ∑ ω, D.term j ω := by
  have loc := D.step j hj (fun ω => Real.exp (D.total j ω))
    (fun _ => (Real.exp_pos _).le)
    (fun _ _ e => congrArg Real.exp (D.total_same e j le_rfl))
  apply le_trans _ loc
  apply sum_le_sum
  intro ω _
  rw [term, total_add, Real.exp_add, exp_score, div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- Unconditional expectation bound at a fixed endpoint. -/
theorem expectation (j : ℕ) (hj : j ≤ D.n) : ∑ ω, D.term j ω ≤ 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge j D.b with h | h
    · rw [← D.p_one]
      apply sum_le_sum
      intro ω _
      rw [term, total_initial D h, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (D.p_nn ω) (D.Q_le j ω)
    have hlt := Nat.sub_lt (D.hb.trans_le h) D.hb
    have hh := D.term_step (j-D.b) (by rw [Nat.sub_add_cancel h]; exact hj)
    rw [Nat.sub_add_cancel h] at hh
    exact hh.trans (ih _ hlt (hlt.le.trans hj))

/-- Sliding the terminal window over one more start contributes exactly
one new score. This counts all offsets without choosing one in advance. -/
theorem all_offsets (t : ℕ) (ω : Ω) :
    ∑ r ∈ range D.b, D.total (t+r) ω = ∑ i ∈ range t, D.score i ω := by
  induction t with
  | zero =>
    rw [sum_range_zero]
    apply sum_eq_zero
    intro r hr
    rw [Nat.zero_add, D.total_initial (mem_range.mp hr)]
  | succ t ih =>
    have slide := sum_range_succ (fun k => D.total (t+k) ω) D.b
    rw [sum_range_succ', ih, total_add, Nat.add_zero] at slide
    have rearrange : ∑ k ∈ range D.b, D.total (t+(k+1)) ω =
        ∑ k ∈ range D.b, D.total (t+1+k) ω := by
      apply sum_congr rfl
      intro k _
      rw [show t + (k+1) = t+1+k by omega]
    rw [rearrange] at slide
    rw [sum_range_succ]
    exact add_right_cancel (slide.trans (by ring))

theorem score_sum (t : ℕ) (ω : Ω) :
    ∑ i ∈ range t, D.score i ω =
      (D.b:ℝ) * ((D.g*t - (D.g+D.d) *
        (((range t).filter (fun i => D.bad i ω)).card : ℝ)) * D.L) := by
  unfold score
  rw [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range,
    ← mul_sum, sum_boole, mul_comm (t:ℝ)]

def starts := D.n - D.b + 1

theorem terminal (r : ℕ) (hr : r ∈ range D.b) : D.starts + r ≤ D.n := by
  have h := D.size
  have k := mem_range.mp hr
  unfold starts
  omega

theorem starts_le : D.starts ≤ D.n := by
  simpa only [Nat.add_zero] using D.terminal 0 (mem_range.mpr D.hb)

/-- The lower bound for one reciprocal log-product obtained by averaging. -/
def gain (ε : ℝ) :=
  (D.g*(D.starts:ℝ) - (D.g+D.d)*(2*ε*D.n)) * D.L

theorem pick (ω : Ω) {ε : ℝ}
    (badCount : (((range D.n).filter (fun i => D.bad i ω)).card : ℝ) ≤ 2*ε*D.n) :
    ∃ r ∈ range D.b, D.gain ε ≤ D.total (D.starts+r) ω := by
  apply exists_le_of_sum_le ⟨0, mem_range.mpr D.hb⟩
  rw [sum_const, nsmul_eq_mul, card_range, D.all_offsets, D.score_sum, gain]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ D.L_pos.le
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (add_nonneg D.g_nn D.d_nn)
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (range_mono D.starts_le)))) badCount

theorem point (ω : Ω) {ε B : ℝ}
    (badCount : (((range D.n).filter (fun i => D.bad i ω)).card : ℝ) ≤ 2*ε*D.n)
    (floor : ∀ j, j ≤ D.n → Real.exp (-B) ≤ D.Q j ω) :
    D.p ω * Real.exp (D.gain ε - B) ≤ ∑ r ∈ range D.b, D.term (D.starts+r) ω := by
  obtain ⟨r,hr,hg⟩ := D.pick ω badCount
  apply le_trans _ (single_le_sum (f:=fun r => D.term (D.starts+r) ω)
    (fun _ _ => D.term_nn _ _) hr)
  rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, term]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (D.p_nn ω))
    (floor _ (D.terminal r hr)) (Real.exp_pos _).le
    (mul_nonneg (D.p_nn ω) (Real.exp_pos _).le)

theorem terminal_sum : (∑ ω, ∑ r ∈ range D.b, D.term (D.starts+r) ω) ≤ (D.b:ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _r ∈ range D.b, (1:ℝ) := by
      exact sum_le_sum (fun r hr => D.expectation _ (D.terminal r hr))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, mul_one]

/-- The exact count of complete starts is retained in this stronger form.
There is no sign assumption on the resulting exponent. -/
theorem sharp (E : Finset Ω) {ε B : ℝ}
    (badCount : ∀ ω ∈ E, (((range D.n).filter (fun i => D.bad i ω)).card : ℝ) ≤ 2*ε*D.n)
    (floor : ∀ ω ∈ E, ∀ j, j ≤ D.n → Real.exp (-B) ≤ D.Q j ω) :
    ∑ ω ∈ E, D.p ω ≤ (D.b:ℝ) * Real.exp (B - D.gain ε) := by
  rw [← neg_sub (D.gain ε) B, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), sum_mul]
  apply le_trans (sum_le_sum (fun ω h => D.point ω (badCount ω h) (floor ω h)))
  apply le_trans _ D.terminal_sum
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sum_nonneg (fun _ _ => D.term_nn _ _))

theorem gain_lower {ε : ℝ} (he : 0 ≤ ε) (rate : 0 ≤ D.g - 3*ε*(D.g+D.d)) :
    (D.g - 3*ε*(D.g + D.d)) * ((D.n:ℝ) - 2*D.b) * D.L ≤ D.gain ε := by
  have hsize : 3*(D.b:ℝ) ≤ D.n := by exact_mod_cast D.size
  have hb : D.b ≤ D.n := by have := D.size; omega
  have hs : (D.starts:ℝ) = (D.n:ℝ) - D.b + 1 := by
    rw [starts, Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
  have h1 : (D.n:ℝ) - 2*D.b ≤ (D.starts:ℝ) := by
    rw [hs]
    linarith only [Nat.cast_nonneg (α:=ℝ) D.b]
  have h2 : 2*(D.n:ℝ) ≤ 3*(D.starts:ℝ) := by
    rw [hs]
    linarith only [hsize]
  unfold gain
  apply mul_le_mul_of_nonneg_right _ D.L_pos.le
  apply (mul_le_mul_of_nonneg_left h1 rate).trans
  linarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg he (add_nonneg D.g_nn D.d_nn))]

/-- Probability of a retained point event on the original sample space. -/
theorem bound (E : Finset Ω) {ε B : ℝ}
    (he : 0 ≤ ε) (rate : 0 ≤ D.g - 3*ε*(D.g+D.d))
    (badCount : ∀ ω ∈ E, (((range D.n).filter (fun i => D.bad i ω)).card : ℝ) ≤ 2*ε*D.n)
    (floor : ∀ ω ∈ E, ∀ j, j ≤ D.n → Real.exp (-B) ≤ D.Q j ω) :
    ∑ ω ∈ E, D.p ω ≤ (D.b:ℝ) *
      Real.exp (B - (D.g - 3*ε*(D.g + D.d)) * ((D.n:ℝ) - 2*D.b) * D.L) := by
  apply (D.sharp E badCount floor).trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (sub_le_sub_left (D.gain_lower he rate) B)) (Nat.cast_nonneg _)

#print axioms expectation
#print axioms all_offsets
#print axioms sharp
#print axioms bound
end Data
end SmoothOffsets
