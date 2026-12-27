import FejerBall
import DecayFactor
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Fixed parameters for all sufficiently long blocks

The exponents are chosen for any target s strictly between zero and one.
They need not coincide with the illustrative choices in the decimal paper.
We use v for one sixteenth of the variance cutoff, and k = (a^b)^2.
-/
open Real
noncomputable section
namespace Smoothing
def slack (s : ℝ) := (1-s)/8
def gain (s : ℝ) := 1 - 2 * slack s
def toll : ℝ := 1/20
def eps (s : ℝ) := slack s / 3
def rate (s : ℝ) := gain s - 3 * eps s * (gain s + toll)
def moment (s : ℝ) := 1 + (slack s)⁻¹

theorem room {s : ℝ} (hs : s < 1) : 0 < slack s := div_pos (sub_pos.mpr hs) (by norm_num)

theorem gain_nn {s : ℝ} (hs : 0 < s) : 0 ≤ gain s := by
  unfold gain slack
  linarith

theorem rate_gt {s : ℝ} (hs : s < 1) : s < rate s := by
  unfold rate eps gain toll slack
  nlinarith [sq_nonneg (1-s)]

structure Ready (a b : ℕ) (s v : ℝ) : Prop where
  base : 2 ≤ a
  pos : 0 < b
  target : 0 < s
  gap : s < 1
  variance : 0 < v
  large : 2 ≤ a^b
  small : (1 / (↑(a^b : ℕ) : ℝ))^2 ≤ 8 * v
  order : moment s ≤ (↑(a^b : ℕ) : ℝ)
  broad : Decay.M 1 1 ≤ exp (toll * log (↑(a^b : ℕ) : ℝ))
  near : Decay.strips (FejerBall.C v) ≤ exp (slack s * log (↑(a^b : ℕ) : ℝ))
  far : Decay.M 1 (moment s) ≤ exp (slack s * log (↑(a^b : ℕ) : ℝ))

theorem log_base {a : ℕ} (ha : 2 ≤ a) : 0 < log (a:ℝ) :=
  log_pos (by exact_mod_cast (show 1 < a from ha))

theorem choose {a : ℕ} (ha : 2 ≤ a) {s v : ℝ} (hs : 0 < s) (hu : s < 1)
    (hv : 0 < v) : ∃ b, Ready a b s v := by
  have lp := log_base ha
  have sp := room hu
  have tp : 0 < toll := by unfold toll; norm_num
  let A := Decay.M 1 1 / (toll * log a)
  let B := Decay.strips (FejerBall.C v) / (slack s * log a)
  let C := Decay.M 1 (moment s) / (slack s * log a)
  obtain ⟨b,h⟩ := exists_nat_gt (max (max (max A B) C)
    (max (max (moment s) (1/(8*v))) 1))
  simp only [max_lt_iff] at h
  have hb : 1 < b := by exact_mod_cast h.2.2
  have bt : b < a^b := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left ha _)
  have gt : (b:ℝ) < (↑(a^b : ℕ) : ℝ) := by exact_mod_cast bt
  have tp' : 0 < (↑(a^b : ℕ) : ℝ) := (Nat.cast_nonneg b).trans_lt gt
  have e : log (↑(a^b : ℕ) : ℝ) = (b:ℝ) * log a := by rw [Nat.cast_pow, log_pow]
  have enough (c t : ℝ) (ht : 0 < t) (h : c / (t * log a) < b) :
      c ≤ exp (t * log (↑(a^b : ℕ) : ℝ)) := by
    rw [e, mul_left_comm]
    exact ((div_lt_iff₀ (mul_pos ht lp)).mp h).le.trans
      (by linarith [add_one_le_exp ((b:ℝ) * (t * log a))])
  refine ⟨b, ha, by omega, hs, hu, hv, by omega, ?_, h.2.1.1.le.trans gt.le,
    enough _ _ tp h.1.1.1, enough _ _ sp h.1.1.2, enough _ _ sp h.1.2⟩
  have r := (div_lt_iff₀ (by positivity : 0 < 8*v)).mp (h.2.1.2.trans gt)
  have small : 1 / (↑(a^b : ℕ) : ℝ) ≤ 8*v := (div_le_iff₀ tp').mpr (by linarith)
  have unit : 1 / (↑(a^b : ℕ) : ℝ) ≤ 1 :=
    (div_le_iff₀ tp').mpr (by linarith [h.2.2])
  rw [sq]
  exact (mul_le_of_le_one_left (by positivity) unit).trans small

#print axioms rate_gt
#print axioms choose
end Smoothing
