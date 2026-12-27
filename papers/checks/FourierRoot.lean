import FourierHit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Canonical Fourier targets

The primitive root is the exponential with positive angular step.
Exact order follows from positivity of sine at half the reduced angle.
-/

open Real
noncomputable section
namespace FourierHit

def step (q : ℕ) : ℝ := 2 * π / (q : ℝ)

def root (q : ℕ) : ℂ := Complex.exp (Complex.I * (step q : ℂ))

variable {q : ℕ} (hq : 0 < q)

theorem root_unit (q : ℕ) : ‖root q‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem root_pow (q n : ℕ) :
    root q ^ n = Complex.exp (Complex.I * (((n : ℝ) * step q : ℝ) : ℂ)) := by
  rw [root, ← Complex.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_left_comm]

include hq in
theorem step_pos : 0 < step q :=
  div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr hq)

include hq in
theorem step_period : (q : ℝ) * step q = 2 * π :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hq).ne'

include hq in
theorem root_period : root q ^ q = 1 := by
  rw [root_pow, step_period hq, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm,
    Complex.exp_two_pi_mul_I]

include hq in
theorem root_order (n : ℕ) : root q ^ n = 1 ↔ q ∣ n := by
  have reduce : root q ^ n = root q ^ (n % q) := by
    calc
      _ = root q ^ (n % q + q * (n / q)) := congrArg (root q ^ ·) (Nat.mod_add_div n q).symm
      _ = _ := by rw [pow_add, pow_mul, root_period hq, one_pow, mul_one]
  rw [reduce, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hn
    have hr : 0 < ((n % q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hs := step_pos hq
    have hl : ((n % q : ℕ) : ℝ) * step q < 2 * π :=
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.mod_lt n hq)) hs).trans_eq (step_period hq)
    have ht := Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hr hs) two_pos)
      (by linarith)
    have hp : 0 < ‖root q ^ (n % q) - 1‖ := by
      rw [root_pow, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
      exact abs_pos.mpr (mul_pos two_pos ht).ne'
    exact (norm_pos_iff.mp hp) (sub_eq_zero.mpr h)
  · intro h
    rw [h, pow_zero]

theorem root_near (q : ℕ) : ‖root q - 1‖ ≤ 4 * π / (q : ℝ) := by
  have h0 : 0 ≤ step q :=
    div_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (Nat.cast_nonneg _)
  rw [show 4 * π / (q : ℝ) = 2 * step q by unfold step; ring]
  by_cases h : step q ≤ 1
  · have he : ‖Complex.I * (step q : ℂ)‖ = step q := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0]
    have hu := Complex.norm_exp_sub_one_le (he.le.trans h)
    rw [he] at hu
    exact hu
  · refine (norm_sub_le _ _).trans ?_
    rw [root_unit, norm_one]
    linarith

def Target.canonical (q : ℕ) (positive : 0 < q) (T : Finset ℕ) (hne : T.Nonempty)
    (hT : ∀ t ∈ T, t < q) : Target :=
  ⟨q, positive, root q, root_order positive, root_unit q, T, hne, hT⟩

theorem Target.canonical_near (q : ℕ) (positive : 0 < q) (T : Finset ℕ) (hne : T.Nonempty)
    (hT : ∀ t ∈ T, t < q) :
    ‖(canonical q positive T hne hT).ζ - 1‖ ≤ 4 * π / (q : ℝ) :=
  root_near q

#print axioms root_order
#print axioms root_unit
#print axioms root_near
#print axioms Target.canonical
#print axioms Target.canonical_near

private theorem unit_pow_le (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show z ^ n * z - 1 = (z ^ n - 1) * z + (z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, mul_one, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

/-- Subdivide into short arcs and sum the exponential's quadratic error. -/
theorem chord_le (x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp (Complex.I * x) - 1‖ ≤ x := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max x (x ^ 2 / ε))
  have hn1 := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : 0 < (n : ℝ) := hx.trans_lt hn1
  let y := x / n
  let z := Complex.I * (y : ℂ)
  have hy : (n : ℝ) * y = x := mul_div_cancel₀ x hn0.ne'
  have hz : ‖z‖ = y := by
    rw [show z = Complex.I * (y : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx hn0.le)]
  have small : ‖z‖ ≤ 1 := hz.le.trans ((div_le_iff₀ hn0).mpr (by rw [one_mul]; exact hn1.le))
  have err := (norm_sub_norm_le (Complex.exp z - 1) z).trans
    (Complex.norm_exp_sub_one_sub_id_le small)
  rw [hz] at err
  have eq : Complex.exp (Complex.I * x) = Complex.exp z ^ n := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    change Complex.I * (x : ℂ) = (n : ℂ) * (Complex.I * (y : ℂ))
    rw [mul_left_comm (n : ℂ), ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hy]
  rw [eq]
  have er : (n : ℝ) * y ^ 2 < ε := by
    rw [← mul_lt_mul_iff_right₀ hn0, ← mul_assoc, ← sq, ← mul_pow, hy]
    exact (div_lt_iff₀ hε).mp hn2
  calc
    _ ≤ (n : ℝ) * ‖Complex.exp z - 1‖ := unit_pow_le _ (Complex.norm_exp_I_mul_ofReal y) n
    _ ≤ (n : ℝ) * (y + y ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hn0.le
    _ < x + ε := by rw [mul_add, hy]; exact add_lt_add_right er _

theorem root_near_sharp (q : ℕ) : ‖root q - 1‖ ≤ 2 * π / (q : ℝ) :=
  chord_le (step q) (div_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (Nat.cast_nonneg _))

theorem Target.canonical_near_sharp (q : ℕ) (positive : 0 < q) (T : Finset ℕ)
    (hne : T.Nonempty) (hT : ∀ t ∈ T, t < q) :
    ‖(canonical q positive T hne hT).ζ - 1‖ ≤ 2 * π / (q : ℝ) :=
  root_near_sharp q

theorem root_freq {p t u : ℕ} (hq : 0 < q) (hp : 0 < p) (e : t * p = u * q) (j : ℕ) :
    (root q ^ j) ^ t = (root p ^ j) ^ u := by
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have he : (t : ℝ) * p = (u : ℝ) * q := by exact_mod_cast e
  have h : (t : ℝ) * step q = (u : ℝ) * step p := by
    rw [step, step, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hq0.ne' hp0.ne']
    rw [mul_right_comm (t : ℝ), mul_right_comm (u : ℝ), he]
  rw [← pow_mul, ← pow_mul, root_pow, root_pow, Nat.cast_mul, Nat.cast_mul,
    mul_assoc, mul_assoc (j : ℝ) (u : ℝ), h]

theorem Target.canonical_freq {p t u : ℕ} (hq : 0 < q) (hp : 0 < p)
    {T : Finset ℕ} (hne : T.Nonempty) (hT : ∀ r ∈ T, r < q)
    (e : t * p = u * q) (j : ℕ) :
    (canonical q hq T hne hT).freq t j = (root p ^ j) ^ u :=
  root_freq hq hp e j

#print axioms Target.canonical_near_sharp
#print axioms Target.canonical_freq

end FourierHit
