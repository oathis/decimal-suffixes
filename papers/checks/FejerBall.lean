import FourierRoot

/-!
# A discrete Fejér small-ball estimate

A real observable on a finite weighted space has small probability on
every interval of radius 1/T under a Gaussian bound on its characteristic
function for frequencies in [-T,T]. Only the integer frequencies
-(T-1), ..., T-1 are used. The kernel is the unnormalised square of the
modulus of a sum of unit phases.
-/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace FejerBall

def C (v : ℝ) : ℝ := 8 * (1 - Real.exp (-v))⁻¹

theorem C_pos {v : ℝ} (hv : 0 < v) : 0 < C v :=
  mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv))))

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, mul_neg, neg_mul]

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  rw [← phase_neg, sub_eq_add_neg]
  unfold phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_re {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ (phase x).re := by
  have bound : ‖phase |x| - 1‖ ≤ 1 :=
    (FourierHit.chord_le |x| (abs_nonneg _)).trans hx
  have h := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr bound
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_phase,
    Complex.normSq_one, map_one, mul_one] at h
  have e : (phase |x|).re = (phase x).re := by
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, phase_neg, Complex.conj_re]
  rw [e] at h
  linarith

def kernel (T : ℕ) (x : ℝ) : ℝ :=
  ‖∑ j ∈ range T, phase (j * x)‖ ^ 2

theorem kernel_nonneg (T : ℕ) (x : ℝ) : 0 ≤ kernel T x :=
  sq_nonneg _

theorem kernel_lower {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : |x| ≤ 1 / (T : ℝ)) :
    ((T : ℝ) / 2) ^ 2 ≤ kernel T x := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  refine (sq_le_sq₀ (div_nonneg ht.le two_pos.le) (norm_nonneg _)).mpr ?_
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ _j ∈ range T, (1 / 2 : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      apply phase_re
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hj' : (j : ℝ) ≤ T := (Nat.cast_lt.mpr (mem_range.mp hj)).le
      exact (mul_le_mul hj' hx (abs_nonneg _) ht.le).trans_eq (mul_div_cancel₀ 1 ht.ne')

/-- The lower triangle includes the diagonal. -/
def half (v : ℝ) (j l : ℕ) : ℝ :=
  if l ≤ j then Real.exp (-v) ^ (j - l) else 0

theorem half_nonneg (v : ℝ) (j l : ℕ) : 0 ≤ half v j l := by
  unfold half
  split
  · exact pow_nonneg (Real.exp_pos _).le _
  · exact le_rfl

theorem half_bound {v : ℝ} (hv : 0 < v) {j l : ℕ} (hj : l ≤ j) :
    Real.exp (-(v * ((j : ℝ) - l) ^ 2)) ≤ half v j l := by
  rw [half, ite_eq_left hj, ← Real.exp_natCast_mul, ← Nat.cast_sub hj, Real.exp_le_exp]
  have hd : ((j - l : ℕ) : ℝ) ≤ ((j - l : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (j - l)
  linarith [mul_le_mul_of_nonneg_left hd hv.le]

theorem pair_bound {v : ℝ} (hv : 0 < v) (j l : ℕ) :
    Real.exp (-(v * ((j : ℝ) - l) ^ 2)) ≤ half v j l + half v l j := by
  rcases le_total l j with h | h
  · exact (half_bound hv h).trans (le_add_of_nonneg_right (half_nonneg _ _ _))
  · rw [sub_sq_comm]
    exact (half_bound hv h).trans (le_add_of_nonneg_left (half_nonneg _ _ _))

theorem row_bound {v : ℝ} (hv : 0 < v) {T j : ℕ} (hj : j ∈ range T) :
    ∑ l ∈ range T, half v j l ≤ (1 - Real.exp (-v))⁻¹ := by
  have hs : (range T).filter (fun l => l ≤ j) = range (j + 1) := by
    have := mem_range.mp hj
    ext l
    simp only [mem_filter, mem_range]
    omega
  have hsum := sum_range_reflect (fun l => Real.exp (-v) ^ l) (j + 1)
  simp only [Nat.add_sub_cancel] at hsum
  unfold half
  rw [← sum_filter, hs, hsum]
  have he := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  rw [← one_div, le_div_iff₀ he]
  have hpow := pow_nonneg (Real.exp_pos (-v)).le (j + 1)
  rw [← neg_sub (Real.exp (-v)) 1, mul_neg, geom_sum_mul]
  linarith

theorem gaussian_sum {v : ℝ} (hv : 0 < v) (T : ℕ) :
    ∑ j ∈ range T, ∑ l ∈ range T, Real.exp (-(v * ((j : ℝ) - l) ^ 2)) ≤
      2 * (T : ℝ) * (1 - Real.exp (-v))⁻¹ := by
  have h : ∑ j ∈ range T, ∑ l ∈ range T, half v j l ≤
      (T : ℝ) * (1 - Real.exp (-v))⁻¹ := by
    have u := sum_le_sum (s := range T) (fun _ hj => row_bound hv hj)
    rwa [sum_const, card_range, nsmul_eq_mul] at u
  have u := sum_le_sum (s := range T) (fun j _ =>
    sum_le_sum (s := range T) (fun l _ => pair_bound hv j l))
  simp only [sum_add_distrib] at u
  have e : (∑ j ∈ range T, ∑ l ∈ range T, half v l j) =
      ∑ j ∈ range T, ∑ l ∈ range T, half v j l := sum_comm
  rw [e] at u
  linarith

theorem kernel_expand (T : ℕ) (x : ℝ) :
    (kernel T x : ℂ) = ∑ j ∈ range T, ∑ l ∈ range T, phase (((j : ℝ) - l) * x) := by
  rw [kernel, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [sub_mul, phase_sub]

variable {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ)

def char (t : ℝ) : ℂ := ∑ w, (p w : ℂ) * phase (t * D w)

def energy (T : ℕ) (y : ℝ) : ℝ := ∑ w, p w * kernel T (D w - y)

theorem energy_nonneg (hp : ∀ w, 0 ≤ p w) (T : ℕ) (y : ℝ) :
    0 ≤ energy p D T y :=
  sum_nonneg fun w _ => mul_nonneg (hp w) (kernel_nonneg _ _)

theorem energy_expand (T : ℕ) (y : ℝ) :
    (energy p D T y : ℂ) = ∑ j ∈ range T, ∑ l ∈ range T,
      char p D ((j : ℝ) - l) * conj (phase (((j : ℝ) - l) * y)) := by
  simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, kernel_expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [char, sum_mul]
  apply sum_congr rfl
  intro w _
  rw [mul_sub, phase_sub, mul_assoc]

theorem energy_lower (hp : ∀ w, 0 ≤ p w) {T : ℕ} (hT : 0 < T) (y : ℝ) :
    (∑ w with |D w - y| ≤ 1 / (T : ℝ), p w) * ((T : ℝ) / 2) ^ 2 ≤
      energy p D T y := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun w => |D w - y| ≤ 1 / (T : ℝ)) univ)
    (fun w _ _ => mul_nonneg (hp w) (kernel_nonneg T (D w - y))))
  exact sum_le_sum fun w hw =>
    mul_le_mul_of_nonneg_left (kernel_lower hT (mem_filter.mp hw).2) (hp w)

theorem energy_upper (hp : ∀ w, 0 ≤ p w) {T : ℕ} {v : ℝ} (hv : 0 < v)
    (h : ∀ j ∈ range T, ∀ l ∈ range T, ‖char p D ((j : ℝ) - l)‖ ≤
      Real.exp (-(v * ((j : ℝ) - l) ^ 2))) (y : ℝ) :
    energy p D T y ≤ 2 * (T : ℝ) * (1 - Real.exp (-v))⁻¹ := by
  rw [← Complex.norm_of_nonneg (energy_nonneg p D hp T y), energy_expand]
  refine le_trans ?_ (gaussian_sum hv T)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro j hj
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro l hl
  rw [norm_mul, Complex.norm_conj, norm_phase, mul_one]
  exact h j hj l hl

/-- Only the differences of the T integer frequencies need to be controlled. -/
theorem concentration_discrete (hp : ∀ w, 0 ≤ p w) {T : ℕ} (hT : 0 < T)
    {v : ℝ} (hv : 0 < v)
    (h : ∀ j ∈ range T, ∀ l ∈ range T, ‖char p D ((j : ℝ) - l)‖ ≤
      Real.exp (-(v * ((j : ℝ) - l) ^ 2))) (y : ℝ) :
    (∑ w with |D w - y| ≤ 1 / (T : ℝ), p w) ≤ C v / T := by
  have ht : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have b := (energy_lower p D hp hT y).trans (energy_upper p D hp hv h y)
  rw [le_div_iff₀ ht, ← mul_le_mul_iff_left₀ ht, C]
  linarith

theorem concentration_of_bound (hp : ∀ w, 0 ≤ p w) {T : ℕ} (hT : 0 < T)
    {v : ℝ} (hv : 0 < v)
    (h : ∀ t : ℝ, |t| ≤ (T : ℝ) →
      ‖∑ w, (p w : ℂ) * Complex.exp (Complex.I * ↑(t * D w))‖ ≤ Real.exp (-(v * t ^ 2)))
    (y : ℝ) :
    (∑ w with |D w - y| ≤ 1 / (T : ℝ), p w) ≤ C v / T := by
  apply concentration_discrete p D hp hT hv _ y
  intro j hj l hl
  apply h
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (Nat.cast_nonneg l)).trans (Nat.cast_lt.mpr (mem_range.mp hj)).le,
      (sub_le_self _ (Nat.cast_nonneg j)).trans (Nat.cast_lt.mpr (mem_range.mp hl)).le⟩

/-- The probability-measure specialization. The transform bound at zero already
implies that the total mass is at most one. -/
theorem concentration (hp : ∀ w, 0 ≤ p w) (_hs : ∑ w, p w = 1)
    {T : ℕ} (hT : 2 ≤ T) {v : ℝ} (hv : 0 < v)
    (h : ∀ t : ℝ, |t| ≤ (T : ℝ) →
      ‖∑ w, (p w : ℂ) * Complex.exp (Complex.I * ↑(t * D w))‖ ≤ Real.exp (-(v * t ^ 2)))
    (y : ℝ) :
    (∑ w with |D w - y| ≤ 1 / (T : ℝ), p w) ≤ C v / T :=
  concentration_of_bound p D hp (by omega) hv h y

#print axioms C_pos
#print axioms kernel_expand
#print axioms energy_expand
#print axioms energy_lower
#print axioms energy_upper
#print axioms concentration_discrete
#print axioms concentration_of_bound
#print axioms concentration
#print axioms kernel_lower
#print axioms gaussian_sum

end FejerBall
