import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Fourier discrepancy for single and paired residue targets

A target comprises a cyclic modulus q, a complex unit of order q and a
nonempty set of representatives. We prove orthogonality from a geometric
sum, expand the normalized indicator, and bound each expansion coefficient
by one. The two-target inequality keeps the two nonzero frequencies as
a pair. The mixed spectrum is thus a sum of norms of products of
characters evaluated at the same integer. No independence or Chinese
remainder assumption about the sample law is needed.
-/

noncomputable section
open Finset
namespace FourierHit

structure Target where
  q : ℕ
  positive : 0 < q
  ζ : ℂ
  order : ∀ n : ℕ, ζ^n = 1 ↔ q ∣ n
  unit : ‖ζ‖ = 1
  T : Finset ℕ
  nonempty : T.Nonempty
  residues : ∀ t ∈ T, t < q

namespace Target
variable (R : Target)

def b : ℝ := R.q / (R.T.card : ℝ)

def flag (x : ℕ) := decide (x % R.q ∈ R.T)

def hit (x : ℕ) : ℝ := if R.flag x then R.b else 0

def freq (k x : ℕ) : ℂ := (R.ζ ^ x) ^ k

def modes := (range R.q).erase 0

def coeff (k : ℕ) : ℂ :=
  (∑ t ∈ R.T, R.freq k (R.q - t)) / (R.T.card : ℂ)

theorem b_pos : 0 < R.b :=
  div_pos (Nat.cast_pos.mpr R.positive) (Nat.cast_pos.mpr (card_pos.mpr R.nonempty))

theorem card_ne : (R.T.card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_pos.mpr R.nonempty).ne'

theorem norm_freq (k x : ℕ) : ‖R.freq k x‖ = 1 := by
  rw [freq, norm_pow, norm_pow, R.unit, one_pow, one_pow]

theorem norm_coeff (k : ℕ) : ‖R.coeff k‖ ≤ 1 := by
  have h := norm_sum_le R.T (fun t => R.freq k (R.q-t))
  simp only [norm_freq, sum_const, nsmul_eq_mul, mul_one] at h
  rw [coeff, norm_div]
  have eq : ‖(R.T.card : ℂ)‖ = (R.T.card : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [eq, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr R.nonempty)), one_mul]
  exact h

theorem orthogonal (x : ℕ) :
    ∑ k ∈ range R.q, R.freq k x = if R.q ∣ x then (R.q : ℂ) else 0 := by
  unfold freq
  split
  next h =>
    rw [(R.order x).mpr h]
    simp
  next h =>
    have hn : R.ζ^x ≠ 1 := mt (R.order x).mp h
    rw [geom_sum_eq hn, ← pow_mul, (R.order (x*R.q)).mpr (dvd_mul_left _ _),
      sub_self, zero_div]

theorem residue (x t : ℕ) (ht : t < R.q) :
    R.q ∣ x + (R.q - t) ↔ x % R.q = t := by
  rw [← Nat.add_sub_assoc ht.le, ← Nat.modEq_iff_dvd' (show t ≤ x + R.q by omega)]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt ht, Nat.add_mod_right, eq_comm]

theorem character_sum (x t : ℕ) (ht : t < R.q) :
    ∑ k ∈ range R.q, R.freq k (R.q-t) * R.freq k x =
    if x % R.q = t then (R.q : ℂ) else 0 := by
  have h : ∀ k, R.freq k (R.q-t) * R.freq k x = R.freq k (x + (R.q-t)) := by
    intro k
    rw [freq, freq, freq, pow_add, mul_pow, mul_comm]
  simp only [h, orthogonal, R.residue x t ht]

theorem inversion (x : ℕ) :
    ∑ k ∈ range R.q, R.coeff k * R.freq k x = (R.hit x : ℂ) := by
  have factor (k : ℕ) : R.coeff k * R.freq k x =
      (∑ t ∈ R.T, R.freq k (R.q-t) * R.freq k x) * (R.T.card : ℂ)⁻¹ := by
    rw [coeff, div_eq_mul_inv, ← sum_mul]
    ring
  simp only [factor]
  rw [← sum_mul, sum_comm]
  have collect : (∑ t ∈ R.T, ∑ k ∈ range R.q, R.freq k (R.q-t) * R.freq k x) =
      ∑ t ∈ R.T, if x % R.q = t then (R.q : ℂ) else 0 :=
    sum_congr rfl (fun t ht => R.character_sum x t (R.residues _ ht))
  rw [collect, sum_ite_eq]
  by_cases hitx : x % R.q ∈ R.T <;> simp [hitx, hit, flag, b, div_eq_mul_inv]

theorem zero : R.coeff 0 = 1 := by
  simp only [coeff, freq, pow_zero, sum_const, nsmul_eq_mul, mul_one, div_self R.card_ne]

theorem centered (x : ℕ) :
    ((R.hit x : ℂ) - 1) = ∑ k ∈ R.modes, R.coeff k * R.freq k x := by
  have h := sum_erase_add (range R.q) (fun k => R.coeff k * R.freq k x)
    (mem_range.mpr R.positive)
  rw [R.inversion, R.zero, one_mul, show R.freq 0 x = 1 by rw [freq, pow_zero]] at h
  exact sub_eq_of_eq_add h.symm

end Target

variable {α : Type} (s : Finset α) (w : α → ℝ)

def avg (f : α → ℂ) := ∑ i ∈ s, (w i : ℂ) * f i

theorem avg_sum (S : Finset ℕ) (f : ℕ → α → ℂ) :
    avg s w (fun i => ∑ j ∈ S, f j i) = ∑ j ∈ S, avg s w (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_scale (c : ℂ) (f : α → ℂ) :
    avg s w (fun i => c * f i) = c * avg s w f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem avg_real (f : α → ℝ) :
    ‖avg s w (fun i => (f i : ℂ) - 1)‖ =
      |(∑ i ∈ s, w i * f i) - ∑ i ∈ s, w i| := by
  have eq : avg s w (fun i => (f i : ℂ) - 1) =
      (((∑ i ∈ s, w i * f i) - ∑ i ∈ s, w i : ℝ) : ℂ) := by
    simp only [avg, mul_sub, mul_one, sum_sub_distrib, Complex.ofReal_sub,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [eq, Complex.norm_real, Real.norm_eq_abs]

variable (U : α → ℕ) (R S : Target)

/-- Sum of the absolute values of the weighted nonconstant Fourier modes. -/
def spectrum : ℝ :=
  ∑ k ∈ R.modes, ‖avg s w (fun i => R.freq k (U i))‖

/-- Only the genuinely mixed terms are included. The single-target
frequencies are accounted for separately. -/
def mixed : ℝ :=
  ∑ k ∈ R.modes, ∑ l ∈ S.modes,
    ‖avg s w (fun i => R.freq k (U i) * S.freq l (U i))‖

theorem single_norm :
    ‖avg s w (fun i => (R.hit (U i) : ℂ) - 1)‖ ≤ spectrum s w U R := by
  simp only [R.centered]
  rw [avg_sum s w R.modes (fun k i => R.coeff k * R.freq k (U i))]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro k _
  rw [avg_scale, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (R.norm_coeff k)

/-- Relative discrepancy for one nonempty target, in unnormalized mass. -/
theorem single :
    |(∑ i ∈ s, w i * R.hit (U i)) - ∑ i ∈ s, w i| ≤ spectrum s w U R := by
  rw [← avg_real s w (fun i => R.hit (U i))]
  exact single_norm s w U R

theorem both_norm :
    ‖avg s w (fun i => ((R.hit (U i) : ℂ) - 1) * ((S.hit (U i) : ℂ) - 1))‖ ≤
      mixed s w U R S := by
  let f := fun k l i => (R.coeff k * S.coeff l) * (R.freq k (U i) * S.freq l (U i))
  have eq (i : α) :
      ((R.hit (U i) : ℂ) - 1) * ((S.hit (U i) : ℂ) - 1) =
        ∑ k ∈ R.modes, ∑ l ∈ S.modes, f k l i := by
    rw [R.centered, S.centered, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    unfold f
    ring
  simp only [eq]
  rw [avg_sum s w R.modes (fun k i => ∑ l ∈ S.modes, f k l i)]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro k _
  rw [avg_sum s w S.modes (f k)]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro l _
  unfold f
  rw [avg_scale, norm_mul, norm_mul]
  have h := mul_le_of_le_one_right (norm_nonneg (R.coeff k)) (S.norm_coeff l)
  exact mul_le_of_le_one_left (norm_nonneg _) (h.trans (R.norm_coeff k))

/-- Pair estimate with two separate one-dimensional spectra and one mixed
spectrum. The two residue observations use the very same integer U i. -/
theorem pair :
    |(∑ i ∈ s, w i * (R.hit (U i) * S.hit (U i))) - ∑ i ∈ s, w i| ≤
      spectrum s w U R + spectrum s w U S + mixed s w U R S := by
  rw [← avg_real s w (fun i => R.hit (U i) * S.hit (U i))]
  let y := fun i => (R.hit (U i) : ℂ) - 1
  let z := fun i => (S.hit (U i) : ℂ) - 1
  have eq : avg s w (fun i => ((R.hit (U i) * S.hit (U i) : ℝ) : ℂ) - 1) =
      avg s w y + avg s w z + avg s w (fun i => y i * z i) := by
    unfold avg
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold y z
    simp only [Complex.ofReal_mul]
    ring
  rw [eq]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans
    (add_le_add (single_norm s w U R) (single_norm s w U S))) (both_norm s w U R S)

#print axioms Target.orthogonal
#print axioms Target.inversion
#print axioms Target.norm_coeff
#print axioms single
#print axioms both_norm
#print axioms pair
end FourierHit
