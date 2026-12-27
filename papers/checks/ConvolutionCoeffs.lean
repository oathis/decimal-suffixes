import FourierBlocks

/-!
# Integer convolution coefficients for the large-sieve input

The sum of k independent blocks of law P has a probability vector
indexed by Fin (k * 10^width). Its transform is the k-th power of the
one-block transform at every phase, including paired phases. Squaring
the modulus gives exactly the powers in SieveFourier. The atom bound and
the estimate for the sampled polynomial are external inputs.
-/
noncomputable section
open Finset
namespace FourierBlocks.Law

variable {k : ℕ} (P : Law)

/-- A positive number of blocks, added without reducing modulo anything. -/
def index (hp : 0 < k) (x : Samples P k) : Fin (k * 10^P.width) :=
  ⟨∑ i, (x i).val, by
    have el : Nonempty (Fin k) := ⟨⟨0, hp⟩⟩
    have h := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin k))
      (fun i _ => (x i).isLt)
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h⟩

def coefficient (hp : 0 < k) (u : Fin (k * 10^P.width)) : ℝ :=
  ∑ x with P.index hp x = u, P.mass x

theorem coefficient_nn (hp : 0 < k) (u : Fin (k * 10^P.width)) :
    0 ≤ P.coefficient hp u :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => P.nn _

theorem coefficient_mass (hp : 0 < k) : ∑ u, P.coefficient hp u = 1 := by
  unfold coefficient
  rw [sum_fiberwise]
  have h := Fintype.prod_sum (fun (_ : Fin k) => P.p)
  simp only [P.total, prod_const_one] at h
  exact h.symm

variable {I : Type} (C : Phases I)

theorem coefficient_power (hp : 0 < k) (j : I) :
    ∑ u, (P.coefficient hp u : ℂ) * C.φ j u.val = (P.transform C j)^k := by
  have lhs : (∑ u, (P.coefficient hp u : ℂ) * C.φ j u.val) =
      ∑ x : Samples P k, (P.mass x : ℂ) * C.φ j (P.index hp x).val := by
    rw [← sum_fiberwise univ (P.index hp)
      (fun x => (P.mass x : ℂ) * C.φ j (P.index hp x).val)]
    apply sum_congr rfl
    intro u _
    rw [coefficient, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  have rhs := Fintype.prod_sum (fun (_ : Fin k) (x : Fin (10^P.width)) =>
    (P.p x : ℂ) * C.φ j x.val)
  rw [prod_const, card_univ, Fintype.card_fin] at rhs
  rw [lhs, transform, rhs]
  apply sum_congr rfl
  intro x _
  simp only [mass, index, Complex.ofReal_prod, C.sum, prod_mul_distrib]

theorem sampled_power (hp : 0 < k) (j : I) :
    ‖∑ u, (P.coefficient hp u : ℂ) * C.φ j u.val‖^2 = ‖P.transform C j‖^(2*k) := by
  rw [coefficient_power, norm_pow, ← pow_mul, Nat.mul_comm k 2]

theorem grid_power (hp : 0 < k) (R : FourierHit.Target) (t : ℕ) :
    ∑ i, (P.coefficient hp i : ℂ) * R.freq t i.val =
      (∑ x, (P.p x : ℂ) * R.freq t x.val)^k := by
  have lhs : (∑ u, (P.coefficient hp u : ℂ) * R.freq t u.val) =
      ∑ x : Samples P k, (P.mass x : ℂ) * R.freq t (P.index hp x).val := by
    rw [← sum_fiberwise univ (P.index hp)
      (fun x => (P.mass x : ℂ) * R.freq t (P.index hp x).val)]
    apply sum_congr rfl
    intro u _
    rw [coefficient, Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  have rhs := Fintype.prod_sum (fun (_ : Fin k) (x : Fin (10^P.width)) =>
    (P.p x : ℂ) * R.freq t x.val)
  rw [prod_const, card_univ, Fintype.card_fin] at rhs
  rw [lhs, rhs]
  apply sum_congr rfl
  intro x _
  simp only [mass, index, Complex.ofReal_prod, FourierHit.Target.freq,
    prod_mul_distrib]
  rw [prod_pow univ t (fun i => R.ζ^(x i).val),
    prod_pow_eq_pow_sum univ (fun i => (x i).val) R.ζ]


theorem grid_sample (hp : 0 < k) (R : FourierHit.Target) (t : ℕ) :
    ‖∑ i, (P.coefficient hp i : ℂ) * R.freq t i.val‖^2 =
      ‖∑ x, (P.p x : ℂ) * R.freq t x.val‖^(2*k) := by
  rw [grid_power, norm_pow, ← pow_mul, Nat.mul_comm k 2]

theorem grid_energy (hp : 0 < k) :
    (∑ i, ‖(P.coefficient hp i : ℂ)‖^2) = ∑ i, P.coefficient hp i ^ 2 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.coefficient_nn hp _)]

theorem grid_match (hp : 0 < k) (R : FourierHit.Target) (t : ℕ)
    (j : I) (link : ∀ x, R.freq t x = C.φ j x) :
    ‖∑ i, (P.coefficient hp i : ℂ) * R.freq t i.val‖^2 = ‖P.transform C j‖^(2*k) := by
  simp only [link]
  exact P.sampled_power C hp j

/-- Use the actual integer convolution in the coefficient input. -/
def sieve {X γ total : ℝ} {r : ℕ} (hp : 0 < k)
    (hw : P.width = FourierProduct.ell X r)
    (hx : 1 ≤ X) (hg : 0 ≤ γ) (inverse : ℝ) (spacing : inverse ≤ 16 * X^r)
    (atom : ∀ i, P.coefficient hp i ≤ Real.exp (-(3/4 * ((P.width : ℝ) * Real.log 10))))
    (sample : total ≤ (inverse + γ * (↑(k * 10^P.width : ℕ) : ℝ)) *
      ∑ i, P.coefficient hp i ^ 2) :
    SieveFourier.Coefficients X γ r k total where
  D := k * 10^P.width
  a := P.coefficient hp
  inverse := inverse
  large := hx
  constant := hg
  spacing := spacing
  degree := by rw [hw]
  nn := P.coefficient_nn hp
  mass := (P.coefficient_mass hp).le
  atom := by rw [← hw]; exact atom
  sieve := sample

#print axioms index
#print axioms coefficient_mass
#print axioms coefficient_power
#print axioms sampled_power
#print axioms grid_power
#print axioms grid_sample
#print axioms grid_energy
#print axioms grid_match
#print axioms sieve
end FourierBlocks.Law
