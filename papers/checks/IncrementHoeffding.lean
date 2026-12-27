import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite centered form of Hoeffding's lemma via a differential barrier. -/

noncomputable section
namespace Increment
open Filter Asymptotics Finset

private theorem exp_deriv (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (IsBigO.of_bound ‖Real.exp x‖ ?_).trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  change ‖Real.exp (x+z) - Real.exp x - z * Real.exp x‖ ≤ ‖Real.exp x‖ * ‖z^2‖
  rw [show Real.exp (x+z) - Real.exp x - z * Real.exp x =
      Real.exp x * (Real.exp z - 1 - z) by rw [Real.exp_add]; ring, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (Real.norm_exp_sub_one_sub_id_le hz.le) (norm_nonneg _)

variable {X : Type} [Fintype X]

private def atom (p z K x : ℝ) := p * Real.exp (z*x - K/2*(x*x))

private theorem atomDer (p z K x : ℝ) :
    HasDerivAt (atom p z K) (atom p z K x * (z - K*x)) x := by
  have a : HasDerivAt (fun u : ℝ => z*u - K/2*(u*u)) (z - K*x) x := by
    convert ((hasDerivAt_id' x).const_mul z).sub
      (((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).const_mul (K/2)) using 1
    ring
  convert ((exp_deriv _).comp x a).const_mul p using 1
  all_goals first | rfl | (unfold atom; ring)

private theorem atomDer2 (p z K x : ℝ) :
    HasDerivAt (fun u => atom p z K u * (z - K*u))
      (atom p z K x * ((z - K*x)^2 - K)) x := by
  convert (atomDer p z K x).fun_mul
    ((hasDerivAt_const x z).sub ((hasDerivAt_id' x).const_mul K)) using 1
  simp only [Pi.sub_apply]
  ring

private def F (p z : X → ℝ) (K x : ℝ) := ∑ i, atom (p i) (z i) K x
private def G (p z : X → ℝ) (K x : ℝ) := ∑ i, atom (p i) (z i) K x * (z i - K*x)
private def J (p z : X → ℝ) (K x : ℝ) := ∑ i, atom (p i) (z i) K x * ((z i - K*x)^2 - K)

private theorem fDer (p z : X → ℝ) (K x : ℝ) :
    HasDerivAt (F p z K) (G p z K x) x :=
  HasDerivAt.fun_sum fun i _ => atomDer (p i) (z i) K x

private theorem gDer (p z : X → ℝ) (K x : ℝ) :
    HasDerivAt (G p z K) (J p z K x) x :=
  HasDerivAt.fun_sum fun i _ => atomDer2 (p i) (z i) K x

private theorem curvature (p z : X → ℝ) (nn : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (d : ℝ) (width : ∀ i j, |z i - z j| ≤ d)
    (K : ℝ) (hK : d^2/4 < K) (x : ℝ) (hg : G p z K x = 0) :
    J p z K x < 0 := by
  have hp : ∃ i, 0 < p i := by
    by_contra! hn
    have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => hn i
    rw [mass] at this
    exact one_pos.not_ge this
  obtain ⟨a,ha⟩ := hp
  have ha0 : ∀ i, 0 ≤ atom (p i) (z i) K x := fun i =>
    mul_nonneg (nn i) (Real.exp_pos _).le
  have hf : 0 < F p z K x :=
    sum_pos' (fun i _ => ha0 i) ⟨a, mem_univ a, mul_pos ha (Real.exp_pos _)⟩
  obtain ⟨b,_,hb⟩ := exists_min_image univ z ⟨a,mem_univ a⟩
  let m := z b + d/2 - K*x
  have bnd (i : X) : (z i - K*x)^2 - K ≤ d^2/4-K + 2*m*(z i-K*x) := by
    have h1 := sub_nonneg.mpr (hb i (mem_univ i))
    have h2 := sub_nonneg.mpr ((abs_le.mp (width i b)).2)
    have h3 : ((z i - K*x) - m)^2 ≤ d^2/4 := by
      dsimp [m]
      nlinarith only [mul_nonneg h1 h2]
    nlinarith only [h3, sq_nonneg m]
  calc
    J p z K x ≤ ∑ i, ((d^2/4-K) * atom (p i) (z i) K x +
        2*m * (atom (p i) (z i) K x * (z i-K*x))) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (bnd i) (ha0 i)).trans_eq (by ring)
    _ = (d^2/4-K)*F p z K x + 2*m*G p z K x := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    _ < 0 := by
      rw [hg, mul_zero, add_zero]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hK) hf

private theorem barrier (p z : X → ℝ) (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (center : ∑ i, p i * z i = 0) (d : ℝ) (width : ∀ i j, |z i - z j| ≤ d)
    (K : ℝ) (hK : d^2/4 < K) :
    ∑ i, p i * Real.exp (z i) ≤ Real.exp (K/2) := by
  have g0 : G p z K 0 ≤ 0 := by simp [G, atom, center]
  have f0 : F p z K 0 ≤ 1 := by simp [F, atom, mass]
  have gneg : ∀ x ∈ Set.Icc (0:ℝ) 1, G p z K x ≤ 0 := fun _ hx =>
    image_le_of_deriv_right_lt_deriv_boundary
      (f := G p z K) (f' := J p z K) (B := fun _ => 0) (B' := fun _ => 0)
      (fun x _ => (gDer p z K x).continuousAt.continuousWithinAt)
      (fun x _ => (gDer p z K x).hasDerivWithinAt) g0
      (fun x => hasDerivAt_const x 0)
      (fun x _ hg => curvature p z nn mass d width K hK x hg) hx
  have f1 : F p z K 1 ≤ 1 :=
    image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
      (f := F p z K) (f' := G p z K) (B := fun _ => 1) (B' := fun _ => 0)
      (fun x _ => (fDer p z K x).continuousAt.continuousWithinAt)
      (fun x _ => (fDer p z K x).hasDerivWithinAt) f0 continuousOn_const
      (fun x _ => (hasDerivAt_const x 1).hasDerivWithinAt)
      (fun x hx => gneg x ⟨hx.1,hx.2.le⟩) (x := 1) ⟨zero_le_one,le_rfl⟩
  have he : (∑ i, p i * Real.exp (z i)) / Real.exp (K/2) = F p z K 1 := by
    simp only [F, atom, mul_one, Real.exp_sub, div_eq_mul_inv, sum_mul, mul_assoc]
  rw [← he, div_le_iff₀ (Real.exp_pos _), one_mul] at f1
  exact f1

/-- Finite Hoeffding lemma. The variables are already scaled by the Laplace parameter. -/
theorem hoeffding (p z : X → ℝ) (nn : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (center : ∑ i, p i * z i = 0) (d : ℝ) (width : ∀ i j, |z i - z j| ≤ d) :
    ∑ i, p i * Real.exp (z i) ≤ Real.exp (d^2/8) := by
  by_contra! bad
  have hp := (Real.exp_pos _).trans bad
  have hl := (Real.lt_log_iff_exp_lt hp).mpr bad
  obtain ⟨u,hu,hv⟩ := exists_between hl
  have h := barrier p z nn mass center d width (2*u) (by linarith only [hu])
  have := (Real.log_le_iff_le_exp hp).mpr h
  linarith only [hv, this]

end Increment
#print axioms Increment.hoeffding
