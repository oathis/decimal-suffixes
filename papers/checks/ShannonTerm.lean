import CylinderSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normalized Shannon entropy on real cylinder probabilities

The logarithm alone is discontinuous at zero. For the product we use
the affine upper bound -p log p ≤ δ - p log δ for every δ > 0.
This also handles cylinders with probability exactly zero.
-/

open CylinderSpace Filter
open scoped Topology

noncomputable section
namespace ShannonTerm

def term (a : ℕ) (p : Prob) : ℝ := -(p.val * Real.log p.val) / Real.log a

theorem log_base_pos {a : ℕ} (ha : 2 ≤ a) : 0 < Real.log a :=
  Real.log_pos (Nat.one_lt_cast.mpr ha)

theorem term_zero (a : ℕ) (p : Prob) (hp : p.val = 0) : term a p = 0 := by
  simp [term, hp]

theorem term_one (a : ℕ) (p : Prob) (hp : p.val = 1) : term a p = 0 := by
  simp [term, hp]

private theorem numerator_ge (p : Prob) : 0 ≤ -(p.val * Real.log p.val) :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos p.property.1
    (Real.log_nonpos p.property.1 p.property.2))

theorem term_ge {a : ℕ} (ha : 2 ≤ a) (p : Prob) : 0 ≤ term a p :=
  div_nonneg (numerator_ge p) (log_base_pos ha).le

/-- For p > 0, multiply log(δ/p) ≤ δ/p by p and rearrange. -/
theorem affine_bound (p : Prob) {δ : ℝ} (hδ : 0 < δ) :
    -(p.val * Real.log p.val) ≤ δ - p.val * Real.log δ := by
  by_cases hp : p.val = 0
  · simpa only [hp, zero_mul, neg_zero, sub_zero] using hδ.le
  · have h := mul_le_mul_of_nonneg_left
      (Real.log_le_self (div_nonneg hδ.le p.property.1)) p.property.1
    rw [Real.log_div hδ.ne' hp, mul_sub, mul_div_cancel₀ δ hp] at h
    rw [le_sub_iff_add_le, neg_add_eq_sub]
    exact h

theorem numerator_continuous :
    Continuous (fun p : Prob => -(p.val * Real.log p.val)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : ContinuousAt (fun q : Prob => q.val) p := continuous_subtypeVal.continuousAt
  by_cases hp : p.val = 0
  · change Tendsto (fun q : Prob => -(q.val * Real.log q.val)) (𝓝 p)
      (𝓝 (-(p.val * Real.log p.val)))
    rw [hp, zero_mul, neg_zero, tendsto_order]
    constructor
    · intro b hb
      exact Eventually.of_forall (fun q => hb.trans_le (numerator_ge q))
    · intro b hb
      obtain ⟨δ, hδ, hδb⟩ := exists_between hb
      have hc : ContinuousAt (fun q : Prob => δ - q.val * Real.log δ) p :=
        continuousAt_const.sub (hv.mul continuousAt_const)
      have hlt : δ - p.val * Real.log δ < b := by
        rwa [hp, zero_mul, sub_zero]
      exact (hc.tendsto.eventually_lt_const hlt).mono
        (fun q hq => lt_of_le_of_lt (affine_bound q hδ) hq)
  · exact (hv.mul ((Real.continuousAt_log hp).comp hv)).neg

theorem term_cont (a : ℕ) : Continuous (term a) :=
  numerator_continuous.div_const (Real.log a)

/-- Keep all cylinder coordinates and constraints of the given model.
Replace its entropy summand by the normalized Shannon summand. -/
def normalize {I R D : Type} (M : CylinderSpace.Model I R D) (a : ℕ) (ha : 2 ≤ a) :
    CylinderSpace.Model I R D :=
  { M with
    term := term a
    term_cont := term_cont a
    term_ge := term_ge ha }

#print axioms affine_bound
#print axioms term_ge
#print axioms numerator_continuous
#print axioms term_cont
#print axioms normalize

end ShannonTerm
