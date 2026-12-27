import CylinderLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Component laws with a Mathlib probability measure

Indices start at zero, so m refers to the first m+1 inputs. The output
rate is normalized by log a. We use the essential infimum in its defining
form as the liminf for the almost-everywhere filter. We work directly with
the original parameter measure and the output map. No assertions about
measurability of arbitrary subsets of a projected space are needed.

The expectation identity below is the normalized entropy formula for the
input components. Its left side is a nonnegative Lebesgue integral. The
identification of the output essential infimum with lower dimension, the
model for invariant laws and the pointwise joining result are hypotheses.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace CylinderSpace.Model

variable {I R D Θ : Type} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]

/-- In a probability space equality to a finite upper bound in mean
forces equality almost everywhere. Finiteness of the integral follows from the identity. -/
theorem mean_max {f : Θ → ℝ} {c : ℝ} (nn : ∀ θ, 0 ≤ f θ)
    (upper : ∀ᵐ θ ∂μ, f θ ≤ c)
    (mean : (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) = ENNReal.ofReal c) :
    ∀ᵐ θ ∂μ, f θ = c := by
  have cmp : (fun θ => ENNReal.ofReal (f θ)) ≤ᵐ[μ] (fun _ => ENNReal.ofReal c) :=
    upper.mono (fun _ h => ENNReal.ofReal_le_ofReal h)
  have fin : (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) ≠ ∞ := by
    rw [mean]
    exact ENNReal.ofReal_ne_top
  have same := ae_eq_of_ae_le_of_lintegral_le cmp fin aemeasurable_const
    (by rw [mean, lintegral_const, measure_univ, mul_one])
  apply (upper.and same).mono
  intro θ h
  have eq := congrArg ENNReal.toReal h.2
  exact (ENNReal.toReal_ofReal (nn θ)).symm.trans
    (eq.trans (ENNReal.toReal_ofReal ((nn θ).trans h.1)))

variable (M : Model I R D) (upper : M.Ceiling) (code : Θ → M.Raw)

def EntropyMeans : Prop :=
  ∀ m, (∫⁻ θ, ENNReal.ofReal (rate (M.H M.input m (code θ))) ∂μ) = ENNReal.ofReal (M.cap m)

/-- All infinitely many constraints hold on a common set of full measure. -/
theorem eligible_components
    (marginals : ∀ i, ∀ᵐ θ ∂μ, M.marginal i (code θ))
    (means : M.EntropyMeans μ code) :
    ∀ᵐ θ ∂μ, (M.system upper).Eligible (code θ) := by
  have allm := ae_all_iff.mpr marginals
  have full : ∀ m, ∀ᵐ θ ∂μ, rate (M.H M.input m (code θ)) = M.cap m := by
    intro m
    apply mean_max μ _ _ (means m)
    · intro θ
      have nn := M.H_nonneg M.input m (code θ)
      exact (lower_rate nn).mpr (slope_nonneg nn)
    · exact allm.mono (fun θ h => upper m (code θ) (fun i _ => h i))
  exact allm.and (ae_all_iff.mpr full)

def entropyFloor (m : ℕ) : ℝ :=
  (ae μ).liminf (fun θ => M.lawRate (M.outputLaw m (code θ)))

omit [IsProbabilityMeasure μ] in
theorem floor_formula (m : ℕ) :
    M.entropyFloor μ code m =
      sSup {r : ℝ | ∀ᵐ θ ∂μ, r ≤ M.lawRate (M.outputLaw m (code θ))} := by
  rfl

/-- A two-sided numerical bound for each sufficiently late essential
infimum. The threshold comes from the whole compact space, independently
of the component measure. -/
theorem floor_limit (E : M.Estimates upper)
    (mono : ∀ m j, (M.system upper).output m j ≤ (M.system upper).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system upper).output m j) atTop (𝓝 1))
    (marginals : ∀ i, ∀ᵐ θ ∂μ, M.marginal i (code θ))
    (means : M.EntropyMeans μ code) :
    Tendsto (M.entropyFloor μ code) atTop (𝓝 1) := by
  have good := M.eligible_components μ upper code marginals means
  let bounds := fun m => {r : ℝ | ∀ᵐ θ ∂μ, r ≤ M.lawRate (M.outputLaw m (code θ))}
  have atop : ∀ m, ∀ r ∈ bounds m, r ≤ 1 := by
    intro m r hr
    obtain ⟨θ, hθ, ht⟩ := (good.and hr).exists
    let j : (M.system upper).Joining := ⟨code θ, hθ⟩
    exact le_trans ht (ComponentLimit.bound_of_monotone_limit (fun i => mono i j)
      (limit_iff.mpr (pointwise j)) m)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨N, hN⟩ := M.uniform upper E mono pointwise b hb
    apply eventually_atTop.mpr
    refine ⟨N, ?_⟩
    intro m hm
    have mem : b ∈ bounds m := good.mono (fun θ hθ => (hN m hm ⟨code θ, hθ⟩).le)
    rw [M.floor_formula μ code m]
    exact hab.trans_le (le_csSup ⟨1, atop m⟩ mem)
  · intro b hb
    apply Eventually.of_forall
    intro m
    have mem : 0 ∈ bounds m := by
      change ∀ᵐ θ ∂μ, 0 ≤ M.lawRate (M.outputLaw m (code θ))
      apply Eventually.of_forall
      intro θ
      rw [M.outputLaw_rate]
      have nn := M.H_nonneg M.output m (code θ)
      exact (lower_rate nn).mpr (slope_nonneg nn)
    rw [M.floor_formula μ code m]
    exact (csSup_le ⟨0, mem⟩ (atop m)).trans_lt hb

/-- Interface with the paper's external dimension formula. -/
theorem dimension_limit (E : M.Estimates upper)
    (mono : ∀ m j, (M.system upper).output m j ≤ (M.system upper).output (m+1) j)
    (pointwise : ∀ j, Tendsto (fun m => (M.system upper).output m j) atTop (𝓝 1))
    (marginals : ∀ i, ∀ᵐ θ ∂μ, M.marginal i (code θ))
    (means : M.EntropyMeans μ code) (dim : ℕ → ℝ)
    (formula : ∀ m, dim m = M.entropyFloor μ code m) :
    Tendsto dim atTop (𝓝 1) := by
  rw [funext formula]
  exact M.floor_limit μ upper code E mono pointwise marginals means

#print axioms mean_max
#print axioms eligible_components
#print axioms floor_formula
#print axioms floor_limit
#print axioms dimension_limit
end CylinderSpace.Model
