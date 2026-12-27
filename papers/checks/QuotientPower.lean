import CircleQuotient
import PartitionTransport

/-!
# Convolution on the additive quotient

The addition in the output law, the entropy and the invariant dynamics
can all be expressed on AddCircle 1. The canonical digit rate is computed
using the representative in the half-open interval.
-/
open MeasureTheory CircleDigits CircleRefinement CircleJoinings HeavyCells Filter
open scoped Topology
noncomputable section
namespace CircleQuotient
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

theorem wrap_times (a : ℕ) :
    Function.Semiconj wrap (times a) (fun x => a • x) := by
  intro x
  rw [wrap_apply, wrap_apply]
  change ((Int.fract ((a:ℝ) * x.val) : ℝ) : Circle) = a • (x.val : Circle)
  rw [AddCircle.coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul]

theorem unwrap_times (a : ℕ) :
    Function.Semiconj wrap.symm (fun x => a • x) (times a) := by
  intro y
  apply wrap.injective
  rw [wrap.apply_symm_apply, wrap_times, wrap.apply_symm_apply]

theorem wrap_sum (m : ℕ) (x : Fin (m+1) → Point) :
    wrap (addPoints m x) = ∑ i, wrap (x i) := by
  simp only [wrap_apply, addPoints, reduce, AddCircle.coe_fract]
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
    (fun i => (x i).val) Finset.univ

variable (μ : Measure Circle)

theorem preserving : MeasurePreserving wrap (μ.map wrap.symm) μ :=
  ⟨wrap.measurable, wrap.map_map_symm⟩

theorem KS_eq (a : ℕ) :
    Generator.KS (μ.map wrap.symm) (times a) = Generator.KS μ (fun x => a • x) :=
  Generator.KS_transport wrap (preserving μ) (measurable_times _)
    ((continuous_id.nsmul a).measurable) (wrap_times a)

theorem unwrap_ergodic {a : ℕ} (he : Ergodic (fun x => a • x) μ) :
    Ergodic (times a) (μ.map wrap.symm) :=
  ((preserving μ).symm wrap).ergodic_of_ergodic_semiconj he (measurable_times _) (unwrap_times _)

def power (m : ℕ) : Measure Circle :=
  (Measure.pi (fun _ : Fin (m+1) => μ)).map (fun x => ∑ i, x i)

variable [IsProbabilityMeasure μ]

theorem unwrap_probability : IsProbabilityMeasure (μ.map wrap.symm) :=
  ⟨by rw [Measure.map_apply wrap.symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem power_eq (m : ℕ) :
    power μ m = (finitePower (μ.map wrap.symm) m).map wrap := by
  let R := fun (x : Fin (m+1) → Point) i => wrap (x i)
  have hR : MeasurePreserving R (Measure.pi (fun _ : Fin (m+1) => μ.map wrap.symm))
      (Measure.pi (fun _ : Fin (m+1) => μ)) :=
    measurePreserving_pi _ _ (f := fun _ : Fin (m+1) => wrap) (fun _ => preserving μ)
  have hm : Measurable (fun x : Fin (m+1) → Circle => ∑ i, x i) :=
    (continuous_finsetSum _ (fun i _ => continuous_apply i)).measurable
  rw [power, ← hR.map_eq, Measure.map_map hm hR.measurable,
    finitePower, Measure.map_map wrap.measurable (addPoints_meas m)]
  congr 1
  exact funext fun x => (wrap_sum m x).symm

theorem quotient_main {a : ℕ} (ha : 2 ≤ a) (μ : Measure Circle) [IsProbabilityMeasure μ]
    (he : Ergodic (fun x => a • x) μ) (hp : 0 < circleRate ha (μ.map wrap.symm)) :
    Tendsto (fun m => lower (power μ m)) atTop (𝓝 1) := by
  let := unwrap_probability μ
  simp only [power_eq]
  exact main ha _ (unwrap_ergodic μ he) hp

#print axioms wrap_times
#print axioms KS_eq
#print axioms unwrap_ergodic
#print axioms wrap_sum
#print axioms power_eq
#print axioms quotient_main
end CircleQuotient
