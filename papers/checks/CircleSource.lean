import PredictionEntropy
import PastProjection
import ObtainPrediction
import CircleExtension
import SmoothDimension

/-!
# Constructing the dynamical input from an ergodic circle law

There are no hypotheses on predictors, the natural extension, conditional
entropies, pointwise limits, or finite moments in exists_dynamics.
-/
open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {a : ℕ} (ha : 2 ≤ a)

open Smoothing

variable (ν : Measure Point) [IsProbabilityMeasure ν]
  {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (X : Θ → Point)

def actualDynamics (he : Ergodic T κ) (hX : MeasurePreserving X κ ν)
    (hp : 0 < circleRate ha ν) {m1 m2 : Θ → ℝ} (H : Prediction κ ha T X m1 m2) :
    Dynamics ha (words ha ν) κ where
  word n θ := cell ha n (X θ)
  measurable := circle_meas ha X H.hX
  law := PredictionCost.cell_prob κ ha ν X hX
  m1 j θ := m1 (T^[j] θ)
  m2 j θ := m2 (T^[j] θ)
  hm j := H.meas1.comp (T.measurable.iterate j)
  unit j := (H.hT.iterate j).quasiMeasurePreserving.ae H.unit1
  integrable j := (H.hT.iterate j).integrable_comp_of_integrable
    (Projection.unit_int κ m2 H.meas2 H.unit2)
  M := FullMoments.ofStationaryPast κ ha _ _ _ T H.hT X H.hX H.equiv m1 m2 H.limit1 H.limit2
  τ := T
  erg := he
  digit θ := ((cell ha 1 (X θ)).val : ℝ)
  recursion := by
    refine Eventually.of_forall (fun θ => ?_)
    change (X (T θ)).val = (a:ℝ) * (X θ).val - ((cell ha 1 (X θ)).val:ℝ)
    rw [H.equiv]
    have e := circle_digits ha 1 (X θ)
    rw [pow_one, Function.iterate_one] at e
    linarith only [e]
  hV := H.v_meas
  nn := H.nn
  orbit _ := Eventually.of_forall fun _ => rfl
  first := H.first
  next := H.next _
  past := PredictionCost.nonexact κ ha ν X hX H hp

theorem exists_dynamics (he : Ergodic (times a) ν) (hp : 0 < circleRate ha ν) :
    ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_i : IsProbabilityMeasure μ),
      Nonempty (Dynamics ha (words ha ν) μ) := by
  obtain ⟨Ω,m,μ,i,U,Z,hu,hz,eq⟩ := CircleExtension.exists_extension ν he
  obtain ⟨_,_,H⟩ := prediction_exists μ ha U hu Z hz.measurable eq
  exact ⟨Ω,m,μ,i,⟨actualDynamics ha ν μ U Z hu hz hp H⟩⟩

theorem circle_smoothing (he : Ergodic (times a) ν) (hp : 0 < circleRate ha ν)
    (s : ℝ) (hs : 0 < s) (hu : s < 1) :
    ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha (words ha ν) s v k := by
  obtain ⟨Ω,m,μ,i,⟨A⟩⟩ := exists_dynamics ha ν he hp
  exact A.smoothing s hs hu

#print axioms actualDynamics
#print axioms exists_dynamics
#print axioms circle_smoothing
end HeavyCells
