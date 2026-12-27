import PowerStationary
import HeavyLimit

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real Smoothing
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! Each convolution power is defined without assuming a measure on a countable
product. A cyclic extension is used only for the pointwise carry identities. -/

variable {a : ℕ} (ha : 2 ≤ a) (ν : Measure Point) [IsProbabilityMeasure ν]

def finitePower (ν : Measure Point) (m : ℕ) : Measure Point :=
  (Measure.pi (fun _ : Fin (m+1) => ν)).map (addPoints m)

instance finite_probability (m : ℕ) : IsProbabilityMeasure (finitePower ν m) :=
  ⟨by rw [finitePower, Measure.map_apply (addPoints_meas m) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem power_eq_finite (η : Measure Inputs) (prod : ProductLaw ν η) (m : ℕ) :
    powerLaw η m = finitePower ν m := power_product ν η prod m

def cyclic {m : ℕ} (x : Fin (m+1) → Point) : Inputs :=
  fun i => x ⟨i % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem first_cyclic {m : ℕ} (x : Fin (m+1) → Point) : first m (cyclic x) = x := by
  funext i
  change x _ = x _
  apply congrArg x
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem sum_cyclic {m : ℕ} (x : Fin (m+1) → Point) :
    sumAt m (cyclic x) = addPoints m x := by
  rw [sumAt_factor, Function.comp_apply, first_cyclic]

theorem finite_stationary (inv : MeasurePreserving (times a) ν ν) (m : ℕ) :
    MeasurePreserving (times a) (finitePower ν m) (finitePower ν m) := by
  let f := fun (x : Fin (m+1) → Point) i => times a (x i)
  let μ := Measure.pi (fun _ : Fin (m+1) => ν)
  have e : MeasurePreserving f μ μ :=
    measurePreserving_pi _ _ (f := fun _ : Fin (m+1) => times a) (fun _ => inv)
  have eq : times a ∘ addPoints m = addPoints m ∘ f := by
    funext x
    change times a (addPoints m x) = addPoints m (f x)
    rw [← sum_cyclic, ← sum_cyclic, ← transform_sum]
    rfl
  refine ⟨measurable_times _, ?_⟩
  change (μ.map (addPoints m)).map (times a) = μ.map (addPoints m)
  rw [Measure.map_map (measurable_times _) (addPoints_meas _), eq,
    ← Measure.map_map (addPoints_meas _) e.measurable, e.map_eq]

#print axioms finite_probability
#print axioms power_eq_finite
#print axioms finite_stationary


abbrev tuples (ν : Measure Point) (m : ℕ) := Measure.pi (fun _ : Fin (m+1) => ν)

def readCells (m n : ℕ) (x : Fin (m+1) → Point) : Block a m n := fun i => cell ha n (x i)

theorem carry_finite (m n : ℕ) (x : Fin (m+1) → Point) :
    (∑ i, (readCells ha m n x i).val) ∈
      CarryCells.candidates (m+1) (a^n) (cell ha n (addPoints m x)).val := by
  have eq : circleBlock ha m n (cyclic x) = readCells ha m n x := by
    change readCells ha m n (first m (cyclic x)) = _
    rw [first_cyclic]
  have h := carry ha m n (cyclic x)
  rwa [eq, sum_cyclic] at h

variable (m n : ℕ) (R : Tree (Fin (a^n)) a n)
  (hp : ∀ x, R.p x = ν.real {z | cell ha n z = x}) (G : Finset (Fin (a^n)))

include hp in
theorem tuple_mass (F : Finset (Block a m n)) :
    (tuples ν m).real {x | readCells ha m n x ∈ F} = ∑ w ∈ F, R.joint w := by
  have hr : Measurable (readCells ha m n) :=
    Measurable.of_eval (fun i => (meas_cell ha n).comp (measurable_id.eval (a := i)))
  rw [preimage_mass _ _ hr]
  apply sum_congr rfl
  intro w _
  let S := fun i => {z | cell ha n z = w i}
  have eq : {x | readCells ha m n x = w} = Set.univ.pi S := by
    ext x
    exact funext_iff.trans (Set.mem_univ_pi (f := x) (t := S)).symm
  rw [eq, Measure.real_def, tuples, Measure.pi_pi, ENNReal.toReal_prod, Tree.joint]
  exact prod_congr rfl fun i _ => (hp _).symm

include hp in
theorem tuple_reject :
    (tuples ν m).real {x | ¬ ∀ i, readCells ha m n x i ∈ G} ≤
      (↑(m+1 : ℕ) : ℝ) * (1 - ∑ j ∈ G, R.p j) := by
  let A := {z | cell ha n z ∈ G}
  have hA : MeasurableSet A := G.measurableSet.preimage (meas_cell ha n)
  have r : ν.real Aᶜ = 1 - ∑ j ∈ G, R.p j := by
    rw [compl_mass _ A hA]
    unfold A
    rw [preimage_mass _ _ (meas_cell ha n)]
    simp only [hp]
  conv_rhs => rw [← Fintype.card_fin (m+1), ← card_univ]
  refine cover _ _ _ (fun i : Fin (m+1) => {x | x i ∈ Aᶜ}) _ ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact ⟨i,mem_univ _,hi⟩
  · intro i _
    have hi : Measurable (Function.eval i : (Fin (m+1) → Point) → Point) := measurable_id.eval
    have he : (tuples ν m).map (Function.eval i) = ν := by
      simp [tuples, Measure.pi_map_eval]
    have e := congrArg (fun μ : Measure Point => μ.real Aᶜ) he
    rw [r, Measure.real_def, Measure.map_apply hi hA.compl] at e
    exact e.le

#print axioms carry_finite
#print axioms tuple_mass
#print axioms tuple_reject
end HeavyCells
