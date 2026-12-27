import HeavyGeometry
import CircleTails

/-!
# Recurrence of heavy cells for a stationary circle law

Shifting a base-a cell loses j leading digits but cannot reduce its
probability. An arbitrarily small slack in the exponent absorbs each
fixed shift. A finite range of lengths then detects recurrent heavy
cells with arbitrarily small exceptional mass, uniformly in the shift.
-/

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells

variable {a : ℕ} (ha : 2 ≤ a) (σ : Measure Point) [IsProbabilityMeasure σ]

def often (r : ℝ) : Set Point :=
  {x | ∀ b : ℕ, ∃ n ≥ b, x ∈ event ha σ r n}

omit [IsProbabilityMeasure σ] in
theorem event_meas (r : ℝ) (n : ℕ) : MeasurableSet (event ha σ r n) := by
  let F := {y : Word a n | threshold a r n ≤ σ.real {z | cell ha n z = y}}
  exact (Set.toFinite F).measurableSet.preimage (meas_cell ha n)

omit [IsProbabilityMeasure σ] in
theorem often_meas (r : ℝ) : MeasurableSet (often ha σ r) := by
  have he : often ha σ r = ⋂ b : ℕ, ⋃ n ≥ b, event ha σ r n := by
    ext x
    simp [often]
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => event_meas ha σ r n

theorem shifted_digit (j : ℕ) (x : Point) (k : ℕ) :
    encode ha ((times a)^[j] x) k = encode ha x (k + j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', encode_times, shift, ih]
    congr 1
    omega

theorem shifted_cell (j n : ℕ) (x y : Point) (h : cell ha (j+n) x = cell ha (j+n) y) :
    cell ha n ((times a)^[j] x) = cell ha n ((times a)^[j] y) :=
  ((split_symbol ha j n (shifted_digit ha j x) (shifted_digit ha j y)).mp h).2

theorem shifted_mass (inv : MeasurePreserving (times a) σ σ) (j n : ℕ) (x : Point) :
    atomMass ha σ (j+n) x ≤ atomMass ha σ n ((times a)^[j] x) := by
  let S := {z | cell ha n z = cell ha n ((times a)^[j] x)}
  have hs : MeasurableSet S := (measurableSet_singleton _).preimage (meas_cell ha n)
  have hsub : {z | cell ha (j+n) z = cell ha (j+n) x} ⊆ ((times a)^[j]) ⁻¹' S :=
    fun z hz => shifted_cell ha j n z x hz
  exact (measureReal_mono hsub (measure_ne_top σ _)).trans_eq
    ((inv.iterate j).measureReal_preimage hs.nullMeasurableSet)

theorem shift_often (inv : MeasurePreserving (times a) σ σ) {r t : ℝ}
    (hr : 0 < r) (ht : r < t) (j : ℕ) {x : Point} (hx : x ∈ often ha σ r) :
    (times a)^[j] x ∈ often ha σ t := by
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge (r * ((j : ℝ) + 1) / (t - r))
  obtain ⟨m, hm, hx'⟩ := hx (j + max K b)
  let n := m - j
  have hn : K ≤ n := by dsimp [n]; omega
  have hmn : j + n = m := Nat.add_sub_of_le (by omega)
  have he : r * ((j : ℝ) + n) ≤ t * n := by
    have h1 := (div_le_iff₀' (sub_pos.mpr ht)).mp
      (hK.trans (Nat.cast_le.mpr hn))
    linarith
  have hs : threshold a t n ≤ threshold a r (j+n) := by
    rw [threshold, threshold, exp_le_exp, Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_right he (log_positive ha).le]
  refine ⟨n, by dsimp [n]; omega, hs.trans (le_trans ?_ (shifted_mass ha σ inv j n x))⟩
  rw [hmn]
  exact hx'

theorem affordable (inv : MeasurePreserving (times a) σ σ) {r t : ℝ}
    (hr : 0 < r) (ht : r < t) (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ j : ℕ,
      σ.real (often ha σ r ∩ ((times a)^[j]) ⁻¹' (⋃ n ∈ Finset.Icc b L, event ha σ t n)ᶜ) ≤ ε := by
  let A (L : ℕ) := often ha σ t ∩ (⋃ n ∈ Finset.Icc b L, event ha σ t n)ᶜ
  have hm (L : ℕ) : MeasurableSet (A L) :=
    (often_meas ha σ t).inter ((Finset.Icc b L).measurableSet_biUnion
      (fun n _ => event_meas ha σ t n)).compl
  have hd : Antitone A := by
    intro L M hLM x hx
    refine ⟨hx.1, ?_⟩
    intro h
    obtain ⟨n, hn, hnx⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact hx.2 (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨h1, h2.trans hLM⟩, hnx⟩)
  have hz : (⋂ L, A L) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n, hn, hnx⟩ := (Set.mem_iInter.mp hx 0).1 b
    exact (Set.mem_iInter.mp hx n).2
      (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, hnx⟩)
  have hlim := tendsto_measure_iInter_atTop (μ := σ)
    (fun L => (hm L).nullMeasurableSet) hd ⟨0, measure_ne_top _ _⟩
  rw [hz, measure_empty] at hlim
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at hreal
  obtain ⟨L, hL⟩ := ((tendsto_order.mp hreal).2 ε he).exists
  refine ⟨L, fun j => ?_⟩
  have hpre := (inv.iterate j).measureReal_preimage (hm L).nullMeasurableSet
  refine le_trans ?_ (hpre.le.trans hL.le)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  exact ⟨shift_often ha σ inv hr ht j hx.1, hx.2⟩

#print axioms event_meas
#print axioms often_meas
#print axioms shifted_cell
#print axioms shifted_mass
#print axioms shift_often
#print axioms affordable
end HeavyCells
