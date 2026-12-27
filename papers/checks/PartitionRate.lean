import GeneratorEntropy

/-! Kolmogorov–Sinai entropy in nats, defined as the supremum of
finite measurable partition entropy rates. A finite partition is
indexed by the fibers of an observation with values in Fin b.
The rate uses the infimum of normalized entropies for positive lengths. -/
open MeasureTheory CircleDigits CircleRefinement HeavyCells CylinderSpace Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Generator
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → Ω)
  {b : ℕ} (g : Ω → Fin b)

def names (n : ℕ) (x : Ω) (i : Fin n) : Fin b := g ((T^[i.val]) x)

theorem names_meas (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (names T g n) :=
  Measurable.of_eval (fun i => hg.comp (hT.iterate i.val))

def partitionRate := rate (fun n => entropy μ (names T g n))

def KS : ℝ≥0∞ := ⨆ (b : ℕ) (_ : 0 < b) (g : Ω → Fin b) (_ : Measurable g),
  ENNReal.ofReal (partitionRate μ T g)

theorem entropy_nn {I : Type} [Fintype I] [IsProbabilityMeasure μ] (f : Ω → I) :
    0 ≤ entropy μ f := by
  refine sum_nonneg fun i _ => neg_nonneg.mpr ?_
  exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
    (Real.log_nonpos measureReal_nonneg measureReal_le_one)

theorem partition_lower [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*partitionRate μ T g ≤ entropy μ (names T g n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [mul_comm]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn : 0 < ((i+1:ℕ):ℝ))).mp
  exact (lower_rate (fun n => entropy_nn μ (names T g n))).mp le_rfl i

theorem partition_le (hb : 0 < b) (hg : Measurable g) :
    ENNReal.ofReal (partitionRate μ T g) ≤ KS μ T :=
  le_iSup_of_le b (le_iSup_of_le hb (le_iSup_of_le g (le_iSup_of_le hg le_rfl)))

#print axioms KS
#print axioms entropy_nn
#print axioms names_meas
#print axioms partition_lower
#print axioms partition_le
end Generator
