import BuildArrays
import StationarySource

/-! Both arithmetic inputs are now proved. No extra assumptions on
the stationary process or on the sizes of the chosen finite graphs. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open DecimalTransfer

theorem assembly (M : Marking) : ActualDigits.Assembly M := by
  intro Ω m μ i T d hd e pos adm
  dsimp only
  intro v hv ret k hk f hf
  exact ⟨0,hf,build_arrays μ T d hd e pos M hf k adm v hv ret hk⟩

theorem exclude (M : Marking) : ¬ Available M :=
  no_source M (assembly M)

theorem complete : SieveReduction.Extraction := by
  obtain ⟨M,_⟩ := PathSource.all_primes
  exact ActualDigits.reduce M (PathSource.extraction M) (assembly M)

theorem tests : Sieve.FiniteTests := SieveReduction.finite_tests complete

theorem log_count :
    Tendsto (fun n : ℕ => Real.log (1+(decimalCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_count complete

theorem log_cumulative :
    Tendsto (fun n : ℕ => Real.log (1+(cumulativeCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_cumulative complete

#print axioms assembly
#print axioms exclude
#print axioms complete
#print axioms tests
#print axioms log_count
#print axioms log_cumulative
end Assembly
