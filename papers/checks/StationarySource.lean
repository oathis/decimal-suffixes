import LongPaths
import ExtremeSource
import PrimeExhaustion

/-!
# From exponentially many paths to a stationary ergodic digit process

It suffices that each marked prime divides all sufficiently late moduli.
We take a cluster point of empirical shift averages, and choose an extreme
maximizer of the entropy rate among admissible laws. No irreducibility or
uniform control of the number of graph vertices is needed.
-/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open scoped Topology ENNReal
noncomputable section
namespace PathSource
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open DecimalTransfer

def Covers (M : Marking) (G : ℕ → Sieve) :=
  ∀ p, M.A p = true → ∀ᶠ n in atTop, p ∣ (G n).q

theorem stationary (M : Marking) (G : ℕ → Sieve) (cover : Covers M G)
    {b : ℕ} (hb : 0 < b) (bad : Sieve.FamilyBadBase G b) :
    (level M (speed b)).Nonempty := by
  choose μ hμ using approximate G hb bad
  let F := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ρ,_,conv⟩ := isCompact_univ.ultrafilter_le_nhds (F.map μ) (by simp)
  rw [Ultrafilter.coe_map] at conv
  have tend : Tendsto μ (F : Filter ℕ) (𝓝 ρ) := conv
  have sub : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have small (c : ℝ) : Tendsto (fun n : ℕ => c / (↑(n+1:ℕ):ℝ)) (F : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).mono_left sub)
  have limit (E : Set Seq) (hE : IsClopen E) :=
    ((continuous_mass E hE).tendsto ρ).comp tend
  refine ⟨ρ,(legal_iff M ρ).mpr ⟨?_,?_⟩,?_⟩
  · intro E hE
    have le := le_of_tendsto_of_tendsto'
      ((limit _ (hE.preimage S_cont)).sub (limit E hE)).abs (small 1)
      (fun n => (hμ n).1 E hE)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp le)
  · intro t w p hp
    refine le_antisymm ?_ measureReal_nonneg
    apply le_of_tendsto_of_tendsto (limit _ (fails_clopen t w p)) (small (↑(t+w:ℕ)))
    filter_upwards [(cover p hp).filter_mono sub] with n hn
    exact (hμ n).2.1 t w p (M.prime p hp).1 hn
  · intro l
    rcases Nat.eq_zero_or_pos l with rfl|hl
    · rw [Nat.cast_zero,zero_mul]
      exact (H_zero DecimalSmoothing.ten (ρ:Measure Seq) S digit digit_meas).symm.le
    have h := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (l:ℝ)*speed b))
      ((((continuous_H l).tendsto ρ).comp tend).add (small ((l:ℝ)^2*Real.log 10)))
      (fun n => (hμ n).2.2 l hl)
    simpa only [add_zero] using h

theorem family_extraction (M : Marking) (G : ℕ → Sieve) (cover : Covers M G) :
    FamilyExtraction M G :=
  fun _ hb bad => available_of_level M (speed_pos hb) (stationary M G cover hb bad)

theorem extraction (M : Marking) : Extraction M := by
  obtain ⟨G,_,cover⟩ := exists_family M
  exact fun b hb bad => family_extraction M G cover b hb (fun i => bad (G i))

theorem assembly_iff (M : Marking) : Assembly M ↔ ¬ Available M := by
  refine ⟨no_source M,?_⟩
  intro h Ω m μ i T d hd e pos adm
  exact (h ⟨Ω,m,μ,i,T,d,hd,e,pos,adm⟩).elim

theorem log_count (M : Marking) (build : Assembly M) :
    Tendsto (fun n : ℕ => Real.log (1+(decimalCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  ActualDigits.log_count M (extraction M) build

theorem log_cumulative (M : Marking) (build : Assembly M) :
    Tendsto (fun n : ℕ => Real.log (1+(cumulativeCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  ActualDigits.log_cumulative M (extraction M) build

theorem growth_limit (M : Marking) (G : ℕ → Sieve)
    (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q) (cover : Covers M G)
    (build : Assembly M) : Tendsto (fun i => (G i).growth) atTop (𝓝 1) :=
  ActualDigits.growth_limit M G nested (family_extraction M G cover) build

#print axioms stationary
#print axioms family_extraction
#print axioms extraction
#print axioms assembly_iff
#print axioms log_count
#print axioms log_cumulative
#print axioms growth_limit
end PathSource
