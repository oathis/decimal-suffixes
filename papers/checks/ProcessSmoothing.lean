import WordSmoothing
import PastEntropy
import VariancePositive
import TailTruncation

/-!
# A process interface for the smoothing argument

The record uses moment tests and L1 limits on a common probability space.
There is no point-mass estimate, lower bound on the retained mass, or
positive-variance assumption. The past prediction must fail to be exact. A finite conditional entropy
witness is one possible way of establishing this fact.
-/
open PrefixTree Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Smoothing
set_option maxHeartbeats 1500000

variable {a : ℕ} (ha : 2 ≤ a) (P : ∀ n, WordLaw a n)
  {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]

def variance (m1 m2 : ℕ → Θ → ℝ) (j : ℕ) (θ : Θ) := m2 j θ - (m1 j θ)^2

structure Dynamics where
  word : ∀ n, Θ → Fin (a^n)
  measurable : ∀ n, Measurable (word n)
  law : ∀ n x, κ.real {θ | word n θ = x} = (P n).p x
  m1 : ℕ → Θ → ℝ
  m2 : ℕ → Θ → ℝ
  hm : ∀ j, Measurable (m1 j)
  unit : ∀ j, ∀ᵐ θ ∂κ, 0 ≤ m1 j θ ∧ m1 j θ ≤ 1
  integrable : ∀ j, Integrable (m2 j) κ
  M : FullMoments κ ha (fun n => (P n).p) (fun n => (P n).nn) (fun n => (P n).total)
    word m1 m2
  τ : Θ → Θ
  erg : Ergodic τ κ
  digit : Θ → ℝ
  recursion : ∀ᵐ θ ∂κ, M.Y 0 (τ θ) = (a:ℝ) * M.Y 0 θ - digit θ
  hV : Measurable (variance m1 m2 0)
  nn : ∀ᵐ θ ∂κ, 0 ≤ variance m1 m2 0 θ
  orbit : ∀ j, ∀ᵐ θ ∂κ, variance m1 m2 j θ = variance m1 m2 0 ((τ^[j]) θ)
  first : (∫⁻ θ in {θ | variance m1 m2 0 θ = 0},
    ENNReal.ofReal ((M.Y 0 θ - m1 0 θ)^2) ∂κ) =
      ∫⁻ θ in {θ | variance m1 m2 0 θ = 0}, ENNReal.ofReal (variance m1 m2 0 θ) ∂κ
  next : (∫⁻ θ in {θ | variance m1 m2 0 θ = 0}, ENNReal.ofReal (variance m1 m2 0 (τ θ)) ∂κ) ≤
    ∫⁻ θ in {θ | variance m1 m2 0 θ = 0},
      ENNReal.ofReal ((M.Y 0 (τ θ) - ((a:ℝ) * m1 0 θ - digit θ))^2) ∂κ
  past : ¬(M.Y 0 =ᵐ[κ] m1 0)

namespace Dynamics
variable {ha P κ} (A : Dynamics ha P κ)

theorem positive : ∀ᵐ θ ∂κ, 0 < variance A.m1 A.m2 0 θ := by
  exact variance_positive κ A.τ A.erg a (A.M.Y 0) (A.m1 0) (variance A.m1 A.m2 0) A.digit
    (A.M.meas 0) (A.hm 0) A.hV A.nn A.recursion A.first A.next A.past

theorem retains_of_frequency (birk : FrequencyLaw κ (variance A.m1 A.m2))
    {s : ℝ} (hu : s < 1) : ∃ v : ℝ, 0 < v ∧ Retains ha P s v := by
  have heps : 0 < eps s := div_pos (room hu) (by norm_num)
  obtain ⟨v, hv, freq⟩ := low_frequency κ heps (variance A.m1 A.m2)
    (fun j => (integrable_variance κ _ _ (A.hm j) (A.unit j) (A.integrable j)).aemeasurable)
    A.positive birk
  obtain ⟨e1, e2, h1, h2, a1, a2⟩ := A.M.errors A.measurable A.law A.hm A.unit A.integrable
  exact ⟨v, hv, retained_tendsto_moments κ ha (fun n => (P n).p) (fun n => (P n).nn)
    (fun n => (P n).total) hv heps A.word A.measurable A.law A.m1 A.m2
    A.hm A.unit A.integrable freq e1 e2 h1 h2 a1 a2⟩

theorem smooth_of_frequency (birk : FrequencyLaw κ (variance A.m1 A.m2))
    {s : ℝ} (hs : 0 < s) (hu : s < 1) : ∃ v : ℝ, 0 < v ∧ ∃ k, Smooth ha P s v k := by
  obtain ⟨v,hv,hr⟩ := A.retains_of_frequency birk hu
  exact ⟨v, hv, smooth ha P hs hu hv hr⟩

#print axioms positive
#print axioms retains_of_frequency
#print axioms smooth_of_frequency
end Dynamics
end Smoothing
