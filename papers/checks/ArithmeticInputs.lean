import ObservedWindows

/-!
# The unresolved arithmetic steps

Extraction must obtain a genuine stationary digit system from rows with
too many paths. Assembly must realize compatible tables from any such
admissible system. Neither task is proved in this file. The smoothing,
scale selection and frequency estimates are derived internally.
-/
open MeasureTheory Filter Real DigitReversal PrefixTree DecimalSmoothing
open SieveConclusion EntropyScales ChosenScales SharedWindows VisitBounds VisitBounds.Dyadic
open scoped Topology
noncomputable section
namespace ActualDigits
set_option maxHeartbeats 1500000

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
  (hp : PositiveRate ten κ T D hD)

open DecimalTransfer Smoothing

structure Arrays (P : Process) {f : ℕ → ℕ} (hf : Large P f)
    (pr : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) (v : ℝ) (k : ℕ) where
  W : Observed κ T D P hf pr k
  E : DecimalSmoothing.Data (law ten κ T D hD) v ⟨P.params,W.window⟩
  count : E.copies = k
  entropy : E.H = P.H
  scale : ∀ i, E.X i = ((W.frame i).scale.X : ℝ)
  beta : E.β = 4 * P.params.c
  past : ∀ i j, j < (W.frame i).scale.n →
    E.past i ((W.frame i).slot j) = (W.frame i).scale.start + j
  length : ∀ i, ∑ l, E.len i l = (W.frame i).scale.lag + 1
  lengths : ∀ i l, E.len i l =
    FourierProduct.ell (E.X i) (if l.val < 2*k then 2 else 4)

include he in
theorem arrays_impossible {P : Process} {f : ℕ → ℕ} (hf : Large P f)
    (pr : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) {v : ℝ} {k : ℕ}
    (hd : P.params.d = density κ D) (hs : Smooth ten (law ten κ T D hD) exponent v k)
    (B : Arrays κ T D hD P hf pr v k) : False := by
  let W := B.W.windows he hD hd hs.positive
  have valid : Smooth ten (law ten κ T D hD) exponent v B.E.copies := B.count.symm ▸ hs
  let R : SieveReduction.Realization P f :=
    ⟨W, B.E.grid valid, B.entropy, B.scale, B.count, B.beta, B.past, B.length, B.lengths⟩
  exact R.impossible hf.toGood

def Available (M : Marking) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_i : IsProbabilityMeasure μ)
    (U : Ω ≃ᵐ Ω) (d : Ω → Fin 10) (hd : Measurable d),
      Ergodic U μ ∧ PositiveRate ten μ U d hd ∧ Admissible μ U d M

def Assembly (M : Marking) : Prop :=
  ∀ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (_i : IsProbabilityMeasure μ)
    (U : Ω ≃ᵐ Ω) (d : Ω → Fin 10) (hd : Measurable d)
    (e : Ergodic U μ) (pos : PositiveRate ten μ U d hd), Admissible μ U d M →
      let P := process μ U d hd e pos M
      ∀ v : ℝ, 0 < v → Retains ten (law ten μ U d hd) exponent v →
      ∀ k : ℕ, 0 < k → ∀ f, Large P f →
      ∃ m : ℕ, ∃ g : Large P (fun i => f (i+m)),
        Nonempty (Arrays μ U d hd P g M.prime v k)

theorem no_source (M : Marking) (build : Assembly M) : ¬ Available M := by
  rintro ⟨Ω,m,μ,i,U,d,hd,e,pos,adm⟩
  let P := process μ U d hd e pos M
  obtain ⟨Ω',m',μ',i',⟨A⟩⟩ := dynamics ten μ U e d hd pos
  obtain ⟨v,hv,retain⟩ := A.retains (show exponent < 1 by norm_num [exponent])
  obtain ⟨k,hs⟩ := smooth ten _ (by norm_num [exponent] : 0 < exponent)
    (by norm_num [exponent] : exponent < 1) hv retain
  obtain ⟨f,hf⟩ := late P
  obtain ⟨_,g,⟨B⟩⟩ := build Ω m μ i U d hd e pos adm v hv retain k hs.positive f hf
  exact arrays_impossible μ U e d hd g M.prime rfl hs B

def Extraction (M : Marking) : Prop := ∀ b, 0 < b → BadBase b → Available M

def FamilyExtraction (M : Marking) (G : ℕ → Sieve) : Prop :=
  ∀ b, 0 < b → Sieve.FamilyBadBase G b → Available M

theorem reduce (M : Marking) (extract : Extraction M) (build : Assembly M) :
    SieveReduction.Extraction :=
  fun b hb bad => (no_source M build (extract b hb bad)).elim

theorem log_count (M : Marking) (extract : Extraction M) (build : Assembly M) :
    Tendsto (fun n : ℕ => log (1+(decimalCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_count (reduce M extract build)

theorem log_cumulative (M : Marking) (extract : Extraction M) (build : Assembly M) :
    Tendsto (fun n : ℕ => log (1+(cumulativeCount n : ℝ))/(n:ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_cumulative (reduce M extract build)

theorem growth_limit (M : Marking) (G : ℕ → Sieve)
    (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q)
    (extract : FamilyExtraction M G) (build : Assembly M) :
    Tendsto (fun i => (G i).growth) atTop (𝓝 1) :=
  SieveReduction.growth_limit G nested
    (fun b hb bad => (no_source M build (extract b hb bad)).elim)

#print axioms arrays_impossible
#print axioms no_source
#print axioms reduce
#print axioms log_count
#print axioms log_cumulative
#print axioms growth_limit
end ActualDigits
