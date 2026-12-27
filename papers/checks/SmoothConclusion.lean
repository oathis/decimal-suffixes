import SmoothReduction
import SmoothDynamics

/-!
# What the arithmetic argument still needs

The tables and the dynamical law must come from one source. In particular
the entropy sequence is the sequence for those word probabilities. There
is no separate maximum-atom or frequency hypothesis. Extraction is still
equivalent to finite tests and is not a theorem here.
-/
open Filter MeasureTheory ChosenScales DecimalTransfer SieveConclusion Smoothing
open scoped Topology
noncomputable section
namespace DecimalSmoothing

def Realized (P : Process) : Prop :=
  ∃ (L : Source) (Θ : Type) (_m : MeasurableSpace Θ) (κ : Measure Θ)
    (_i : IsProbabilityMeasure κ), Nonempty (Dynamics ten L κ) ∧
      (∀ n, P.H n = PrefixTree.H (L n).p) ∧ Build P L

theorem obstruct (P : Process) (h : Realized P) : SieveReduction.Obstruction P := by
  obtain ⟨L,Θ,m,κ,prob,⟨A⟩,_,hb⟩ := h
  obtain ⟨v,hv,hr⟩ := A.retains (show exponent < 1 by norm_num [exponent])
  exact to_obstruction P L hb hv hr

def Extraction : Prop :=
  ∀ b, 0 < b → BadBase b → ∃ P, Realized P

theorem reduce (h : Extraction) : SieveReduction.Extraction := by
  intro b hb bad
  obtain ⟨P,hP⟩ := h b hb bad
  exact ⟨P, obstruct P hP⟩

theorem extraction_iff : Extraction ↔ Sieve.FiniteTests := by
  refine ⟨fun h => SieveReduction.finite_tests (reduce h), ?_⟩
  intro tests b hb bad
  obtain ⟨G,t,block⟩ := tests b hb
  obtain ⟨x,hx,h⟩ := bad G t block.1
  exact False.elim (Nat.not_lt_of_ge (block.2 x hx) h)

theorem log_count (h : Extraction) :
    Tendsto (fun n : ℕ => Real.log (1 + (decimalCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_count (reduce h)

theorem log_cumulative (h : Extraction) :
    Tendsto (fun n : ℕ => Real.log (1 + (cumulativeCount n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
  SieveReduction.log_cumulative (reduce h)

variable (G : ℕ → Sieve)

def FamilyExtraction : Prop :=
  ∀ b, 0 < b → Sieve.FamilyBadBase G b → ∃ P, Realized P

theorem reduce_family (h : FamilyExtraction G) : SieveReduction.FamilyExtraction G := by
  intro b hb bad
  obtain ⟨P,hP⟩ := h b hb bad
  exact ⟨P, obstruct P hP⟩

theorem family_iff : FamilyExtraction G ↔ Sieve.FamilyTests G := by
  refine ⟨fun h => SieveReduction.family_tests G (reduce_family G h), ?_⟩
  intro tests b hb bad
  obtain ⟨i,t,block⟩ := tests b hb
  obtain ⟨x,hx,h⟩ := bad i t block.1
  exact False.elim (Nat.not_lt_of_ge (block.2 x hx) h)

theorem growth_limit (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q)
    (h : FamilyExtraction G) :
    Tendsto (fun i => (G i).growth) atTop (𝓝 1) :=
  SieveReduction.growth_limit G nested (reduce_family G h)

#print axioms obstruct
#print axioms reduce
#print axioms extraction_iff
#print axioms log_count
#print axioms log_cumulative
#print axioms reduce_family
#print axioms family_iff
#print axioms growth_limit
end DecimalSmoothing
