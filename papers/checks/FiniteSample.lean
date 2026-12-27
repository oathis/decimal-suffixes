import PositiveTable

/-! Weighted finite samples realizing every observable of the given prefix. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open FiniteEntropy

variable {I Θ : Type}

theorem raw_map (p : I → ℝ) (a : I → Θ) (F : Θ → ℝ) (l : List I) :
    raw F (l.map fun i => (p i,a i)) = (l.map fun i => p i * F (a i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,raw,ih,List.sum_cons]

theorem raw_univ [Fintype I] (p : I → ℝ) (a : I → Θ) (F : Θ → ℝ) :
    raw F (univ.toList.map fun i => (p i,a i)) = ∑ i, p i * F (a i) := by
  rw [raw_map, Finset.sum_map_toList]

def weighted [Fintype I] (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (a : I → Θ) : Law ℝ Θ where
  terms := univ.toList.map fun i => (p i,a i)
  pos := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact nn i
  mass := by rw [raw_univ]; simpa only [mul_one] using one

def uniform (n : ℕ) (hn : 0 < n) : Law ℝ (Fin n) :=
  weighted (fun _ => 1 / (n:ℝ)) (fun _ => by positivity)
    (by simp [Nat.ne_of_gt hn]) id

theorem uniform_E (n : ℕ) (hn : 0 < n) (F : Fin n → ℝ) :
    (uniform n hn).E F = (∑ i ∈ range n, F ⟨i%n,Nat.mod_lt i hn⟩) / n := by
  unfold Law.E uniform weighted
  dsimp only
  rw [raw_univ, ← Fin.sum_univ_eq_sum_range, sum_div]
  apply sum_congr rfl
  intro i _
  simp [Nat.mod_eq_of_lt i.isLt, div_eq_mul_inv,mul_comm]

variable [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)

def digits (θ : Θ) (i : ℕ) := (D ((T^[i]) θ)).val

structure Sample (n : ℕ) where
  P : Law ℝ Θ
  eval : ∀ F : Θ → ℝ, (∀ x y, (∀ i < n, digits T D x i = digits T D y i) → F x = F y) →
    P.E F = ∫ θ, F θ ∂κ

def sample (n : ℕ) : Sample κ T D n := by
  classical
  let A := PositiveTable.enumerate κ (U_measurable T D ten hD n)
  let a := fun i => (A.witness (P := fun _ => True) (Eventually.of_forall fun _ => trivial) i).choose
  have key (i) : U T D n (a i) = A.label i :=
    (A.witness (P := fun _ => True) (Eventually.of_forall fun _ => trivial) i).choose_spec.1
  refine ⟨weighted (v A.probs) (fun i => (A.pos i).le) A.unit a, ?_⟩
  intro F hF
  let g (u : Fin (10^n)) := if h : ∃ θ, U T D n θ = u then F h.choose else 0
  have eq (θ) : g (U T D n θ) = F θ := by
    have h : ∃ x, U T D n x = U T D n θ := ⟨θ,rfl⟩
    rw [show g _ = _ from dite_eq_left h]
    exact hF _ _ (fun i hi => congrArg Fin.val ((U_eq_iff T D ten n _ _).mp h.choose_spec i hi))
  unfold Law.E weighted
  dsimp only
  rw [raw_univ]
  have q (i) : F (a i) = g (A.label i) := by rw [← key,eq]
  simp only [q]
  exact (A.expect g).trans (by simp_rw [eq])

#print axioms raw_univ
#print axioms uniform_E
#print axioms sample
end Assembly
