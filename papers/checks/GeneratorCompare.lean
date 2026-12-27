import GeneratorEntropy

/-! # Entropy cost of a stochastic predictor

A joint atom is charged the reference mass of its conditioning label
times the predicted probability. The finite Gibbs bound only needs the
reference masses on the positive support of the true observation.
-/
open MeasureTheory Finset FiniteEntropy Filter
noncomputable section
namespace Generator
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {Ω I J : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSingletonClass I] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem compare (g : Ω → I) (hg : Measurable g) (f : Ω → J) (hf : Measurable f)
    (q : J → I → ℝ) (hpos : ∀ j i, 0 < q j i) (hone : ∀ j, ∑ i, q j i = 1) :
    entropy μ g ≤ entropy μ f + ∫ x, -Real.log (q (f x) (g x)) ∂μ := by
  classical
  let F := PositiveTable.enumerate μ hf
  let G := PositiveTable.enumerate μ hg
  let B := PositiveTable.enumerate μ (hf.prodMk hg)
  obtain ⟨P,hP⟩ := B.projects F Prod.fst (Eventually.of_forall fun _ => rfl)
  obtain ⟨Q,_⟩ := B.projects G Prod.snd (Eventually.of_forall fun _ => rfl)
  let r := fun i => q (B.label i).1 (B.label i).2
  let w := fun i => v F.probs (P.f i) * r i
  have pos (i) : 0 < w i := mul_pos (F.pos _) (hpos _ _)
  have total : ∑ i, w i ≤ 1 := by
    let mass (x : Idx F.probs × I) := v F.probs x.1 * q (F.label x.1) x.2
    let idx := fun i => (P.f i, (B.label i).2)
    have hinj : Function.Injective idx := by
      intro i j he
      have e : P.f i = P.f j := congrArg Prod.fst he
      have s : (B.label i).2 = (B.label j).2 := congrArg (fun x : Idx F.probs × I => x.2) he
      exact B.injective (Prod.ext (by rw [← hP,← hP,e]) s)
    calc
      _ = ∑ t ∈ univ.image idx, mass t := by
        rw [sum_image hinj.injOn]
        exact sum_congr rfl (fun _ _ => by simp only [mass,idx,w,r,hP])
      _ ≤ ∑ t, mass t := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun t _ _ => (mul_pos (F.pos _) (hpos _ _)).le)
      _ = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [mass, ← mul_sum, hone, mul_one]
        exact F.unit
  have ent := (gibbs B.unit w (fun i => (pos i).le) (fun i _ => pos i) total).trans Q.monotone
  have eq (i) : Real.log (w i) = Real.log (v F.probs (P.f i)) + Real.log (r i) :=
    Real.log_mul (F.pos _).ne' (hpos _ _).ne'
  simp only [eq, mul_add, sum_add_distrib, P.log_sum] at ent
  have cost : (∫ x, -Real.log (q (f x) (g x)) ∂μ) =
      -(∑ i, v B.probs i * Real.log (r i)) := by
    rw [← B.expect (fun t => -Real.log (q t.1 t.2))]
    simp only [mul_neg, sum_neg_distrib, r]
  rw [cost, show entropy μ g = -score G.probs from G.entropy_sum.symm,
    show entropy μ f = -score F.probs from F.entropy_sum.symm, ← neg_add]
  exact neg_le_neg ent

#print axioms compare
end Generator
