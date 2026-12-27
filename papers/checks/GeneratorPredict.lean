import GeneratorCompare

/-! # Entropy cost of coordinatewise prediction errors

Mix the point prediction with a small uniform noise. This gives a
strictly positive stochastic predictor even when some letters have
probability zero. No independence hypothesis on the words is used.
-/
open MeasureTheory Finset
noncomputable section
namespace Generator
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {b n : ℕ} {δ ε : ℝ}

private def chance (δ : ℝ) (a x : Fin b) := (if x = a then 1-δ else 0) + δ/b

private theorem chance_pos (hd : 0 < δ) (hu : δ < 1) (hb : 0 < b) (a x : Fin b) :
    0 < chance δ a x := by
  unfold chance
  refine add_pos_of_nonneg_of_pos ?_ (div_pos hd (Nat.cast_pos.mpr hb))
  split
  · exact (sub_pos.mpr hu).le
  · exact le_rfl

private theorem chance_sum (δ : ℝ) (hb : 0 < b) (a : Fin b) :
    ∑ x, chance δ a x = 1 := by
  unfold chance
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hb).ne']
  simp

private theorem chance_cost (hd : 0 < δ) (hu : δ < 1) (hb : 0 < b) (a x : Fin b) :
    -Real.log (chance δ a x) ≤ -Real.log (1-δ) +
      (if x ≠ a then 1 else 0) * Real.log ((b:ℝ)/δ) := by
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  by_cases h : x = a
  · simp only [chance,h,ne_eq,not_true_eq_false,ite_true,ite_false,zero_mul,add_zero,neg_le_neg_iff]
    exact Real.log_le_log (sub_pos.mpr hu) (le_add_of_nonneg_right (div_nonneg hd.le bp.le))
  · simp only [chance,h,ne_eq,not_false_eq_true,ite_false,ite_true,zero_add,one_mul]
    rw [← inv_div, Real.log_inv, neg_neg]
    exact le_add_of_nonneg_left (neg_nonneg.mpr (Real.log_nonpos
      (sub_pos.mpr hu).le (sub_le_self _ hd.le)))

variable {Ω J : Type} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem letter_cost (g u : Ω → Fin b) (hg : Measurable g) (hu' : Measurable u)
    (hd : 0 < δ) (hu : δ < 1) (hb : 0 < b) (err : μ.real {x | g x ≠ u x} ≤ ε) :
    (∫ x, -Real.log (chance δ (u x) (g x)) ∂μ) ≤
      -Real.log (1-δ) + ε * Real.log ((b:ℝ)/δ) := by
  let A := {x | g x ≠ u x}
  have hm : MeasurableSet A := (measurableSet_eq_fun hg hu').compl
  have hi : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator hm
  have ht := (PredictionCost.observe μ _ (hu'.prodMk hg)
    (fun t => -Real.log (chance δ t.1 t.2))).1
  have hn : 0 ≤ Real.log ((b:ℝ)/δ) :=
    Real.log_nonneg ((one_le_div hd).mpr (hu.le.trans (Nat.one_le_cast.mpr hb)))
  calc
    _ ≤ ∫ x, -Real.log (1-δ) + A.indicator (1 : Ω → ℝ) x * Real.log ((b:ℝ)/δ) ∂μ := by
      apply integral_mono ht ((integrable_const _).add (hi.mul_const _))
      intro x
      simpa only [Set.indicator_apply, Pi.one_apply, Pi.add_apply, A, Set.mem_ofPred_eq] using!
        chance_cost hd hu hb (u x) (g x)
    _ = -Real.log (1-δ) + μ.real A * Real.log ((b:ℝ)/δ) := by
      rw [integral_add (integrable_const _) (hi.mul_const _), integral_mul_const,
        integral_indicator_one hm, integral_const]
      simp
    _ ≤ _ := by gcongr

theorem predict_entropy (g : Ω → Fin n → Fin b) (hg : Measurable g)
    (f : Ω → J) (hf : Measurable f) (d : J → Fin n → Fin b)
    {δ ε : ℝ} (hd : 0 < δ) (hu : δ < 1) (_he : 0 ≤ ε) (hb : 0 < b)
    (err : ∀ i, μ.real {x | g x i ≠ d (f x) i} ≤ ε) :
    entropy μ g ≤ entropy μ f + (n:ℝ) * (-Real.log (1-δ) + ε * Real.log ((b:ℝ)/δ)) := by
  let q := fun j (w : Fin n → Fin b) => ∏ i, chance δ (d j i) (w i)
  have hp (j w) : 0 < q j w := prod_pos (fun _ _ => chance_pos hd hu hb _ _)
  have ht (j) : ∑ w, q j w = 1 := by
    unfold q
    rw [← Fintype.prod_sum (fun i x => chance δ (d j i) x)]
    simp only [chance_sum δ hb,prod_const_one]
  refine (compare μ g hg f hf q hp ht).trans (add_le_add_right ?_ _)
  have e (x : Ω) : -Real.log (q (f x) (g x)) =
      ∑ i, -Real.log (chance δ (d (f x) i) (g x i)) := by
    unfold q
    rw [Real.log_prod (fun _ _ => (chance_pos hd hu hb _ _).ne'),sum_neg_distrib]
  have hm (i : Fin n) : Measurable (fun x => g x i) := (measurable_pi_apply i).comp hg
  have hm' (i : Fin n) : Measurable (fun x => d (f x) i) :=
    (measurable_of_finite (fun j => d j i)).comp hf
  have hi (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun x => -Real.log (chance δ (d (f x) i) (g x i))) μ :=
    (PredictionCost.observe μ _ ((hm' i).prodMk (hm i))
      (fun t => -Real.log (chance δ t.1 t.2))).1
  simp_rw [e]
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum (fun i _ => letter_cost μ _ _ (hm i) (hm' i)
    hd hu hb (err i))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

#print axioms predict_entropy
end Generator
