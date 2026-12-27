import WordReference

/-!
# The retained product over one history

After restriction, each reference coordinate is its own retained mass
times its trimmed law. The history factor and all the retained masses
cancel into the unnormalized total on that history, even when it is zero.
-/
open Finset MeasureTheory DigitReversal DecimalSmoothing
noncomputable section
namespace WordArrays
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

variable (P : Source) (v : ℝ) (k m a b : ℕ)

def factor (d : ℕ) (x : Word d) :=
  if good P v d x.val then (P d).p x else 0

theorem factor_eq (d : ℕ) (x : Word d) :
    factor P v d x = (P d).mass ten exponent v * (block P v d).p x := by
  have he : (block P v d).p x =
      (if x ∈ (P d).safe ten exponent v then (P d).p x else 0) /
        (P d).mass ten exponent v := by
    unfold block PrefixTree.Tree.decimalLaw PrefixTree.Tree.trim
    by_cases h : x ∈ (P d).safe ten exponent v <;> simp only [h, ite_true, ite_false] <;> rfl
  rw [he, mul_div_cancel₀ _ ((P d).mass_pos ten).ne', factor]
  simp only [good_at]

theorem factor_prod (d : ℕ) (x : Samples k d) :
    (∏ j, factor P v d (x j)) =
      (P d).mass ten exponent v ^ (2*k) * (block P v d).mass x := by
  simp only [factor_eq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rfl

theorem concat_eq (i : Full k m a b) :
    future m i = FourierBlocks.concat (block P v a) (block P v b)
      (parts k m a b i).2.1 (parts k m a b i).2.2 := by
  rw [future_eq k m a b i]
  let x := (parts k m a b i).2.1
  let y := (parts k m a b i).2.2
  change assemble x + 10^(2*k*a) * assemble y =
    (∑ j, 10^(0 + j.val * a) * (x j).val) + ∑ j, 10^(2*k*a + j.val * b) * (y j).val
  simp only [assemble, zero_add, mul_sum, pow_add, mul_assoc]

theorem fiber_sum {R : Type} [AddCommMonoid R] (h : Word m)
    (F : Samples k a → Samples k b → R) :
    (∑ i : Full k m a b with history m i = h,
        F (parts k m a b i).2.1 (parts k m a b i).2.2) = ∑ x, ∑ y, F x y := by
  let G (u : Pieces k m a b) := if u.1 = h then F u.2.1 u.2.2 else 0
  rw [sum_filter]
  change (∑ i : Full k m a b, G (parts k m a b i)) = _
  rw [sum_parts k m a b G]
  simp only [G, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]

def base (h : Word m) :=
  (P m).p h * ((P a).mass ten exponent v ^ (2*k) * (P b).mass ten exponent v ^ (2*k))

section Realization
variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
  (s : ℝ) (r t c d : ℕ) (F : Flags t)

local notation "L" => law ten κ T D hD
local notation "W" => words κ T he D hD s r t c d F
local notation "A" => block L s c
local notation "B" => block L s d

theorem weight_eq (i : Full r t c d) :
    PairMoments.weight W i =
      base L s r t c d (history t i) *
        ((A).mass (parts r t c d i).2.1 * (B).mass (parts r t c d i).2.2) := by
  have ref : (W).q i = (L t).p (history t i) *
      ∏ j, (L (len r c d j)).p (slot r t c d j i) :=
    reference κ T he D hD r t c d i
  have f : PairMoments.weight W i = (L t).p (history t i) *
      ∏ j, factor L s (len r c d j) (slot r t c d j i) := by
    change (if (W).retained i then (W).q i else 0) = _
    rw [ref]
    by_cases keep : ∀ j, good L s (len r c d j) (slot r t c d j i).val = true
    · have e : (W).retained i = true := decide_eq_true keep
      rw [ite_eq_left e]
      congr 1
      exact prod_congr rfl fun j _ => (ite_eq_left (keep j)).symm
    · have e : (W).retained i ≠ true := by
        intro h
        exact keep (of_decide_eq_true h)
      obtain ⟨j,hj⟩ := not_forall.mp keep
      rw [ite_eq_right e, prod_eq_zero (mem_univ j) (ite_eq_right hj), mul_zero]
  rw [f, slot_prod r t c d i (factor L s), factor_prod, factor_prod, base]
  ring

theorem fiber_mass (h : Word t) :
    PairMoments.mass W h = base L s r t c d h := by
  let G (x : Samples r c) (y : Samples r d) :=
    base L s r t c d h * ((A).mass x * (B).mass y)
  calc
    _ = ∑ i : Full r t c d with history t i = h,
        G (parts r t c d i).2.1 (parts r t c d i).2.2 := by
      change (∑ i : Full r t c d with history t i = h, PairMoments.weight W i) = _
      refine sum_congr rfl fun i hi => ?_
      have e : history t i = h := (mem_filter.mp hi).2
      erw [weight_eq κ T he D hD s r t c d F i, e]
    _ = ∑ x, ∑ y, G x y := fiber_sum r t c d h G
    _ = _ := by
      have ha : (∑ x : Samples r c, (A).mass x) = 1 :=
        samples_total r c (A).p (A).total
      have hb : (∑ y : Samples r d, (B).mass y) = 1 :=
        samples_total r d (B).p (B).total
      simp only [G, ← mul_sum]
      erw [← Fintype.sum_mul_sum (fun x : Samples r c => (A).mass x) (fun y : Samples r d => (B).mass y), ha, hb]
      ring

theorem product (h : Word t) :
    FourierBlocks.Product W h (future t) r A B := by
  intro f
  let G (x : Samples r c) (y : Samples r d) :=
    (((A).mass x * (B).mass y : ℝ) : ℂ) * f (FourierBlocks.concat A B x y)
  change (∑ i : Full r t c d with history t i = h, (PairMoments.weight W i : ℂ) * f (future t i)) =
    (PairMoments.mass W h : ℂ) * ∑ x, ∑ y, G x y
  erw [fiber_mass κ T he D hD s r t c d F h, ← fiber_sum r t c d h G, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e : history t i = h := (mem_filter.mp hi).2
  erw [weight_eq κ T he D hD s r t c d F i, e, concat_eq L s r t c d i, Complex.ofReal_mul, mul_assoc]

end Realization
#print axioms factor_prod
#print axioms concat_eq
#print axioms fiber_sum
#print axioms weight_eq
#print axioms fiber_mass
#print axioms product
end WordArrays
