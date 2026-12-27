import Std

/-!
# A sample-dependent offset on a common finite probability space

This is the last counting step in Section 6 of the suffix argument and
Section 8 of the convolution argument. The estimate for each fixed offset
is a hypothesis. Deriving it by successive conditioning is a separate step.
All expressions sum over the same outcomes with the original rational
weights. For probability weights the total is one, but this normalization
is unnecessary once the individual weighted sums are bounded by one.
-/

namespace AdaptiveMass

set_option autoImplicit false
variable {α : Type}

def mass (Ω : List α) (w : α → Rat) (E : α → Prop) [DecidablePred E] : Rat :=
  (Ω.map fun x => if E x then w x else 0).sum

def expectation (Ω : List α) (w f : α → Rat) : Rat :=
  (Ω.map fun x => w x * f x).sum

/-- One observable pays for the samples where it reaches the threshold.
The remaining event keeps its original weights. -/
private theorem peel (Ω : List α) (w f : α → Rat) (T : Rat)
    (E : α → Prop) [DecidablePred E]
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hf : ∀ x ∈ Ω, 0 ≤ f x) :
    mass Ω w E * T ≤ expectation Ω w f + mass Ω w (fun x => E x ∧ f x < T) * T := by
  induction Ω with
  | nil => simp [mass, expectation, Rat.zero_mul, Rat.zero_add]
  | cons x Ω ih =>
    have ht := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
      (fun t h => hf t (List.mem_cons_of_mem _ h))
    have hwx := hw x (by simp)
    have hpos := Rat.mul_nonneg hwx (hf x (by simp))
    have hlarge : T ≤ f x → w x * T ≤ w x * f x :=
      fun h => Rat.mul_le_mul_of_nonneg_left h hwx
    simp only [mass, expectation, List.map_cons, List.sum_cons, Rat.add_mul] at ht ⊢
    by_cases h : f x < T
    · by_cases he : E x <;> simp only [h, he, and_true, ↓reduceIte, Rat.zero_mul] <;> grind
    · have hpay := hlarge (Rat.not_lt.mp h)
      by_cases he : E x <;> simp only [h, he, and_false, ↓reduceIte, Rat.zero_mul] <;> grind

/-- The witness i can depend on x. No common successful offset and no
independence between the b observables are required. -/
theorem adaptive_mass_bound (Ω : List α) (w : α → Rat) (X : Nat → α → Rat)
    (b : Nat) (T : Rat) (_hT : 0 < T) (E : α → Prop) [DecidablePred E]
    (hw : ∀ x ∈ Ω, 0 ≤ w x)
    (hX : ∀ i < b, ∀ x ∈ Ω, 0 ≤ X i x)
    (hmean : ∀ i < b, expectation Ω w (X i) ≤ 1)
    (hit : ∀ x ∈ Ω, E x → ∃ i < b, T ≤ X i x) :
    mass Ω w E * T ≤ (b : Rat) := by
  induction b generalizing E with
  | zero =>
    clear hX hmean hw
    induction Ω with
    | nil => simp [mass, Rat.zero_mul]
    | cons x Ω ih =>
      have hx : ¬ E x := by
        intro he
        obtain ⟨i, hi, _⟩ := hit x (by simp) he
        omega
      have ht := ih (fun t h => hit t (List.mem_cons_of_mem _ h))
      simpa only [mass, List.map_cons, List.sum_cons, ite_eq_right hx, Rat.zero_add] using ht
  | succ b ih =>
    have hs := peel Ω w (X b) T E hw (hX b (Nat.lt_succ_self b))
    have hm := hmean b (Nat.lt_succ_self b)
    have ht := ih (fun x => E x ∧ X b x < T)
      (fun i hi => hX i (Nat.lt_succ_of_lt hi))
      (fun i hi => hmean i (Nat.lt_succ_of_lt hi)) (by
        intro x hx he
        obtain ⟨i, hi, hreach⟩ := hit x hx he.1
        have hne : i ≠ b := by
          intro heq
          exact Rat.not_lt.mpr (heq ▸ hreach) he.2
        exact ⟨i, by omega, hreach⟩)
    grind

#print axioms adaptive_mass_bound

end AdaptiveMass
