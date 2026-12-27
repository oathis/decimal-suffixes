import Selection

/-!
Finite estimates for the sparse scale choice in Section 3.
Index zero can be the first sufficiently large dyadic scale, so X is positive
and X j < X (j+1) ≤ 2 X j throughout.  A marks the integers being tested.
No disjointness or prime number theorem is needed.  The entropy input is
H j = H_{W_j}/W_j, in a linearly ordered ring admitting rational approximation.
-/
namespace EntropyScales
open SparseSelection

/-- Count marked integers in [x, x + len). -/
def countFrom (A : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countFrom A x n + (if A (x+n) then 1 else 0)

/-- The closed interval [X j, 2 X j] has length X j + 1. -/
def density (A : Nat → Bool) (X : Nat → Nat) (j : Nat) : Rat :=
  (countFrom A (X j) (X j + 1) : Rat) / (X j : Rat)

def reciprocal (A : Nat → Bool) (p : Nat) : Rat :=
  if A p then 1 / (p : Rat) else 0

private theorem inverseBound {x y : Rat} (hx : 0 < x) (h : x ≤ y) :
    1 / y ≤ 1 / x := by
  have hy : 0 < y := by grind
  apply Rat.le_of_mul_le_mul_right _ hy
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hy)]
  apply Rat.le_of_mul_le_mul_right _ hx
  rw [Rat.mul_assoc, Rat.mul_comm y, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hx)]
  grind

private theorem reciprocalNonneg (A : Nat → Bool) (p : Nat) : 0 ≤ reciprocal A p := by
  unfold reciprocal
  split
  · by_cases hz : p = 0
    · subst p
      rw [Rat.div_def, Rat.one_mul, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero]
      exact Rat.le_refl
    · have h : 0 < (p : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
      rw [Rat.div_def, Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · exact Rat.le_refl

private theorem densityNonneg (A : Nat → Bool) (X : Nat → Nat)
    (hx : ∀ j, 0 < X j) (j : Nat) : 0 ≤ density A X j := by
  unfold density
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (hx j))))

private theorem sumMono (A : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    partialSum (reciprocal A) n ≤ partialSum (reciprocal A) m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m h ih =>
    rw [partialSum]
    have hm := reciprocalNonneg A m
    grind

/-- The reciprocal mass of a marked interval is bounded by its count divided
by the left endpoint. -/
theorem intervalBound (A : Nat → Bool) (x len : Nat) (hx : 0 < x) :
    partialSum (reciprocal A) (x+len) ≤
      partialSum (reciprocal A) x + (countFrom A x len : Rat) / (x : Rat) := by
  induction len with
  | zero =>
    rw [Nat.add_zero, countFrom, Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, Rat.add_zero]
    exact Rat.le_refl
  | succ n ih =>
    rw [← Nat.add_assoc, partialSum, countFrom, Rat.natCast_add, reciprocal]
    by_cases flag : A (x+n) = true
    · have hq : 1 / ((x+n : Nat) : Rat) ≤ 1 / (x : Rat) :=
        inverseBound (Rat.natCast_pos.mpr hx) (Rat.natCast_le_natCast.mpr (Nat.le_add_right x n))
      rw [ite_eq_left flag, ite_eq_left flag, Rat.div_def (_ + _), Rat.add_mul, ← Rat.div_def,
        ← Rat.div_def, ← Rat.add_assoc]
      exact Rat.le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr hq)
    · rw [ite_eq_right flag, ite_eq_right flag, show ((0 : Nat) : Rat) = 0 from rfl, Rat.add_zero, Rat.add_zero]
      exact ih

/-- Prefix-by-prefix cover estimate. Overlapping closed intervals can only
increase the sum on the right. -/
theorem coverBound (A : Nat → Bool) (X : Nat → Nat)
    (hx : ∀ j, 0 < X j) (cover : ∀ j, X (j+1) ≤ 2 * X j) (n : Nat) :
    partialSum (reciprocal A) (X n) ≤
      partialSum (reciprocal A) (X 0) + partialSum (density A X) n := by
  induction n with
  | zero =>
    rw [partialSum, Rat.add_zero]
    exact Rat.le_refl
  | succ n ih =>
    have step : X (n+1) ≤ X n + (X n + 1) := by
      have h := cover n
      omega
    have h := Rat.le_trans (sumMono A step) (intervalBound A (X n) (X n+1) (hx n))
    rw [partialSum, ← Rat.add_assoc]
    exact Rat.le_trans h (Rat.add_le_add_right.mpr ih)

theorem densityDiverges (A : Nat → Bool) (X : Nat → Nat)
    (hx : ∀ j, 0 < X j) (rise : ∀ j, X j < X (j+1)) (cover : ∀ j, X (j+1) ≤ 2 * X j)
    (diverge : ∀ B, ∃ n, B < partialSum (reciprocal A) n) :
    ∀ B, ∃ n, B < partialSum (density A X) n := by
  intro B
  obtain ⟨n, hn⟩ := diverge (partialSum (reciprocal A) (X 0) + B)
  have hle (k : Nat) : k ≤ X k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (rise m))
  refine ⟨n, (Rat.add_lt_add_left (c := partialSum (reciprocal A) (X 0))).mp ?_⟩
  have h := Rat.le_trans (sumMono A (hle n)) (coverBound A X hx cover n)
  exact Rat.not_le.mp (fun h' => (Rat.not_le.mpr hn) (Rat.le_trans h h'))

/-- An inverse-square cutoff for scales numbered from zero. If the first
original index is J ≥ 2, this cutoff is at least 1/(J+j)^2. -/
def cutoff (j : Nat) : Rat := 1 / (((j+2 : Nat) : Rat) * ((j+2 : Nat) : Rat))

theorem cutoffPos (j : Nat) : 0 < cutoff j := by
  have h : 0 < ((j+2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  unfold cutoff
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.mul_pos h h)

private theorem cutoffStep (x : Rat) (hx : 0 < x) :
    1 / ((x+1)*(x+1)) + 1 / (x+1) ≤ 1 / x := by
  have p : 0 < x+1 := by grind
  have pp := Rat.mul_pos p p
  apply Rat.le_of_mul_le_mul_right _ pp
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt pp), ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt p)]
  apply Rat.le_of_mul_le_mul_right _ hx
  rw [Rat.mul_assoc, Rat.mul_comm ((x+1)*(x+1)) x, ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt hx)]
  grind

theorem cutoffBound (n : Nat) : partialSum cutoff n ≤ 1 := by
  have stronger (m : Nat) :
      partialSum cutoff m + 1 / ((m+1 : Nat) : Rat) ≤ 1 := by
    induction m with
    | zero =>
      have hone : (1 : Rat) / 1 = 1 := by
        simpa only [Rat.mul_one] using (Rat.div_mul_cancel (a := 1) (b := 1) (by decide))
      rw [partialSum, Rat.zero_add, show ((0 + 1 : Nat) : Rat) = 1 from rfl, hone]
      exact Rat.le_refl
    | succ m ih =>
      have h := cutoffStep ((m+1 : Nat) : Rat) (Rat.natCast_pos.mpr (by omega))
      rw [partialSum, Rat.add_assoc]
      unfold cutoff
      rw [show m+2 = (m+1)+1 from rfl, Rat.natCast_add (m+1) 1]
      exact Rat.le_trans (Rat.add_le_add_left.mpr h) ih
  have h := stronger n
  have pos : 0 < 1 / ((n+1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.one_mul]
    exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))
  grind

section OrderedEntropy

variable {R : Type} [Lean.Grind.CommRing R]

/-- The rational comparison data needed for a non-rational entropy sequence.
The last field is one-sided approximation to arbitrary positive rational error. -/
structure RationalComparison (R : Type) [Lean.Grind.CommRing R] [LE R] where
  embed : Rat → R
  zero : embed 0 = 0
  add : ∀ x y, embed (x+y) = embed x + embed y
  order : ∀ x y, embed x ≤ embed y ↔ x ≤ y
  approx : ∀ (x : R) (ε : Rat), 0 < ε → ∃ q : Rat, x ≤ embed q ∧ embed q ≤ x + embed ε

/-- For H j = H_{W_j}/W_j and W_{j+1} = 2 W_j, this is I(W_j)/W_j. -/
def info (H : Nat → R) (j : Nat) : R := H j + H j - (H (j+1) + H (j+1))

/-- Sum over the first n normalized adjacent-block information terms. -/
def sumInfo (H : Nat → R) : Nat → R
  | 0 => 0
  | j + 1 => sumInfo H j + info H j

/-- The exact finite telescoping identity, with an explicit remainder. -/
theorem telescope (H : Nat → R) (n : Nat) :
    sumInfo H n + (H n + H n) = H 0 + H 0 := by
  induction n with
  | zero => rw [sumInfo]; grind
  | succ j ih => rw [sumInfo, info]; grind

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Convert the entropy drops to nonnegative rational majorants with a
uniform partial-sum bound. No convergence rate for normalized entropy is used. -/
theorem majorants (C : RationalComparison R) (H : Nat → R)
    (h0 : ∀ j, 0 ≤ H j) (decrease : ∀ j, H (j+1) ≤ H j) :
    ∃ a : Nat → Rat, (∀ j, 0 ≤ a j) ∧ (∀ j, info H j ≤ C.embed (a j)) ∧
      (∃ A, ∀ n, partialSum a n ≤ A) := by
  let q (j : Nat) := C.approx (info H j) (cutoff j) (cutoffPos j)
  let a (j : Nat) := Classical.choose (q j)
  have spec (j : Nat) : info H j ≤ C.embed (a j) ∧
      C.embed (a j) ≤ info H j + C.embed (cutoff j) := Classical.choose_spec (q j)
  refine ⟨a, ?_, fun j => (spec j).1, ?_⟩
  · intro j
    apply (C.order _ _).mp
    rw [C.zero]
    have hd := decrease j
    have hs := (spec j).1
    unfold info at hs
    grind
  · have approxSum (n : Nat) :
        C.embed (partialSum a n) ≤ sumInfo H n + C.embed (partialSum cutoff n) := by
      induction n with
      | zero => rw [partialSum, partialSum, sumInfo, C.zero]; grind
      | succ j ih =>
        rw [partialSum, partialSum, sumInfo, C.add, C.add]
        have step := (spec j).2
        grind
    obtain ⟨u, hu, _⟩ := C.approx (H 0 + H 0) 1 (by decide)
    refine ⟨u + 1, ?_⟩
    intro n
    apply (C.order _ _).mp
    rw [C.add]
    have hp := approxSum n
    have he := (C.order _ _).mpr (cutoffBound n)
    have ht := telescope H n
    have hn := h0 n
    grind

/-- Simultaneous inverse-square density and strict normalized-information
bounds at strictly increasing scales. The count and reciprocal sums are exact
rationals. The entropy drops belong to R, not to the rational approximation. -/
theorem goodScales (C : RationalComparison R) (H : Nat → R)
    (h0 : ∀ j, 0 ≤ H j) (decrease : ∀ j, H (j+1) ≤ H j)
    (A : Nat → Bool) (X : Nat → Nat)
    (hx : ∀ j, 0 < X j) (rise : ∀ j, X j < X (j+1)) (cover : ∀ j, X (j+1) ≤ 2 * X j)
    (diverge : ∀ B, ∃ n, B < partialSum (reciprocal A) n) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ∀ i, cutoff (f i) ≤ density A X (f i) ∧ 0 < density A X (f i) ∧
        info H (f i) < C.embed (density A X (f i) / ((i+1 : Nat) : Rat)) := by
  obtain ⟨a, ha, major, ba⟩ := majorants C H h0 decrease
  obtain ⟨f, increasing, selected⟩ := selectSubsequence a (density A X) cutoff ha
    (densityNonneg A X hx) (fun j => Rat.le_of_lt (cutoffPos j)) ba ⟨1, cutoffBound⟩
    (densityDiverges A X hx rise cover diverge)
  refine ⟨f, increasing, ?_⟩
  intro i
  obtain ⟨pass, strict, pos⟩ := selected i
  refine ⟨pass, pos, ?_⟩
  have rat : a (f i) < density A X (f i) / ((i+1 : Nat) : Rat) := by
    apply (Rat.lt_div_iff (Rat.natCast_pos.mpr (by omega))).mpr
    rw [Rat.mul_comm]
    exact strict
  have sep : ¬C.embed (density A X (f i) / ((i+1 : Nat) : Rat)) ≤ C.embed (a (f i)) :=
    fun h => (Rat.not_le.mpr rat) ((C.order _ _).mp h)
  have hi := major (f i)
  grind

/-- The formulation in the paper's original indices. After any given
starting index J ≥ 2 where the cover hypotheses hold, select f with
N_{f i}/X_{f i} ≥ 1/(f i)^2 and a_{f i} < b_{f i}/(i+1). -/
theorem eventualGoodScales (C : RationalComparison R) (H : Nat → R)
    (h0 : ∀ j, 0 ≤ H j) (decrease : ∀ j, H (j+1) ≤ H j)
    (A : Nat → Bool) (X : Nat → Nat) (J : Nat) (hJ : 2 ≤ J)
    (hx : ∀ j, J ≤ j → 0 < X j)
    (rise : ∀ j, J ≤ j → X j < X (j+1))
    (cover : ∀ j, J ≤ j → X (j+1) ≤ 2 * X j)
    (diverge : ∀ B, ∃ n, B < partialSum (reciprocal A) n) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ∀ i, J ≤ f i ∧ 1 / ((f i : Rat) * (f i : Rat)) ≤ density A X (f i) ∧
        0 < density A X (f i) ∧
        info H (f i) < C.embed (density A X (f i) / ((i+1 : Nat) : Rat)) := by
  obtain ⟨g, inc, hg⟩ := goodScales C (fun j => H (J+j))
    (fun j => h0 (J+j)) (fun j => decrease (J+j)) A (fun j => X (J+j))
    (fun j => hx _ (Nat.le_add_right J j)) (fun j => rise _ (Nat.le_add_right J j))
    (fun j => cover _ (Nat.le_add_right J j)) diverge
  refine ⟨fun i => J + g i, fun i j h => Nat.add_lt_add_left (inc i j h) J, ?_⟩
  intro i
  obtain ⟨pass, pos, bound⟩ := hg i
  refine ⟨Nat.le_add_right J (g i), Rat.le_trans ?_ pass, pos, bound⟩
  have p : 0 < ((g i + 2 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have le : ((g i+2 : Nat) : Rat) ≤ ((J+g i : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  exact inverseBound (Rat.mul_pos p p) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt p))
    (Rat.mul_le_mul_of_nonneg_right le Rat.natCast_nonneg))

end OrderedEntropy

/-- A concrete instance illustrating consistency of the comparison assumptions. -/
def rationalIdentity : RationalComparison Rat where
  embed := id
  zero := rfl
  add := fun _ _ => rfl
  order := fun _ _ => Iff.rfl
  approx := by
    intro x ε hε
    refine ⟨x, Rat.le_refl, ?_⟩
    change x ≤ x + ε
    grind

#print axioms telescope
#print axioms densityDiverges
#print axioms eventualGoodScales

end EntropyScales

