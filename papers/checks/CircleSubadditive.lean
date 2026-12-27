import CircleRefinement

/-!
# Stationary finite tables

A measurable shift preserving a probability measure gives the projection
to a later block. We recover both subadditivity inequalities from actual
finite partitions of the underlying space. Indexing all attainable atoms
also retains any attainable atom of measure zero.
-/

open MeasureTheory FiniteEntropy CircleArrays CircleDigits
noncomputable section
namespace CircleRefinement
variable {Ω Y Z : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → Y} {g : Ω → Z}

namespace Table

variable (T : Table μ f)

def key (x : Ω) := (T.covers x).choose

omit [IsProbabilityMeasure μ] in
theorem key_label (x : Ω) : T.label (T.key x) = f x := (T.covers x).choose_spec

omit [IsProbabilityMeasure μ] in
theorem key_eq (x y : Ω) : T.key x = T.key y ↔ f x = f y := by
  rw [← T.injective.eq_iff, T.key_label, T.key_label]

omit [IsProbabilityMeasure μ] in
theorem key_surj : Function.Surjective T.key := by
  intro i
  obtain ⟨x, hx⟩ := T.witness i
  exact ⟨x, T.injective ((T.key_label x).trans hx)⟩

variable (U : Table μ g) (φ : Ω → Ω)

/-- The prefix, suffix and output projections all satisfy this property.
The suffix uses stationarity, while the other two take φ to be the identity. -/
theorem factor (hm : Measurable φ) (inv : μ.map φ = μ)
    (det : ∀ x y, f x = f y → g (φ x) = g (φ y)) :
    ∃ P : Projection T.probs U.probs, ∀ x, P.f (T.key x) = U.key (φ x) := by
  choose s hs using T.key_surj
  let F := fun i => U.key (φ (s i))
  have hf (x : Ω) : F (T.key x) = U.key (φ x) :=
    (U.key_eq _ _).mpr (det _ _ ((T.key_eq _ _).mp (hs _)))
  refine ⟨⟨F, ?_⟩, hf⟩
  intro j
  have eq : (⋃ i ∈ Finset.univ.filter (fun i => F i = j), {x | f x = T.label i}) =
      φ ⁻¹' {x | g x = U.label j} := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨i, hi, hx⟩
      have hi' := T.injective ((T.key_label x).trans hx)
      rw [← hi', hf] at hi
      rw [← hi, U.key_label]
    · intro hx
      exact ⟨T.key x, (hf x).trans (U.injective ((U.key_label _).trans hx)),
        (T.key_label x).symm⟩
  rw [T.weight_sum, eq, U.weight, Measure.real_def, Measure.real_def,
    ← Measure.map_apply hm (U.measurable j), inv]

end Table

section Time

variable {Ys Zs : ℕ → Type} {F : ∀ l, Ω → Ys l} {G : ∀ l, Ω → Zs l}
  (T : ∀ n, Table μ (F n)) (U : ∀ n, Table μ (G n))
  (φ : Ω → Ω) (i n : ℕ)

def Separates (F : ∀ l, Ω → Ys l) (φ : Ω → Ω) (i n : ℕ) :=
  ∀ x y, F (i+n) x = F (i+n) y ↔ F i x = F i y ∧ F n (φ x) = F n (φ y)

theorem halves (hm : Measurable φ) (inv : μ.map φ = μ)
    (sep : Separates F φ i n) :
    ∃ P : ShannonLimit.Pairing (T (i+n)).probs (T i).probs (T n).probs,
      (∀ x, P.left.f ((T (i+n)).key x) = (T i).key x) ∧
      (∀ x, P.right.f ((T (i+n)).key x) = (T n).key (φ x)) := by
  obtain ⟨L, hl⟩ := (T (i+n)).factor (T i) id measurable_id Measure.map_id
    (fun x y h => ((sep x y).mp h).1)
  obtain ⟨R, hr⟩ := (T (i+n)).factor (T n) φ hm inv
    (fun x y h => ((sep x y).mp h).2)
  refine ⟨⟨L, R, ?_, (T (i+n)).unit⟩, hl, hr⟩
  intro j k e
  obtain ⟨x, rfl⟩ := (T (i+n)).key_surj j
  obtain ⟨y, rfl⟩ := (T (i+n)).key_surj k
  simp only [hl, hr, Prod.mk.injEq, Table.key_eq, id_eq] at e
  exact ((T (i+n)).key_eq _ _).mpr ((sep x y).mpr e)

theorem timeSplit (hm : Measurable φ) (inv : μ.map φ = μ)
    (sf : Separates F φ i n) (sg : Separates G φ i n)
    (drop : ∀ l x y, F l x = F l y → G l x = G l y) :
    Nonempty (Split (T (i+n)).probs (U (i+n)).probs (T i).probs (U i).probs
      (T n).probs (U n).probs) := by
  obtain ⟨L, hl, hr⟩ := halves T φ i n hm inv sf
  obtain ⟨K, kl, kr⟩ := halves U φ i n hm inv sg
  obtain ⟨A, hA⟩ := (T (i+n)).factor (U (i+n)) id measurable_id Measure.map_id (drop _)
  obtain ⟨B, hB⟩ := (T i).factor (U i) id measurable_id Measure.map_id (drop _)
  obtain ⟨C, hC⟩ := (T n).factor (U n) id measurable_id Measure.map_id (drop _)
  refine ⟨⟨L.left, L.right, A, B, C, K.left, K.right, ?_, ?_, L.jointly⟩⟩
  · intro j
    obtain ⟨x, rfl⟩ := (T (i+n)).key_surj j
    rw [hl, hB, hA, kl]
  · intro j
    obtain ⟨x, rfl⟩ := (T (i+n)).key_surj j
    rw [hr, hC, hA, kr]
    rfl

end Time

variable {a : ℕ} (ha : 2 ≤ a) (m : ℕ)

def move (ha : 2 ≤ a) (w : Sample a) : Sample a :=
  ⟨advance w.val, support_advance ha w.property⟩

def step (ha : 2 ≤ a) : ℕ → Sample a → Sample a
  | 0 => id
  | i+1 => move ha ∘ step ha i

theorem measurable_move : Measurable (move ha) :=
  (measurable_advance.comp measurable_subtypeVal).subtype_mk

theorem measurable_step (i : ℕ) : Measurable (step ha i) := by
  induction i with
  | zero => exact measurable_id
  | succ i ih => exact (measurable_move ha).comp ih

theorem step_digits (i : ℕ) (w : Sample a) (j k : ℕ) :
    (step ha i w).val.1 j k = w.val.1 j (k+i) ∧
    (step ha i w).val.2 j k = w.val.2 j (k+i) := by
  induction i generalizing k with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have e := ih (k+1)
    rw [show k+1+i = k+(i+1) from by omega] at e
    exact e

variable {ν : Measure (Sample a)}

theorem stationary_step (inv : ν.map (move ha) = ν) (i : ℕ) :
    ν.map (step ha i) = ν := by
  induction i with
  | zero => exact Measure.map_id
  | succ i ih =>
    rw [step, ← Measure.map_map (measurable_move ha) (measurable_step ha i), ih, inv]

def out (m n : ℕ) (w : Sample a) := symbol n (w.val.2 m)

include ha in
theorem measurable_out (n : ℕ) : Measurable (out (a := a) m n) :=
  (continuous_symbol ha n).measurable.comp (measurable_subtypeVal.snd.eval (a := m))

include ha in
theorem symbol_eq (n : ℕ) (x y : SymbolicCarries.Digits a) :
    symbol n x = symbol n y ↔ ∀ k < n, x k = y k := by
  rw [← Fin.val_injective.eq_iff]
  exact SymbolicCarries.trunc_eq_iff ha x y n

include ha in
theorem split_symbol {x y u v : SymbolicCarries.Digits a} (i n : ℕ)
    (hx : ∀ k, u k = x (k+i)) (hy : ∀ k, v k = y (k+i)) :
    symbol (i+n) x = symbol (i+n) y ↔ symbol i x = symbol i y ∧ symbol n u = symbol n v := by
  rw [symbol_eq ha, symbol_eq ha, symbol_eq ha]
  constructor
  · intro h
    refine ⟨fun k hk => h k (by omega), ?_⟩
    intro k hk
    rw [hx, hy, h _ (by omega)]
  · rintro ⟨l, r⟩ k hk
    by_cases h : k < i
    · exact l _ h
    · have e := r (k-i) (by omega)
      rwa [hx, hy, Nat.sub_add_cancel (by omega)] at e

theorem split_input (i n : ℕ) :
    Separates (input (a := a) m) (step ha i) i n := by
  intro x y
  rw [funext_iff, funext_iff, funext_iff]
  have eq (j : Fin (m+1)) : input m (i+n) x j = input m (i+n) y j ↔
      input m i x j = input m i y j ∧ input m n (step ha i x) j = input m n (step ha i y) j :=
    split_symbol ha i n (fun k => (step_digits ha i x j.val k).1)
      (fun k => (step_digits ha i y j.val k).1)
  exact ⟨fun h => ⟨fun j => ((eq j).mp (h j)).1, fun j => ((eq j).mp (h j)).2⟩,
    fun h j => (eq j).mpr ⟨h.1 j, h.2 j⟩⟩

theorem split_out (i n : ℕ) :
    Separates (out (a := a) m) (step ha i) i n :=
  fun x y => split_symbol ha i n (fun k => (step_digits ha i x m k).2)
    (fun k => (step_digits ha i y m k).2)

theorem split_joint (i n : ℕ) :
    Separates (joint (a := a) m) (step ha i) i n := by
  intro x y
  have e (l : ℕ) (v w : Sample a) :
      joint m l v = joint m l w ↔ input m l v = input m l w ∧ out m l v = out m l w :=
    by simp only [joint, out, Prod.mk.injEq]
  rw [e, e, e, split_input ha m i n x y, split_out ha m i n x y]
  tauto

variable [IsProbabilityMeasure ν]

def outputRow (ν : Measure (Sample a)) [IsProbabilityMeasure ν] (ha : 2 ≤ a) (m n : ℕ) :=
  (enumerate ν (measurable_out ha m n)).probs

theorem conditional_bound (inv : ν.map (move ha) = ν) (i n : ℕ) :
    let H := CylinderSpace.mass (ShannonTerm.term a)
    let c := fun l => H (fine ν ha m l) - H (outputRow ν ha m l)
    c (i+n) ≤ c i + c n := by
  let T := fun l => enumerate ν (measurable_joint ha m l)
  let U := fun l => enumerate ν (measurable_out ha m l)
  obtain ⟨S⟩ := timeSplit T U (step ha i) i n (measurable_step ha i)
    (stationary_step ha inv i) (split_joint ha m i n) (split_out ha m i n)
    (fun _ _ _ h => congrArg Prod.snd h)
  exact S.conditional a ha (T _).unit

theorem input_bound (inv : ν.map (move ha) = ν) (i n : ℕ) :
    let H := CylinderSpace.mass (ShannonTerm.term a)
    H (coarse ν ha m (i+n)) ≤ H (coarse ν ha m i) + H (coarse ν ha m n) := by
  obtain ⟨P, _⟩ := halves (fun l => enumerate ν (measurable_input ha m l))
    (step ha i) i n (measurable_step ha i) (stationary_step ha inv i) (split_input ha m i n)
  exact P.bound ha

theorem output_bound (inv : ν.map (move ha) = ν) (i n : ℕ) :
    let H := CylinderSpace.mass (ShannonTerm.term a)
    H (outputRow ν ha m (i+n)) ≤ H (outputRow ν ha m i) + H (outputRow ν ha m n) := by
  obtain ⟨P, _⟩ := halves (fun l => enumerate ν (measurable_out ha m l))
    (step ha i) i n (measurable_step ha i) (stationary_step ha inv i) (split_out ha m i n)
  exact P.bound ha

theorem stationary_lift (law : Measure Inputs) (inv : law.map (transform a) = law) :
    (law.map (sampleLift ha)).map (move ha) = law.map (sampleLift ha) := by
  have h : move ha ∘ sampleLift ha = sampleLift ha ∘ transform a :=
    funext fun x => Subtype.ext (lift_transform ha x)
  rw [Measure.map_map (measurable_move ha) (measurable_sampleLift ha), h,
    ← Measure.map_map (measurable_sampleLift ha) (measurable_transform a), inv]

#print axioms Table.factor
#print axioms halves
#print axioms timeSplit
#print axioms stationary_step
#print axioms split_joint
#print axioms conditional_bound
#print axioms input_bound
#print axioms output_bound
#print axioms stationary_lift
end CircleRefinement
