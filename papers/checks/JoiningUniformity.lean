import Std

/-!
# Uniform entropy thresholds for a fixed family of marginals

The abstract argument below works on any space of joinings J, with values in
any linearly ordered type V. In the application, use normalized entropy,
index m for the first m+1 inputs and index n for blocks of length n+1.

We prove the sign change from conditional block entropy to output entropy,
the compactness argument yielding one threshold for all joinings, and the
transfer to an essential infimum over components. The topology and the
finite-subcover property are explicit. No particular space of measures is
constructed here. Compactness of the digit laws, the entropy identities,
openness for finite blocks, the joining theorem, and the identification of
dimension by ergodic decomposition are mathematical inputs.
-/

namespace JoiningUniformity

/-- Open sets, with arbitrary unions indexed by small types. -/
structure Topology (J : Type) where
  IsOpen : (J → Prop) → Prop
  full : IsOpen (fun _ => True)
  inter : ∀ U W, IsOpen U → IsOpen W → IsOpen (fun j => U j ∧ W j)
  union : ∀ {I : Type} (U : I → J → Prop),
    (∀ i, IsOpen (U i)) → IsOpen (fun j => ∃ i, U i j)

variable {J : Type} {V : Type} [LE V] [LT V]

/-- Every indexed open cover admits a finite subcover. -/
def Compact (T : Topology J) : Prop :=
  ∀ {I : Type} (U : I → J → Prop), (∀ i, T.IsOpen (U i)) →
    (∀ j, ∃ i, U i j) → ∃ indices : List I, ∀ j, ∃ i, i ∈ indices ∧ U i j

def LowerSemicontinuous (T : Topology J) (f : J → V) : Prop :=
  ∀ t, T.IsOpen (fun j => t < f j)

def IsSupremum (a : Nat → V) (s : V) : Prop :=
  (∀ n, a n ≤ s) ∧ ∀ b, (∀ n, a n ≤ b) → s ≤ b

def IsInfimum (a : Nat → V) (s : V) : Prop :=
  (∀ n, s ≤ a n) ∧ ∀ b, (∀ n, b ≤ a n) → b ≤ s

section Ordered

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

/-- Strict inequality at a supremum is witnessed by one term. -/
theorem lt_supremum_iff {a : Nat → V} {s t : V} (hs : IsSupremum a s) :
    t < s ↔ ∃ n, t < a n := by
  constructor
  · intro ht
    apply Classical.byContradiction
    intro h
    exact Std.not_le_of_gt ht (hs.2 t (fun n => Std.not_lt.mp (fun hn => h ⟨n, hn⟩)))
  · rintro ⟨n, hn⟩
    exact Std.lt_of_lt_of_le hn (hs.1 n)

/-- The strict superlevel set is a union of open finite-block tests. -/
theorem lsc_of_block_supremum {T : Topology J} {f : J → V} {b : Nat → J → V}
    (blocks : ∀ n, LowerSemicontinuous T (b n))
    (supremum : ∀ j, IsSupremum (fun n => b n j) (f j)) :
    LowerSemicontinuous T f := by
  intro t
  have eq : (fun j => t < f j) = (fun j => ∃ n, t < b n j) :=
    funext (fun j => propext (lt_supremum_iff (supremum j)))
  rw [eq]
  exact T.union (fun n j => t < b n j) (fun n => blocks n t)

end Ordered

/-- On the real line the intended map is x ↦ C - x, with C fixed for a
given number of inputs. -/
structure Complement (V : Type) [LE V] where
  apply : V → V
  reverse : ∀ {x y}, x ≤ y → apply y ≤ apply x
  twice : ∀ x, apply (apply x) = x

omit [LT V] in
theorem Complement.reflect (c : Complement V) {x y : V} :
    c.apply x ≤ c.apply y ↔ y ≤ x := by
  constructor
  · intro h
    have h' := c.reverse h
    rw [c.twice, c.twice] at h'
    exact h'
  · exact c.reverse

theorem Complement.exchange [Std.LawfulOrderLT V] (c : Complement V) (t x : V) :
    t < c.apply x ↔ x < c.apply t := by
  rw [Std.lt_iff_le_and_not_ge, Std.lt_iff_le_and_not_ge]
  have left : t ≤ c.apply x ↔ x ≤ c.apply t := by
    simpa only [c.twice] using (c.reflect (x := c.apply t) (y := x))
  have right : c.apply x ≤ t ↔ c.apply t ≤ x := by
    simpa only [c.twice] using (c.reflect (x := x) (y := c.apply t))
  rw [left, right]

omit [LT V] in
/-- Complementing the greatest lower bound gives the least upper bound. -/
theorem Complement.supremum (c : Complement V) {a : Nat → V} {s : V}
    (infimum : IsInfimum a s) :
    IsSupremum (fun n => c.apply (a n)) (c.apply s) := by
  refine ⟨fun n => c.reverse (infimum.1 n), ?_⟩
  intro b hb
  have lower : c.apply b ≤ s := by
    apply infimum.2
    intro n
    have h := c.reverse (hb n)
    rw [c.twice] at h
    exact h
  have h := c.reverse lower
  rw [c.twice] at h
  exact h

/-- For fixed m, the joint entropy is constant. The rate conditioned on the
output is the infimum of the normalized finite conditional block entropies. -/
structure BlockData (T : Topology J) (output : Nat → J → V) where
  block : Nat → Nat → J → V
  relative : Nat → J → V
  jointMinus : Nat → Complement V
  sublevel : ∀ m n t, T.IsOpen (fun j => block m n j < t)
  rate : ∀ m j, IsInfimum (fun n => block m n j) (relative m j)
  chain : ∀ m j, output m j = (jointMinus m).apply (relative m j)

variable {T : Topology J} {output : Nat → J → V}

theorem output_lsc [Std.IsLinearOrder V] [Std.LawfulOrderLT V]
    (data : BlockData T output) (m : Nat) : LowerSemicontinuous T (output m) := by
  let c := data.jointMinus m
  apply lsc_of_block_supremum (b := fun n j => c.apply (data.block m n j))
  · intro n t
    have eq : (fun j => t < c.apply (data.block m n j)) =
        (fun j => data.block m n j < c.apply t) :=
      funext (fun j => propext (c.exchange t (data.block m n j)))
    rw [eq]
    exact data.sublevel m n (c.apply t)
  · intro j
    rw [data.chain m j]
    exact c.supremum (data.rate m j)

private theorem finite_bound (indices : List Nat) :
    ∃ N, ∀ i, i ∈ indices → i ≤ N := by
  induction indices with
  | nil => exact ⟨0, fun i hi => False.elim ((List.mem_nil_iff i).mp hi)⟩
  | cons a rest ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max a N, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with h | h
    · subst i
      exact Nat.le_max_left a N
    · exact Nat.le_trans (hN i h) (Nat.le_max_right a N)

/-- The finite subcover may depend on the threshold but is chosen before j. -/
theorem nested_cover_uniform (compact : Compact T) (U : Nat → J → Prop)
    (opens : ∀ m, T.IsOpen (U m))
    (nested : ∀ m j, U m j → U (m+1) j)
    (cover : ∀ j, ∃ m, U m j) :
    ∃ N, ∀ m, N ≤ m → ∀ j, U m j := by
  obtain ⟨indices, chosen⟩ := compact U opens cover
  obtain ⟨N, bound⟩ := finite_bound indices
  refine ⟨N, ?_⟩
  intro m hm j
  obtain ⟨i, hi, hU⟩ := chosen j
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (bound i hi) hm)
  rw [hk]
  clear hk hm m
  induction k with
  | zero => exact hU
  | succ k ih => exact nested (i+k) j ih

section Thresholds

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V] {limit : V}

/-- Pointwise threshold crossing and monotonicity are the two inputs from
the joining theorem. Neither hypothesis supplies a uniform index. -/
theorem uniform_threshold (compact : Compact T) (data : BlockData T output)
    (mono : ∀ m j, output m j ≤ output (m+1) j)
    (pointwise : ∀ j t, t < limit → ∃ m, t < output m j)
    (t : V) (ht : t < limit) :
    ∃ N, ∀ m, N ≤ m → ∀ j, t < output m j := by
  apply nested_cover_uniform compact (fun m j => t < output m j)
  · exact fun m => output_lsc data m t
  · exact fun m j h => Std.lt_of_lt_of_le h (mono m j)
  · exact fun j => pointwise j t ht

end Thresholds

variable {Θ : Type}

/-- A lower bound outside an exceptional set declared null by the component
law. We do not need closure under unions because one common exception is given. -/
def AELowerBound (Null : (Θ → Prop) → Prop) (f : Θ → V) (b : V) : Prop :=
  ∃ E, Null E ∧ ∀ θ, ¬ E θ → b ≤ f θ

def IsEssentialInfimum (Null : (Θ → Prop) → Prop) (f : Θ → V) (d : V) : Prop :=
  AELowerBound Null f d ∧ ∀ b, AELowerBound Null f b → b ≤ d

/-- Apply one uniform bound to all the component factors. For the application,
the common null set is obtained separately by countable intersection of
full-measure sets of good finite projections. The dimension formula is input. -/
theorem component_threshold [Std.IsLinearOrder V] [Std.LawfulOrderLT V]
    {limit : V} (compact : Compact T) (data : BlockData T output)
    (mono : ∀ m j, output m j ≤ output (m+1) j)
    (pointwise : ∀ j t, t < limit → ∃ m, t < output m j)
    (Null : (Θ → Prop) → Prop) (E : Θ → Prop) (nullE : Null E)
    (factor : Nat → Θ → V) (dim : Nat → V)
    (lift : ∀ θ, ¬ E θ → ∃ j, ∀ m, factor m θ = output m j)
    (formula : ∀ m, IsEssentialInfimum Null (factor m) (dim m))
    (t : V) (ht : t < limit) :
    ∃ N, ∀ m, N ≤ m → t ≤ dim m := by
  obtain ⟨N, hN⟩ := uniform_threshold compact data mono pointwise t ht
  refine ⟨N, ?_⟩
  intro m hm
  apply (formula m).2
  refine ⟨E, nullE, ?_⟩
  intro θ hθ
  obtain ⟨j, agrees⟩ := lift θ hθ
  rw [agrees m]
  exact Std.le_of_lt (hN m hm j)

#print axioms output_lsc
#print axioms nested_cover_uniform
#print axioms uniform_threshold
#print axioms component_threshold

end JoiningUniformity
