import JoiningUniformity

/-!
# From component projections to convergence of the lower dimension

The application is Sections 1 to 3 of the paper. An index m counts m+1
coordinates. Values are normalized by log a, so the target is 1.

The ambient space A contains coded invariant laws satisfying the sum
constraints, before imposing the prescribed marginals or full entropy.
The component map into A may have exceptional values. We prove membership
in the joining subtype almost everywhere from separate marginal statements
and the mean entropy identity for each finite projection.

This file treats integration, digit coding, compactness, finite-block
entropy identities, the pointwise joining theorem and the ergodic
decomposition formula as explicit inputs. It uses abstract ordered values
and the null sets of the component distributions. It does not construct
invariant probability measures, a Haar measure, or Hausdorff dimension.
-/

namespace ComponentLimit

open JoiningUniformity

/-- Null sets of a nonzero probability measure, allowing arbitrary subsets
of null sets. Only the listed closure properties are needed. -/
structure NullIdeal (Θ : Type) where
  null : (Θ → Prop) → Prop
  empty : null (fun _ => False)
  proper : ¬null (fun _ => True)
  smaller : ∀ {E F : Θ → Prop}, null F → (∀ θ, E θ → F θ) → null E
  countable : ∀ F : Nat → Θ → Prop, (∀ i, null (F i)) → null (fun θ => ∃ i, F i θ)

variable {Θ A Λ V : Type}

def AE (μ : NullIdeal Θ) (P : Θ → Prop) : Prop :=
  μ.null (fun θ => ¬P θ)

section Exceptions

variable {μ : NullIdeal Θ} {P Q : Θ → Prop}

theorem AE.mono (h : AE μ P) (step : ∀ θ, P θ → Q θ) : AE μ Q :=
  μ.smaller h (fun θ hn hp => hn (step θ hp))

theorem ae_all {F : Nat → Θ → Prop} (h : ∀ i, AE μ (F i)) :
    AE μ (fun θ => ∀ i, F i θ) :=
  μ.smaller (μ.countable (fun i θ => ¬ F i θ) h) (fun _ hn => Classical.not_forall.mp hn)

theorem AE.and (hP : AE μ P) (hQ : AE μ Q) : AE μ (fun θ => P θ ∧ Q θ) := by
  let F : Nat → Θ → Prop
    | 0 => P
    | _+1 => Q
  have h : ∀ i, AE μ (F i) := by
    intro i
    cases i with
    | zero => exact hP
    | succ _ => exact hQ
  exact (ae_all h).mono (fun _ hall => ⟨hall 0, hall 1⟩)

theorem AE.exists_point (h : AE μ P) : ∃ θ, P θ := by
  apply Classical.byContradiction
  intro hnone
  exact μ.proper (μ.smaller h (fun θ _ hp => hnone ⟨θ, hp⟩))

end Exceptions

section Distribution

variable [LE V]

theorem lower_bound_iff {μ : NullIdeal Θ} {f : Θ → V} {b : V} :
    AELowerBound μ.null f b ↔ AE μ (fun θ => b ≤ f θ) := by
  constructor
  · rintro ⟨E, hE, h⟩
    exact μ.smaller hE (fun θ hn => Classical.byContradiction (fun he => hn (h θ he)))
  · intro h
    exact ⟨fun θ => ¬ b ≤ f θ, h, fun _ => Classical.not_not.mp⟩

/-- Pull the essential infimum back to the original component space.
Only nullity of measurable strict sublevel events is compared, so no
injectivity of the map to sum laws is required. -/
theorem pullback_essential_infimum {μ : NullIdeal Θ} {ν : NullIdeal Λ}
    (g : Θ → Λ) (f : Λ → V) {d : V}
    (push : ∀ b, ν.null (fun x => ¬ b ≤ f x) ↔ μ.null (fun θ => ¬ b ≤ f (g θ)))
    (formula : IsEssentialInfimum ν.null f d) :
    IsEssentialInfimum μ.null (fun θ => f (g θ)) d := by
  constructor
  · exact lower_bound_iff.mpr ((push d).mp (lower_bound_iff.mp formula.1))
  · intro b hb
    exact formula.2 b (lower_bound_iff.mpr ((push b).mpr (lower_bound_iff.mp hb)))

end Distribution

/-- The properties of means used below. HasMean includes integrability.
The reflection law is required only for the prescribed affine reflections
x ↦ Cₘ − x. The band implication is the usual positive lower estimate
for the integral of a nonnegative function on a set of positive measure.
For real values one can take the positive levels 1/(n+1). -/
structure Averages (μ : NullIdeal Θ) [LE V] [LT V] (zero : V)
    (reflect : Nat → JoiningUniformity.Complement V) where
  HasMean : (Θ → V) → V → Prop
  reflected : ∀ m f v, HasMean f v →
    HasMean (fun θ => (reflect m).apply (f θ)) ((reflect m).apply v)
  positive_band : ∀ f v t, HasMean f v → AE μ (fun θ => zero ≤ f θ) →
    zero < t → ¬μ.null (fun θ => t ≤ f θ) → zero < v
  level : Nat → V
  positive : ∀ i, zero < level i
  small : ∀ x, zero < x → ∃ i, level i ≤ x

section Defects

variable [LE V] [LT V] [Std.LawfulOrderLT V]
  {μ : NullIdeal Θ} {zero : V} {reflect : Nat → JoiningUniformity.Complement V}

/-- A nonnegative function of mean zero vanishes almost everywhere.
All its positive levels are contained in one countable union of null sets. -/
theorem zero_mean [Std.IsLinearOrder V] (avg : Averages μ zero reflect)
    {f : Θ → V} (nonneg : AE μ (fun θ => zero ≤ f θ))
    (mean : avg.HasMean f zero) : AE μ (fun θ => f θ = zero) := by
  have bands : ∀ i, μ.null (fun θ => avg.level i ≤ f θ) := by
    intro i
    apply Classical.byContradiction
    intro hn
    have h := avg.positive_band f zero _ mean nonneg (avg.positive i) hn
    exact Std.not_le_of_gt h (Std.IsPreorder.le_refl zero)
  have noBand : AE μ (fun θ => ¬ ∃ i, avg.level i ≤ f θ) :=
    μ.smaller (μ.countable (fun i θ => avg.level i ≤ f θ) bands)
      (fun _ hn => Classical.not_not.mp hn)
  apply (nonneg.and noBand).mono
  intro θ hθ
  have hle : f θ ≤ zero := Std.not_lt.mp (fun h => hθ.2 (avg.small _ h))
  exact Std.IsPartialOrder.le_antisymm _ _ hle hθ.1

/-- Equality of a mean to an almost sure upper bound forces equality
almost everywhere, by applying the preceding lemma to Cₘ − f. -/
theorem saturates [Std.IsLinearOrder V] (avg : Averages μ zero reflect)
    (m : Nat) {f : Θ → V} {cap : V} (center : (reflect m).apply cap = zero)
    (upper : AE μ (fun θ => f θ ≤ cap)) (mean : avg.HasMean f cap) :
    AE μ (fun θ => f θ = cap) := by
  let defect := fun θ => (reflect m).apply (f θ)
  have nonneg : AE μ (fun θ => zero ≤ defect θ) := by
    apply upper.mono
    intro θ h
    rw [← center]
    exact (reflect m).reverse h
  have centered : avg.HasMean defect zero := by
    simpa only [center] using avg.reflected m f cap mean
  apply (zero_mean avg nonneg centered).mono
  intro θ h
  have eq : (reflect m).apply (f θ) = (reflect m).apply cap := h.trans center.symm
  simpa only [JoiningUniformity.Complement.twice] using congrArg (reflect m).apply eq

end Defects

/-- A raw component has a sequence of marginal tests and finite-prefix
entropy values. The subadditive upper bound uses just the relevant prefix.
The map sumLaw takes a raw component to its projected circle law. -/
structure System (A Λ V : Type) [LE V] where
  marginal : Nat → A → Prop
  prefixEntropy : Nat → A → V
  cap : Nat → V
  subadditive : ∀ m x, (∀ i, i ≤ m → marginal i x) → prefixEntropy m x ≤ cap m
  sumLaw : Nat → A → Λ
  entropy : Λ → V

namespace System

variable [LE V] (S : System A Λ V)

def Eligible (x : A) : Prop :=
  (∀ i, S.marginal i x) ∧ (∀ m, S.prefixEntropy m x = S.cap m)

abbrev Joining := { x : A // S.Eligible x }

def output (m : Nat) (j : S.Joining) : V := S.entropy (S.sumLaw m j.val)

variable [LT V] {μ : NullIdeal Θ} {zero : V} {reflect : Nat → JoiningUniformity.Complement V}

/-- No single exceptional set for the product decomposition is assumed.
The countable intersections include all marginals and all prefix lengths. -/
theorem eligible_ae [Std.IsLinearOrder V] [Std.LawfulOrderLT V]
    (avg : Averages μ zero reflect) (center : ∀ m, (reflect m).apply (S.cap m) = zero)
    (code : Θ → A) (marginals : ∀ i, AE μ (fun θ => S.marginal i (code θ)))
    (means : ∀ m, avg.HasMean (fun θ => S.prefixEntropy m (code θ)) (S.cap m)) :
    AE μ (fun θ => S.Eligible (code θ)) := by
  have allMarginals := ae_all marginals
  have full : ∀ m, AE μ (fun θ => S.prefixEntropy m (code θ) = S.cap m) := by
    intro m
    apply saturates avg m (center m) _ (means m)
    exact allMarginals.mono (fun θ h => S.subadditive m (code θ) (fun i _ => h i))
  exact allMarginals.and (ae_all full)

end System

/- The rest of the argument uses only order, including orders with gaps. -/

variable [LE V] [LT V]

/-- Convergence in the order topology, expressed by its two families of
open rays. This also works when the limit is an endpoint. -/
def OrderLimit (sequence : Nat → V) (limit : V) : Prop :=
  (∀ a, a < limit → ∃ N, ∀ m, N ≤ m → a < sequence m) ∧
  (∀ b, limit < b → ∃ N, ∀ m, N ≤ m → sequence m < b)

section Limits

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

theorem bound_of_monotone_limit {f : Nat → V} {limit : V}
    (mono : ∀ m, f m ≤ f (m+1)) (conv : OrderLimit f limit) (m : Nat) :
    f m ≤ limit := by
  apply Std.not_lt.mp
  intro above
  obtain ⟨N, below⟩ := conv.2 (f m) above
  have later : ∀ k, f m ≤ f (m+k) := by
    intro k
    induction k with
    | zero => exact Std.IsPreorder.le_refl _
    | succ k ih => exact Std.le_trans ih (mono (m+k))
  exact Std.not_le_of_gt (below (m+N) (Nat.le_add_left N m)) (later N)

/-- Choose a test threshold t and a weak lower bound c strictly above a.
If no intermediate value exists, crossing a already forces the limit. -/
theorem strict_test {a limit : V} (ha : a < limit) :
    ∃ t c, t < limit ∧ a < c ∧ ∀ x, t < x → c ≤ x := by
  by_cases h : ∃ b, a < b ∧ b < limit
  · obtain ⟨b, h₁, h₂⟩ := h
    exact ⟨b, b, h₂, h₁, fun _ hx => Std.le_of_lt hx⟩
  · exact ⟨a, limit, ha, ha, fun x hx => Std.not_lt.mp (fun hl => h ⟨x, hx, hl⟩)⟩

/-- Convergence of the lower dimensions of the convolution powers,
conditional on the specified analytic and ergodic inputs. The projected
component law is used through nullity of entropy sublevel events only.
Neither eligibility of the raw component almost surely nor any uniform
convergence or bound on the dimensions appears as a hypothesis. -/
theorem component_limit (S : System A Λ V) {T : Topology S.Joining}
    (compact : Compact T) (blocks : BlockData T S.output)
    {limit zero : V} (mono : ∀ m j, S.output m j ≤ S.output (m+1) j)
    (pointwise : ∀ j, OrderLimit (fun m => S.output m j) limit)
    {μ : NullIdeal Θ} (avg : Averages μ zero blocks.jointMinus)
    (center : ∀ m, (blocks.jointMinus m).apply (S.cap m) = zero)
    (code : Θ → A) (marginals : ∀ i, AE μ (fun θ => S.marginal i (code θ)))
    (means : ∀ m, avg.HasMean (fun θ => S.prefixEntropy m (code θ)) (S.cap m))
    (projected : Nat → NullIdeal Λ)
    (push : ∀ m b, (projected m).null (fun l => ¬ b ≤ S.entropy l) ↔
      μ.null (fun θ => ¬ b ≤ S.entropy (S.sumLaw m (code θ))))
    (dim : Nat → V)
    (formula : ∀ m, IsEssentialInfimum (projected m).null S.entropy (dim m)) :
    OrderLimit dim limit := by
  have good := S.eligible_ae avg center code marginals means
  have pulled : ∀ m, IsEssentialInfimum μ.null
      (fun θ => S.entropy (S.sumLaw m (code θ))) (dim m) :=
    fun m => pullback_essential_infimum (fun θ => S.sumLaw m (code θ))
      S.entropy (push m) (formula m)
  constructor
  · intro a ha
    obtain ⟨t, c, ht, hac, step⟩ := strict_test ha
    have crossing : ∀ j t, t < limit → ∃ m, t < S.output m j := by
      intro j t h
      obtain ⟨N, hN⟩ := (pointwise j).1 t h
      exact ⟨N, hN N (Nat.le_refl N)⟩
    obtain ⟨N, all⟩ := uniform_threshold compact blocks mono crossing t ht
    refine ⟨N, ?_⟩
    intro m hm
    apply Std.lt_of_lt_of_le hac
    apply (pulled m).2 c
    apply lower_bound_iff.mpr
    exact good.mono (fun θ hθ => step _ (all m hm ⟨code θ, hθ⟩))
  · intro b hb
    refine ⟨0, ?_⟩
    intro m _
    have lower := lower_bound_iff.mp (pulled m).1
    obtain ⟨θ, hθ, hd⟩ := (good.and lower).exists_point
    let j : S.Joining := ⟨code θ, hθ⟩
    have cap : S.output m j ≤ limit :=
      bound_of_monotone_limit (fun i => mono i j) (pointwise j) m
    exact Std.lt_of_le_of_lt (Std.le_trans hd cap) hb

end Limits

#print axioms zero_mean
#print axioms System.eligible_ae
#print axioms pullback_essential_infimum
#print axioms component_limit

end ComponentLimit
