import ComponentLimit

/-!
# Conditional entropy from finite blocks

Block lengths n in this file are literal. Only lengths n > 0 are used in
inequalities and in the infimum. The joining index m still means m+1 inputs.
Entropies may be expressed in units of log a throughout.

The ordered additive group needs division by positive integers and the
Archimedean property. These suffice to prove that a fixed carry error
vanishes on division by n. We then recover the conditional rate from the
finite chain rule, and its infimum formula by subadditivity along multiples.
We assume convergence only for the input and output block rates.

The finite entropy facts, compact model and measure-theoretic input to the
component theorem are hypotheses. No entropy function on measures or
specific dynamical system is constructed here.
-/

namespace RateBlocks

open Lean.Grind
open JoiningUniformity
open ComponentLimit

variable {V J : Type} [LE V] [LT V] [IntModule V]

/-- For real values choose avg n x = x / n. Its value at zero is irrelevant. -/
structure Arithmetic (V : Type) [LE V] [LT V] [IntModule V] where
  avg : Nat → V → V
  scale : ∀ n, 0 < n → ∀ x, n • avg n x = x
  arch : ∀ d : V, 0 < d → ∀ C : V, ∃ k : Nat, C < k • d

namespace Arithmetic

variable (R : Arithmetic V)

def rate (H : Nat → V) (n : Nat) : V := R.avg n (H n)

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V] [OrderedAdd V]

theorem scale_lt {n : Nat} (hn : 0 < n) {x y : V} :
    n • x < n • y ↔ x < y := by
  constructor
  · intro h
    exact Std.not_le.mp (fun hle => Std.not_le_of_gt h (OrderedAdd.nsmul_le_nsmul hle))
  · intro h
    exact (OrderedAdd.nsmul_lt_nsmul_iff n h).mpr hn

theorem scale_le {n : Nat} (hn : 0 < n) {x y : V} :
    n • x ≤ n • y ↔ x ≤ y := by
  rw [← Std.not_lt, ← Std.not_lt, scale_lt hn]

theorem scale_eq {n : Nat} (hn : 0 < n) {x y : V} (h : n • x = n • y) : x = y :=
  Std.le_antisymm ((scale_le hn).mp (Std.le_of_eq h)) ((scale_le hn).mp (Std.le_of_eq h.symm))

theorem avg_lt_iff {n : Nat} (hn : 0 < n) (x t : V) : R.avg n x < t ↔ x < n • t := by
  rw [← scale_lt hn, R.scale n hn]

include R

theorem midpoint {a b : V} (h : a < b) : ∃ t, a < t ∧ t < b := by
  have ht := R.scale 2 (by decide) (a+b)
  refine ⟨R.avg 2 (a+b), ?_, ?_⟩
  · apply (scale_lt (n := 2) (by decide)).mp
    rw [ht, NatModule.add_one_nsmul, NatModule.one_nsmul]
    exact (OrderedAdd.add_lt_right_iff a).mp h
  · apply (scale_lt (n := 2) (by decide)).mp
    rw [ht, NatModule.add_one_nsmul, NatModule.one_nsmul]
    exact (OrderedAdd.add_lt_left_iff b).mp h

/-- A fixed error is eventually smaller than n times any positive gap. -/
theorem absorb (C d : V) (hd : 0 < d) : ∃ K, ∀ n : Nat, K ≤ n → C < n • d := by
  obtain ⟨K, hK⟩ := R.arch d hd C
  refine ⟨K, ?_⟩
  intro n hn
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp := OrderedAdd.nsmul_le_nsmul (k := p) (Std.le_of_lt hd)
  rw [NatModule.nsmul_zero] at hp
  rw [NatModule.add_nsmul]
  have hle := (OrderedAdd.add_le_right_iff (K • d)).mp hp
  rw [AddCommMonoid.add_zero] at hle
  exact Std.lt_of_lt_of_le hK hle

/-- The bound H(input) ≤ H(joint) ≤ H(input)+C gives the same normalized
limit for the joint blocks. C is independent of the block length. -/
theorem joint_limit {input joint : Nat → V} {cap : V} (C : V)
    (carry : ∀ n, 0 < n → input n ≤ joint n ∧ joint n ≤ input n + C)
    (hin : OrderLimit (R.rate input) cap) : OrderLimit (R.rate joint) cap := by
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := hin.1 a ha
    refine ⟨N+1, ?_⟩
    intro n hn
    have pos : 0 < n := by omega
    apply Std.lt_of_lt_of_le (hN n (by omega))
    apply (scale_le pos).mp
    unfold rate
    rw [R.scale n pos, R.scale n pos]
    exact (carry n pos).1
  · intro b hb
    obtain ⟨t, hct, htb⟩ := R.midpoint hb
    obtain ⟨N, hN⟩ := hin.2 t hct
    obtain ⟨K, hK⟩ := R.absorb C (b-t) (by grind)
    refine ⟨N+K+1, ?_⟩
    intro n hn
    have pos : 0 < n := by omega
    have lhs := (R.avg_lt_iff pos (input n) t).mp (hN n (by omega))
    have rhs := hK n (by omega)
    apply (R.avg_lt_iff pos (joint n) b).mpr
    have h := Std.lt_of_le_of_lt (carry n pos).2 (OrderedAdd.add_lt_add lhs rhs)
    rw [← NatModule.nsmul_add, show t + (b-t) = b by grind] at h
    exact h

/-- The order limit of a difference, proved with open rays. -/
theorem difference_limit {F G : Nat → V} {c y : V}
    (hF : OrderLimit F c) (hG : OrderLimit G y) :
    OrderLimit (fun n => F n - G n) (c-y) := by
  constructor
  · intro a ha
    obtain ⟨t, hat, htc⟩ := R.midpoint (a := a+y) (b := c) (by grind)
    obtain ⟨N, hN⟩ := hF.1 t htc
    obtain ⟨K, hK⟩ := hG.2 (t-a) (by grind)
    refine ⟨N+K, ?_⟩
    intro n hn
    have left := hN n (by omega)
    have right := hK n (by omega)
    change a < F n - G n
    grind
  · intro b hb
    obtain ⟨t, hct, htb⟩ := R.midpoint (a := c) (b := b+y) (by grind)
    obtain ⟨N, hN⟩ := hF.2 t hct
    obtain ⟨K, hK⟩ := hG.1 (t-b) (by grind)
    refine ⟨N+K, ?_⟩
    intro n hn
    have left := hN n (by omega)
    have right := hK n (by omega)
    change F n - G n < b
    grind

/-- Divide the finite chain rule H(joint) = H(conditional) + H(output)
by a positive block length. -/
theorem divide_chain {n : Nat} (hn : 0 < n) {joint conditional output : V}
    (eq : joint = conditional + output) :
    R.avg n conditional = R.avg n joint - R.avg n output := by
  have h : R.avg n conditional + R.avg n output = R.avg n joint := by
    apply scale_eq hn
    rw [NatModule.nsmul_add, R.scale n hn, R.scale n hn, R.scale n hn, eq]
  grind

/-- Conditional entropy per symbol tends to the joint rate minus the
output rate. No conditional-rate limit is assumed. -/
theorem conditional_limit {input joint Y H : Nat → V} {cap out : V} (C : V)
    (carry : ∀ n, 0 < n → input n ≤ joint n ∧ joint n ≤ input n + C)
    (chain : ∀ n, 0 < n → joint n = H n + Y n)
    (hin : OrderLimit (R.rate input) cap) (hout : OrderLimit (R.rate Y) out) :
    OrderLimit (R.rate H) (cap - out) := by
  have diff := R.difference_limit (R.joint_limit C carry hin) hout
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := diff.1 a ha
    refine ⟨N+1, ?_⟩
    intro n hn
    have pos : 0 < n := by omega
    unfold rate
    rw [R.divide_chain pos (chain n pos)]
    exact hN n (by omega)
  · intro b hb
    obtain ⟨N, hN⟩ := diff.2 b hb
    refine ⟨N+1, ?_⟩
    intro n hn
    have pos : 0 < n := by omega
    unfold rate
    rw [R.divide_chain pos (chain n pos)]
    exact hN n (by omega)

omit R [LT V] [Std.LawfulOrderLT V] in
/-- Subadditivity on positive lengths implies H(kn) ≤ k H(n) for k,n > 0.
There is no hypothesis about the value assigned to H(0). -/
theorem multiples {H : Nat → V}
    (subadd : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n)
    {n : Nat} (hn : 0 < n) (k : Nat) :
    H ((k+1)*n) ≤ (k+1) • H n := by
  induction k with
  | zero =>
    rw [Nat.one_mul, NatModule.one_nsmul]
    exact Std.le_refl _
  | succ k ih =>
    rw [Nat.succ_mul, NatModule.add_one_nsmul]
    exact Std.le_trans (subadd ((k+1)*n) n (Nat.mul_pos (Nat.succ_pos _) hn) hn)
      ((OrderedAdd.add_le_left_iff (H n)).mp ih)

theorem rate_multiple {H : Nat → V}
    (subadd : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n)
    {n : Nat} (hn : 0 < n) (k : Nat) :
    R.rate H ((k+1)*n) ≤ R.rate H n := by
  have pos : 0 < (k+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
  apply (scale_le pos).mp
  unfold rate
  rw [R.scale _ pos, NatModule.mul_nsmul, R.scale n hn]
  exact multiples subadd hn k

/-- Multiples force a convergent subadditive rate below each finite
rate. Conversely every common lower bound lies below the limit. -/
theorem infimum_of_limit {H : Nat → V} {s : V}
    (subadd : ∀ i n, 0 < i → 0 < n → H (i+n) ≤ H i + H n)
    (conv : OrderLimit (R.rate H) s) :
    IsInfimum (fun n => R.rate H (n+1)) s := by
  constructor
  · intro n
    apply Std.not_lt.mp
    intro h
    obtain ⟨N, hN⟩ := conv.1 _ h
    have long : N ≤ (N+1)*(n+1) :=
      Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    exact Std.not_le_of_gt (hN _ long) (R.rate_multiple subadd (Nat.succ_pos n) N)
  · intro b hb
    apply Std.not_lt.mp
    intro h
    obtain ⟨N, hN⟩ := conv.2 _ h
    exact Std.not_le_of_gt (hN _ (Nat.le_succ N)) (hb N)

end Arithmetic

/-- The conditional block entropy is H(inputs | sum). The opposite
conditional entropy is bounded by the carry constant, as expressed by
the inequalities for the joint entropy. All finite-block values below
are totals, before division by block length. -/
structure FiniteBlocks (R : Arithmetic V) (T : Topology J)
    (cap : Nat → V) (output : Nat → J → V) where
  input : Nat → J → Nat → V
  joint : Nat → J → Nat → V
  sum : Nat → J → Nat → V
  conditional : Nat → J → Nat → V
  carryCost : Nat → V
  carry : ∀ m j n, 0 < n → input m j n ≤ joint m j n ∧
    joint m j n ≤ input m j n + carryCost m
  chain : ∀ m j n, 0 < n → joint m j n = conditional m j n + sum m j n
  subadd : ∀ m j i n, 0 < i → 0 < n →
    conditional m j (i+n) ≤ conditional m j i + conditional m j n
  sublevel : ∀ m n, 0 < n → ∀ t, T.IsOpen (fun j => conditional m j n < t)
  inputLimit : ∀ m j, OrderLimit (R.rate (input m j)) (cap m)
  outputLimit : ∀ m j, OrderLimit (R.rate (sum m j)) (output m j)

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V] [OrderedAdd V]

/-- The actual affine reflection used for fixed joint entropy. -/
def minusFrom (C : V) : JoiningUniformity.Complement V where
  apply := fun x => C - x
  reverse := by intros; grind
  twice := by intros; grind

namespace FiniteBlocks

variable {R : Arithmetic V} {T : Topology J} {cap : Nat → V} {output : Nat → J → V}
  (B : FiniteBlocks R T cap output)

/-- The conditional block formula in Section 2, with all infimum
inequalities and the entropy difference derived from the finite data. -/
theorem conditional_infimum (m : Nat) (j : J) :
    IsInfimum (fun n => R.rate (B.conditional m j) (n+1)) (cap m - output m j) :=
  R.infimum_of_limit (B.subadd m j)
    (R.conditional_limit (B.carryCost m) (B.carry m j) (B.chain m j)
      (B.inputLimit m j) (B.outputLimit m j))

/-- No separate rate formula, limiting chain rule or normalized sublevel
openness is needed from the caller. -/
def toBlockData : BlockData T output where
  block := fun m n j => R.rate (B.conditional m j) (n+1)
  relative := fun m j => cap m - output m j
  jointMinus := fun m => minusFrom (cap m)
  sublevel := by
    intro m n t
    have eq : (fun j => R.rate (B.conditional m j) (n+1) < t) =
        (fun j => B.conditional m j (n+1) < (n+1) • t) :=
      funext (fun _ => propext (R.avg_lt_iff (Nat.succ_pos n) _ _))
    rw [eq]
    exact B.sublevel m (n+1) (Nat.succ_pos n) _
  rate := B.conditional_infimum
  chain := fun m j => ((minusFrom (cap m)).twice (output m j)).symm

end FiniteBlocks

/-- The component-limit argument using the primitive block hypotheses,
including the two ordinary rate limits. The averaging law about each cap
is now required only for the explicitly defined subtraction map. -/
theorem component_limit {Θ A Λ : Type} (S : ComponentLimit.System A Λ V)
    {T : Topology S.Joining} (compact : Compact T) {R : Arithmetic V}
    (blocks : FiniteBlocks R T S.cap S.output) {limit : V}
    (mono : ∀ m j, S.output m j ≤ S.output (m+1) j)
    (pointwise : ∀ j, OrderLimit (fun m => S.output m j) limit)
    {μ : NullIdeal Θ} (avg : Averages μ (0 : V) (fun m => minusFrom (S.cap m)))
    (code : Θ → A) (marginals : ∀ i, AE μ (fun θ => S.marginal i (code θ)))
    (means : ∀ m, avg.HasMean (fun θ => S.prefixEntropy m (code θ)) (S.cap m))
    (projected : Nat → NullIdeal Λ)
    (push : ∀ m b, (projected m).null (fun l => ¬ b ≤ S.entropy l) ↔
      μ.null (fun θ => ¬ b ≤ S.entropy (S.sumLaw m (code θ))))
    (dim : Nat → V)
    (formula : ∀ m, IsEssentialInfimum (projected m).null S.entropy (dim m)) :
    OrderLimit dim limit :=
  ComponentLimit.component_limit S compact blocks.toBlockData mono pointwise avg
    (fun m => AddCommGroup.sub_self (S.cap m)) code marginals means projected push dim formula

#print axioms Arithmetic.joint_limit
#print axioms Arithmetic.conditional_limit
#print axioms Arithmetic.multiples
#print axioms Arithmetic.infimum_of_limit
#print axioms FiniteBlocks.conditional_infimum
#print axioms FiniteBlocks.toBlockData
#print axioms component_limit

end RateBlocks
