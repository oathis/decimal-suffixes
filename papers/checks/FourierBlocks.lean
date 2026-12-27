import SieveFourier

/-!
# Decimal shifts as permutations, Section 6

Multiplying a block by 10^d induces a permutation on the nonzero modes of
each modulus admitting an inverse of 10. For paired frequencies use the
product of the two permutations. These identities construct Factors for
the finite Fourier estimates from the retained laws of two lengths of
blocks. We derive the complex factorization by distributing the sums
for independent blocks. The link between the finite law on a history
and that product law is the explicit pushforward identity in Product.
-/
noncomputable section
open Finset
namespace FourierBlocks
open FourierHit (Target avg)

variable {R S : Target} {a b : ℕ}

theorem undo (R : Target) (h : a * b ≡ 1 [MOD R.q]) (k : ↥R.modes) :
    a * ((b * k.val) % R.q) % R.q = k.val := by
  have small := mem_range.mp (mem_erase.mp k.property).2
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc]
  have hm := h.mul_right k.val
  rw [Nat.one_mul] at hm
  exact Nat.mod_eq_of_modEq hm small

def onMode (R : Target) (h : a * b ≡ 1 [MOD R.q]) (k : ↥R.modes) : ↥R.modes :=
  ⟨b * k.val % R.q, mem_erase.mpr ⟨by
    intro e
    have u := undo R h k
    rw [e, Nat.mul_zero, Nat.zero_mod] at u
    exact (mem_erase.mp k.property).1 u.symm,
    mem_range.mpr (Nat.mod_lt _ R.positive)⟩⟩

theorem powers (h : a * 10 ≡ 1 [MOD R.q]) (d : ℕ) :
    a^d * 10^d ≡ 1 [MOD R.q] := by
  simpa only [mul_pow, one_pow] using h.pow d

def shift (h : a * 10 ≡ 1 [MOD R.q]) (d : ℕ) : Equiv.Perm ↥R.modes :=
  let t := powers h d
  let t' : 10^d * a^d ≡ 1 [MOD R.q] := by rw [Nat.mul_comm]; exact t
  ⟨onMode R t, onMode R t', fun k => Subtype.ext (undo R t k),
    fun k => Subtype.ext (undo R t' k)⟩

theorem periodic (R : Target) (x n : ℕ) : R.freq (n % R.q) x = R.freq n x := by
  have cycle : (R.ζ ^ x)^R.q = 1 := by
    rw [← pow_mul]
    exact (R.order _).mpr (dvd_mul_left _ _)
  conv_rhs => rw [Target.freq, ← Nat.mod_add_div n R.q, pow_add, pow_mul, cycle, one_pow, mul_one]
  rfl

theorem shift_freq (h : a * 10 ≡ 1 [MOD R.q]) (d x : ℕ) (k : ↥R.modes) :
    R.freq k.val (10^d * x) = R.freq (shift h d k).val x := by
  change R.freq k.val (10^d * x) = R.freq (10^d * k.val % R.q) x
  rw [periodic, Target.freq, Target.freq, Nat.mul_comm (10^d) x, pow_mul, pow_mul]

def pairShift (h : a * 10 ≡ 1 [MOD R.q]) (g : b * 10 ≡ 1 [MOD S.q]) (d : ℕ) :
    Equiv.Perm (↥R.modes × ↥S.modes) := Equiv.prodCongr (shift h d) (shift g d)

theorem pair_freq (h : a * 10 ≡ 1 [MOD R.q]) (g : b * 10 ≡ 1 [MOD S.q]) (d x : ℕ)
    (k : ↥R.modes × ↥S.modes) :
    R.freq k.1.val (10^d * x) * S.freq k.2.val (10^d * x) =
    R.freq (pairShift h g d k).1.val x * S.freq (pairShift h g d k).2.val x := by
  rw [shift_freq h, shift_freq g]
  rfl

theorem has_inverse (cop : R.q.Coprime 10) : ∃ a : ℕ, a * 10 ≡ 1 [MOD R.q] := by
  by_cases large : 1 < R.q
  · obtain ⟨v, _, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm large
    exact ⟨v, by rw [Nat.mul_comm]; exact (show 10 * v % R.q = 1 % R.q from
      hv.trans (Nat.mod_eq_of_lt large).symm)⟩
  · have q := R.positive
    have eq : R.q = 1 := by omega
    exact ⟨0, by simp [Nat.ModEq, eq]⟩

/-- A family of multiplicative phases on the additive monoid of
nonnegative integers, closed under decimal shifts. -/
structure Phases (I : Type) where
  φ : I → ℕ → ℂ
  unit : ∀ j x, ‖φ j x‖ = 1
  zero : ∀ j, φ j 0 = 1
  add : ∀ j x y, φ j (x+y) = φ j x * φ j y
  move : ℕ → Equiv.Perm I
  shifted : ∀ j d x, φ j (10^d*x) = φ (move d j) x

def single (cop : R.q.Coprime 10) : Phases ↥R.modes where
  φ := fun j => R.freq j.val
  unit := fun _ _ => R.norm_freq _ _
  zero := fun _ => by simp [Target.freq]
  add := fun _ _ _ => by rw [Target.freq, Target.freq, Target.freq, pow_add, mul_pow]
  move := shift (has_inverse cop).choose_spec
  shifted := fun j d x => shift_freq (has_inverse cop).choose_spec d x j

def paired (cp : R.q.Coprime 10) (cq : S.q.Coprime 10) :
    Phases (↥R.modes × ↥S.modes) where
  φ := fun j x => R.freq j.1.val x * S.freq j.2.val x
  unit := by
    intro j x
    rw [norm_mul, R.norm_freq, S.norm_freq, one_mul]
  zero := fun _ => by simp [Target.freq]
  add := by
    intro j x y
    simp only [Target.freq, pow_add, mul_pow]
    ring
  move := pairShift (has_inverse cp).choose_spec (has_inverse cq).choose_spec
  shifted := fun j d x => pair_freq (has_inverse cp).choose_spec (has_inverse cq).choose_spec d x j

/-- A probability mass function on fixed-width decimal blocks. -/
structure Law where
  width : ℕ
  p : Fin (10 ^ width) → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

variable {I : Type} {m : ℕ}

abbrev Samples (P : Law) (m : ℕ) := Fin m → Fin (10^P.width)

def Law.offset (P : Law) (start : ℕ) (i : Fin m) := start + i.val * P.width

def Law.digits (P : Law) (start : ℕ) (x : Samples P m) : ℕ :=
  ∑ i, 10^(P.offset start i) * (x i).val

def Law.mass (P : Law) (x : Samples P m) : ℝ :=
  ∏ i, P.p (x i)

def Law.transform (P : Law) (C : Phases I) (j : I) :=
  ∑ x, (P.p x : ℂ) * C.φ j x.val

theorem Law.contraction (P : Law) (C : Phases I) (j : I) :
    ‖P.transform C j‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, C.unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (P.nn _), P.total]
  exact le_refl _

theorem Phases.sum (C : Phases I) (j : I) (s : Finset (Fin m)) (f : Fin m → ℕ) :
    C.φ j (∑ i ∈ s, f i) = ∏ i ∈ s, C.φ j (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [C.zero]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, C.add, ih]

theorem Law.independent (P : Law) (C : Phases I) (j : I) (start : ℕ) :
    ∑ x : Samples P m, (P.mass x : ℂ) * C.φ j (P.digits start x) =
      ∏ i : Fin m, P.transform C (C.move (P.offset start i) j) := by
  unfold Law.transform
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  unfold Law.mass Law.digits
  rw [Complex.ofReal_prod, C.sum, prod_mul_distrib]
  simp only [C.shifted]

/-- Decimal concatenation of m blocks of the first width followed by m
blocks of the second width. The first digit is least significant. -/
def concat (P Q : Law) (x : Samples P m) (y : Samples Q m) :=
  P.digits 0 x + Q.digits (m * P.width) y

theorem independent (P Q : Law) (C : Phases I) (j : I) :
    (∑ x : Samples P m, ∑ y : Samples Q m,
      ((P.mass x * Q.mass y : ℝ) : ℂ) * C.φ j (concat P Q x y)) =
    (∏ i : Fin m, P.transform C (C.move (P.offset 0 i) j)) *
    (∏ i : Fin m, Q.transform C (C.move (Q.offset (m * P.width) i) j)) := by
  rw [← P.independent, ← Q.independent, Fintype.sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [Complex.ofReal_mul, concat, C.add]
  ring

open BlockTransfer (Words)
open PairMoments (weight mass)
open SieveFourier (linear double Factors Coefficients)
open FourierProduct (ell)

variable {n k : ℕ} {W : Words n} {h : Fin W.histories} {U : Fin W.count → ℕ}
  {P Q : Law} {X β c γ : ℝ}

/-- Equality of the pushforward mass of the retained sample with an
unnormalized law of independent blocks. This is stated for every test
function on the integer, before any frequencies are chosen. -/
def Product (W : Words n) (h : Fin W.histories) (U : Fin W.count → ℕ)
    (k : ℕ) (P Q : Law) : Prop :=
  ∀ f : ℕ → ℂ, avg (FourierData.fiber W h) (weight W) (fun i => f (U i)) =
    (mass W h : ℂ) * ∑ x : Samples P (2*k), ∑ y : Samples Q (2*k),
      ((P.mass x * Q.mass y : ℝ) : ℂ) * f (concat P Q x y)

namespace Product

theorem transform (law : Product W h U k P Q) (C : Phases I) (j : I) :
    avg (FourierData.fiber W h) (weight W) (fun i => C.φ j (U i)) =
    (mass W h : ℂ) *
      ((∏ i : Fin (2*k), P.transform C (C.move (P.offset 0 i) j)) *
       (∏ i : Fin (2*k), Q.transform C (C.move (Q.offset (2*k * P.width) i) j))) := by
  rw [law (C.φ j), independent]

/-- Use the factors of the first length. -/
def first (law : Product W h U k P Q) (cop : R.q.Coprime 10) :
    Factors k (mass W h) (linear W h U R) where
  F := P.transform (single cop)
  shift := fun i => (single cop).move (P.offset 0 i)
  other := fun i j => Q.transform (single cop)
    ((single cop).move (Q.offset (2*k * P.width) i) j)
  contraction := fun _ _ => Q.contraction (single cop) _
  identity := fun j => law.transform (single cop) j

/-- Use the factors of the second length, for the product character. -/
def second (law : Product W h U k P Q) (cp : R.q.Coprime 10) (cq : S.q.Coprime 10) :
    Factors k (mass W h) (double W h U R S) where
  F := Q.transform (paired cp cq)
  shift := fun i => (paired cp cq).move (Q.offset (2*k * P.width) i)
  other := fun i j => P.transform (paired cp cq)
    ((paired cp cq).move (P.offset 0 i) j)
  contraction := fun _ _ => P.contraction (paired cp cq) _
  identity := by
    intro j
    have e := law.transform (paired cp cq) j
    rw [mul_comm (∏ i : Fin (2*k), P.transform (paired cp cq)
      ((paired cp cq).move (P.offset 0 i) j))] at e
    exact e

end Product

/-- The two coefficient estimates apply to the actual powers of
transforms of the indicated laws at their specified block lengths. -/
structure Hits (W : Words n) (h : Fin W.histories) (X β c γ : ℝ) (k : ℕ) where
  m : ℕ
  positive : 0 < m
  U : Fin W.count → ℕ
  target : Fin m → Target
  cop : ∀ j, (target j).q.Coprime 10
  R : ℝ
  cap : ∀ j, (target j).b ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, (target j).hit (U i)
  density : c * X ≤ (m : ℝ) * (Real.log X)^2
  cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X
  P : Law
  Q : Law
  firstWidth : P.width = ell X 2
  secondWidth : Q.width = ell X 4
  product : Product W h U k P Q
  first : Coefficients X γ 2 k (∑ j, (product.first (cop j)).power)
  second : Coefficients X γ 4 k
    ((∑ j, ∑ l, if j ≠ l then (product.second (cop j) (cop l)).power else 0) / 2)

def Hits.sieve (V : Hits W h X β c γ k) : SieveFourier.Hits W h X β c γ k where
  m := V.m
  positive := V.positive
  U := V.U
  target := V.target
  R := V.R
  cap := V.cap
  score := V.score
  density := V.density
  cutoff := V.cutoff
  one j := V.product.first (V.cop j)
  two j l _ := V.product.second (V.cop j) (V.cop l)
  first := V.first
  second := by
    simpa only [dite_eq_ite] using V.second

open SieveConclusion
variable {D : Experiments ℝ}

structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  β : ℝ
  γ : ℝ
  copies : ℕ
  blocks : k = 4 * copies
  cp : 0 < c
  gn : 0 ≤ γ
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits (words n w) h (X n) β c γ copies)

namespace Data

def sieve (A : Data D) : SieveFourier.Data D where
  toSource := A.toSource
  c := A.c
  β := A.β
  γ := A.γ
  copies := A.copies
  blocks := A.blocks
  cp := A.cp
  gn := A.gn
  small := A.small
  small' := A.small'
  room := A.room
  hits := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    refine ⟨n₀, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n hn w h high
    exact ⟨V.sieve⟩

theorem bad (A : Data D) : D.BadHistories := A.sieve.bad

end Data

#print axioms shift_freq
#print axioms pair_freq
#print axioms has_inverse
#print axioms Law.contraction
#print axioms Law.independent
#print axioms independent
#print axioms Product.first
#print axioms Product.second
#print axioms Hits.sieve
#print axioms Data.bad
end FourierBlocks
