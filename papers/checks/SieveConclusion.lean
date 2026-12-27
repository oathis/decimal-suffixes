import DecimalTransfer

/-!
# A conditional conclusion for paper A, Sections 7–9

At a fixed scale only finitely many digits enter the experiment. Both the
law of this finite sample and the average over times can be represented by
finite weighted lists. All charges below are divided by N, the number of
tested primes at that scale. We use an arbitrary linearly ordered field R.

The final theorems separate extraction of experiments from five quantitative
inputs. They do not construct the ergodic law, prove (3) or (7), or derive
the two pathwise cost estimates from the decimal residue graphs.
-/

namespace SieveConclusion
open DecimalTransfer
open Lean.Grind.OrderedRing

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
variable {α β : Type}

/-- A weighted sum without normalization. -/
def raw (f : α → R) : List (R × α) → R
  | [] => 0
  | (r,x) :: xs => r * f x + raw f xs

section Algebra
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

private theorem rawAdd (l : List (R × α)) (f g : α → R) :
    raw (fun x => f x + g x) l = raw f l + raw g l := by
  induction l with
  | nil => simp only [raw]; grind
  | cons p l ih =>
    obtain ⟨r,x⟩ := p
    simp only [raw, ih]
    grind

private theorem rawScale (l : List (R × α)) (c : R) (f : α → R) :
    raw (fun x => c * f x) l = c * raw f l := by
  induction l with
  | nil => simp only [raw]; grind
  | cons p l ih =>
    obtain ⟨r,x⟩ := p
    simp only [raw, ih]
    grind

private theorem rawConst (l : List (R × α)) (c : R) :
    raw (fun _ => c) l = c * raw (fun _ => 1) l := by
  have h := rawScale l c (fun _ => 1)
  simpa only [Lean.Grind.Semiring.mul_one] using h

private theorem rawSwap (l : List (R × α)) (m : List (R × β)) (f : α → β → R) :
    raw (fun x => raw (f x) m) l = raw (fun y => raw (fun x => f x y) l) m := by
  induction l with
  | nil =>
    simp only [raw]
    rw [rawConst]
    grind
  | cons p l ih =>
    obtain ⟨r,x⟩ := p
    simp only [raw]
    rw [rawAdd, rawScale, ih]

end Algebra

private theorem rawMono (l : List (R × α)) (pos : ∀ p ∈ l, 0 ≤ p.1)
    (f g : α → R) (h : ∀ x, f x ≤ g x) : raw f l ≤ raw g l := by
  induction l with
  | nil => exact Std.IsPreorder.le_refl _
  | cons p l ih =>
    obtain ⟨r,x⟩ := p
    have hr : 0 ≤ r := pos (r,x) (by simp)
    have head := mul_le_mul_of_nonneg_left (h x) hr
    have tail := ih (fun p hp => pos p (List.mem_cons_of_mem _ hp))
    simp only [raw]
    grind

structure Law (R α : Type) [Lean.Grind.Field R] [LE R] where
  terms : List (R × α)
  pos : ∀ p ∈ terms, 0 ≤ p.1
  mass : raw (fun _ => 1) terms = 1

namespace Law

def E (P : Law R α) (f : α → R) := raw f P.terms

section Algebra
omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem constant (P : Law R α) (c : R) : P.E (fun _ => c) = c := by
  unfold E
  rw [rawConst, P.mass, Lean.Grind.Semiring.mul_one]

theorem add (P : Law R α) (f g : α → R) :
    P.E (fun x => f x + g x) = P.E f + P.E g := rawAdd _ _ _

theorem scale (P : Law R α) (c : R) (f : α → R) :
    P.E (fun x => c * f x) = c * P.E f := rawScale _ _ _

theorem swap (P : Law R α) (T : Law R β) (f : α → β → R) :
    P.E (fun x => T.E (f x)) = T.E (fun y => P.E (fun x => f x y)) :=
  rawSwap _ _ _

end Algebra

theorem mono (P : Law R α) {f g : α → R} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  rawMono _ P.pos _ _ h

theorem upper (P : Law R α) {f : α → R} {c : R} (h : ∀ x, f x ≤ c) : P.E f ≤ c := by
  have h' : P.E f ≤ P.E (fun _ => c) := P.mono h
  rwa [P.constant] at h'

end Law

/-- One scale. A is the joint event A_W. Aw is the event A_w.
The ungated normalized score Z_w/N is split into first and repeated parts.
The parts can be arbitrary off the nonzero gate provided their sum gives
the score used for the exceptional event. -/
structure Window (R : Type) [Lean.Grind.Field R] [LE R] where
  Sample : Type
  Time : Type
  P : Law R Sample
  T : Law R Time
  A : Sample → Bool
  Aw : Time → Sample → Bool
  nested : ∀ w x, A x = true → Aw w x = true
  nonzero : Time → Sample → Bool
  first : Time → Sample → R
  repeatPart : Time → Sample → R
  scoreNonneg : ∀ w x, 0 ≤ first w x + repeatPart w x

namespace Window

variable (V : Window R)

def ind (x : V.Sample) : R := if V.A x then 1 else 0

def gate (w : V.Time) (x : V.Sample) : R := if V.nonzero w x then 1 else 0

def frequency (x : V.Sample) := V.T.E (fun w => V.gate w x)

def cost (f : V.Time → V.Sample → R) (x : V.Sample) :=
  V.T.E (fun w => V.gate w x * f w x)

open scoped Classical in
noncomputable def loss (d : R) (x : V.Sample) :=
  if V.frequency x < d then d - V.frequency x else V.frequency x - d

open scoped Classical in
noncomputable def miss (τ : R) (x : V.Sample) (w : V.Time) : R :=
  if V.Aw w x = true ∧ V.first w x + V.repeatPart w x < τ then 1 else 0

/-- Pointwise occurrence of A and a nonzero digit forces a charge, except
on the bad histories measured in (7). -/
theorem pointwise {τ : R} (ht : 0 < τ) (x : V.Sample) (w : V.Time) :
    τ * (V.ind x * V.gate w x) ≤
      V.gate w x * V.first w x + V.gate w x * V.repeatPart w x + τ * V.miss τ x w := by
  have hn := V.scoreNonneg w x
  have subset := V.nested w x
  unfold ind gate miss
  split <;> split <;> split <;> grind

/-- No independence of the digit frequency from the event A_W is used. -/
theorem overlap (d : R) (x : V.Sample) :
    d * V.ind x ≤ V.ind x * V.frequency x + V.loss d x := by
  unfold ind loss
  split <;> split <;> grind

theorem sampleBound {τ : R} (ht : 0 < τ) (d : R) (x : V.Sample) :
    τ * (d * V.ind x) ≤
      V.cost V.first x + V.cost V.repeatPart x +
      τ * V.T.E (V.miss τ x) + τ * V.loss d x := by
  have h := V.T.mono (V.pointwise ht x)
  rw [Law.scale, Law.scale, Law.add, Law.add, Law.scale] at h
  have g := mul_le_mul_of_nonneg_left (V.overlap d x) (Std.le_of_lt ht)
  unfold cost frequency at *
  grind

/-- A one-scale comparison with four distinct error budgets.
The two cost inputs are pathwise; the low-score probability is uniform
over the times. All expectations and exchanges of averages are internal. -/
theorem comparison {c d τ cap ef eb er eu : R} (ht : 0 < τ) (hd : 0 < d)
    (supply : c ≤ V.P.E V.ind)
    (freq : V.P.E (V.loss d) ≤ ef)
    (bad : ∀ w, V.P.E (fun x => V.miss τ x w) ≤ eb)
    (repeated : ∀ x, V.cost V.repeatPart x ≤ er)
    (fresh : ∀ x, V.cost V.first x ≤ cap + eu) :
    τ * (d * c) ≤ cap + eu + er + τ * eb + τ * ef := by
  have h := V.P.mono (V.sampleBound ht d)
  rw [Law.scale, Law.scale, Law.add, Law.add, Law.add, Law.scale, Law.scale,
    Law.swap V.P V.T (V.miss τ)] at h
  have hbad := V.T.upper bad
  have h1 := mul_le_mul_of_nonneg_left hbad (Std.le_of_lt ht)
  have h2 := mul_le_mul_of_nonneg_left freq (Std.le_of_lt ht)
  have h3 := V.P.upper repeated
  have h4 := V.P.upper fresh
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left supply
    (Std.le_of_lt hd)) (Std.le_of_lt ht)
  grind

end Window

/-- Constants fixed before selecting scales. τ = c/2 and cap = 4/C.
The condition on C is written without division. -/
structure Parameters (R : Type) [Lean.Grind.Field R] [LE R] [LT R] where
  c : R
  d : R
  C : R
  τ : R
  cap : R
  cPos : 0 < c
  cLe : c ≤ 1
  dPos : 0 < d
  CPos : 0 < C
  large : 16 < C * c * c * d
  half : 2 * τ = c
  scale : C * cap = 4

theorem Parameters.room (p : Parameters R) :
    0 < p.τ ∧ p.τ ≤ 1 ∧ ∃ ε : R, 0 < ε ∧ p.cap + 4 * ε < p.τ * (p.d * p.c) := by
  have hc := p.cPos
  have hc' := p.cLe
  have half := p.half
  have hτ : 0 < p.τ := by grind
  have hτ' : p.τ ≤ 1 := by grind
  refine ⟨hτ, hτ', ?_⟩
  have big := p.large
  have scale := p.scale
  have gap : p.cap < p.τ * (p.d * p.c) := by
    apply Std.not_le.mp
    intro h
    have low := mul_le_mul_of_nonneg_left h (Std.le_of_lt p.CPos)
    have eq : p.C * p.c * p.c * p.d = 2 * (p.C * (p.τ * (p.d * p.c))) := by
      rw [← half]
      grind
    grind
  let ε := (p.τ * (p.d * p.c) - p.cap) / 5
  have five : (5 : R) ≠ 0 := by grind
  have eq : ε * 5 = p.τ * (p.d * p.c) - p.cap := Lean.Grind.Field.div_mul_cancel five
  exact ⟨ε, by grind, by grind⟩

/-- Eventually along the selected subsequence, indexed by natural numbers. -/
def Eventually (p : Nat → Prop) : Prop := ∃ k, ∀ n, k ≤ n → p n

/-- Quantified one-sided error control, separately for each estimate. -/
def ArbitrarilySmall (test : R → Nat → Prop) : Prop :=
  ∀ ε : R, 0 < ε → Eventually (test ε)

structure Experiments (R : Type) [Lean.Grind.Field R] [LE R] [LT R] where
  params : Parameters R
  atScale : Nat → Window R

namespace Experiments

variable (D : Experiments R)

/-- Equation (3) at the common final history. -/
def Supply : Prop := Eventually fun n =>
  D.params.c ≤ (D.atScale n).P.E (D.atScale n).ind

/-- L¹ convergence of the frequency of nonzero digits. -/
def Frequency : Prop := ArbitrarilySmall fun ε n =>
  (D.atScale n).P.E ((D.atScale n).loss D.params.d) ≤ ε

/-- Equation (7), with the quantifier over time inside the eventual bound. -/
def BadHistories : Prop := ArbitrarilySmall fun ε n =>
  ∀ w, (D.atScale n).P.E (fun x => (D.atScale n).miss D.params.τ x w) ≤ ε

/-- The repeated-visit term after division by N is uniformly o(1). -/
def Repetitions : Prop := ArbitrarilySmall fun ε n =>
  ∀ x, (D.atScale n).cost (D.atScale n).repeatPart x ≤ ε

/-- The pathwise first-visit term divided by N has limsup at most 4/C. -/
def FirstVisits : Prop := ArbitrarilySmall fun ε n =>
  ∀ x, (D.atScale n).cost (D.atScale n).first x ≤ D.params.cap + ε

theorem incompatible (supply : D.Supply) (frequency : D.Frequency)
    (bad : D.BadHistories) (repeated : D.Repetitions) (fresh : D.FirstVisits) : False := by
  obtain ⟨ht, ht', ε, he, gap⟩ := D.params.room
  obtain ⟨k₀, h₀⟩ := supply
  obtain ⟨k₁, h₁⟩ := frequency ε he
  obtain ⟨k₂, h₂⟩ := bad ε he
  obtain ⟨k₃, h₃⟩ := repeated ε he
  obtain ⟨k₄, h₄⟩ := fresh ε he
  let n := k₀+k₁+k₂+k₃+k₄
  have h := (D.atScale n).comparison (cap := D.params.cap) (eu := ε) ht D.params.dPos
    (h₀ n (by omega)) (h₁ n (by omega)) (h₂ n (by omega))
    (h₃ n (by omega)) (h₄ n (by omega))
  have herr := mul_le_mul_of_nonneg_right ht' (Std.le_of_lt he)
  grind

end Experiments

/-- A bad rational base is witnessed by an excessive row at every positive
block length, for every allowed modulus and inverse. -/
def BadBase (b : Nat) : Prop :=
  ∀ (G : Sieve) (t : Nat), 0 < t →
    ∃ x : Nat, x < G.q ∧ (b+1)^t < G.paths t x * b^t

theorem bad_of_no_block (b : Nat) (h : ¬∃ (G : Sieve) (t : Nat), G.Block (b+1) b t) :
    BadBase b := by
  intro G t ht
  apply Classical.byContradiction
  intro noRow
  apply h
  refine ⟨G, t, ht, ?_⟩
  intro x hx
  exact Nat.le_of_not_gt (fun ex => noRow ⟨x, hx, ex⟩)

/-- Interface to the preceding sections. The relation identifies the
experiments arising from an admissible process at base (b+1)/b. Extraction
is separate from each estimate. None of these hypotheses is proved here.
The contradiction uses the same experiments for all five inputs. -/
structure Inputs (R : Type) [Lean.Grind.Field R] [LE R] [LT R] where
  arises : Nat → Experiments R → Prop
  extract : ∀ b, 0 < b → BadBase b → ∃ D, arises b D
  supply : ∀ b D, arises b D → D.Supply
  frequency : ∀ b D, arises b D → D.Frequency
  bad : ∀ b D, arises b D → D.BadHistories
  repeated : ∀ b D, arises b D → D.Repetitions
  fresh : ∀ b D, arises b D → D.FirstVisits

section Conclusion
/-- The analytic inputs rule out a bad base without any assumption about
the rate of convergence of a spectral radius. -/
theorem no_bad_base (H : Inputs R) (b : Nat) (hb : 0 < b) : ¬BadBase b := by
  intro badBase
  obtain ⟨D, hD⟩ := H.extract b hb badBase
  exact D.incompatible (H.supply b D hD) (H.frequency b D hD) (H.bad b D hD)
    (H.repeated b D hD) (H.fresh b D hD)

theorem finiteTests (H : Inputs R) : Sieve.FiniteTests := by
  intro b hb
  apply Classical.byContradiction
  intro noBlock
  exact no_bad_base H b hb (bad_of_no_block b noBlock)

/-- Conditional subexponential bounds for the ordinary decimal count.
The final passage is the finite path-to-count proof in DecimalTransfer. -/
theorem count (H : Inputs R) :
    ∀ b : Nat, 0 < b → ∃ D : Nat, ∀ n : Nat, P n * b^n ≤ D * (b+1)^n :=
  Sieve.subexponential_of_tests (finiteTests H)

end Conclusion

#print axioms Window.comparison
#print axioms Experiments.incompatible
#print axioms finiteTests
#print axioms count

end SieveConclusion

