import Std

/-!
# Symbolic prefixes and addition on the circle

Section 2 of *Lower dimension of convolution powers of invariant measures
on the circle*. Digits form infinite streams. A value is specified by the
supremum of the base-a partial sums, tested against rational upper bounds
without division. The value can be 1. No uniqueness convention on digits
is imposed. Canonical cells use half-open intervals modulo one.

The support bounds hold over any linearly ordered commutative ring with
the indicated value witnesses. The later rate comparison is separate.
This file uses Lean's standard ordered ring interfaces and no real-number
library. It does not construct the real numbers or assume a finite grid.
-/

namespace SymbolicCarries

set_option autoImplicit false

open Lean.Grind
attribute [local instance] Ring.intCast Semiring.natCast Semiring.ofNat

variable {a : Nat}

/-- The first digit is number zero. -/
abbrev Digits (a : Nat) := Nat → Fin a

def trunc (d : Digits a) : Nat → Nat
  | 0 => 0
  | n + 1 => a * trunc d n + (d n).val

/-- Extending a prefix by r digits keeps the truncation in the same
half-open cylinder. The limit may reach the upper endpoint. -/
theorem trunc_extend (d : Digits a) (n r : Nat) :
    trunc d n * a^r ≤ trunc d (n+r) ∧
    trunc d (n+r) < (trunc d n + 1) * a^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlu := Nat.mul_le_mul_right a ih.1
    have hhi := Nat.mul_le_mul_right a (Nat.succ_le_of_lt ih.2)
    rw [Nat.succ_mul] at hhi
    rw [Nat.add_succ n r, show trunc d (n+r).succ =
      a * trunc d (n+r) + (d (n+r)).val from rfl,
      Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_comm a (trunc d (n+r))]
    have hd := (d (n+r)).isLt
    omega

theorem trunc_lt (d : Digits a) (n : Nat) : trunc d n < a^n := by
  simpa only [trunc, Nat.zero_add, Nat.one_mul] using (trunc_extend d 0 n).2

/-- Prefix indices really encode the full finite words. -/
theorem trunc_eq_iff (ha : 2 ≤ a) (d e : Digits a) (n : Nat) :
    trunc d n = trunc e n ↔ ∀ j < n, d j = e j := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    constructor
    · intro h j hj
      have hpos : 0 < a := by omega
      have hprev := congrArg (fun p => p / a) h
      have hlast := congrArg (fun p => p % a) h
      simp only [trunc, Nat.mul_add_div hpos, Nat.div_eq_of_lt (d n).isLt,
        Nat.div_eq_of_lt (e n).isLt, Nat.add_zero] at hprev
      simp only [trunc, Nat.mul_add_mod, Nat.mod_eq_of_lt (d n).isLt,
        Nat.mod_eq_of_lt (e n).isLt] at hlast
      by_cases hjn : j = n
      · subst j
        exact Fin.ext hlast
      · exact ih.mp hprev j (by omega)
    · intro h
      rw [trunc, trunc, ih.mpr (fun j hj => h j (by omega)), h n (by omega)]

variable {R : Type} [CommRing R] [LE R]

/-- Supremum specification for the partial sums trunc(d,n)/a^n.
The first clause is the upper-bound property. The second puts the value
below every nonnegative rational upper bound of the entire sequence. -/
structure Row (a : Nat) (R : Type) [CommRing R] [LE R] where
  digits : Digits a
  value : R
  upper : ∀ n, (trunc digits n : R) ≤ (↑(a^n : Nat) : R) * value
  least : ∀ p q : Nat, 0 < q → (∀ j, trunc digits j * q ≤ p * a^j) →
    (q : R) * value ≤ (p : R)

def idx (n : Nat) (x : Row a R) : Nat := trunc x.digits n

theorem idx_lt (n : Nat) (x : Row a R) : idx n x < a^n :=
  trunc_lt x.digits n

/-- The upper endpoint follows by comparing every truncation j with the
common extension at depth n+j. -/
theorem tail_bounds (ha : 2 ≤ a) (n : Nat) (x : Row a R) :
    (idx n x : R) ≤ (↑(a^n : Nat) : R) * x.value ∧
    (↑(a^n : Nat) : R) * x.value ≤ (idx n x : R) + 1 := by
  refine ⟨x.upper n, ?_⟩
  rw [← Semiring.natCast_succ]
  apply x.least _ _ (Nat.pow_pos (by omega))
  intro j
  have h := (trunc_extend x.digits j n).1
  rw [Nat.add_comm j n] at h
  exact Nat.le_trans h (Nat.le_of_lt (trunc_extend x.digits n j).2)

/-! ## Half-open cells and the wrap from 1 to 0 -/

variable [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Cell j of the image of x modulo one. The lift w is an integer. -/
def IsCell (N : Nat) (x : R) (j : Nat) : Prop :=
  j < N ∧ ∃ w : Int, ((↑j + (N : Int) * w : Int) : R) ≤ (N : R) * x ∧
    (N : R) * x < ((↑j + (N : Int) * w : Int) : R) + 1

/-- Always reduce as an integer before converting to Nat. This includes
the predecessor of cell 0, which is the last cell. -/
def residue (N : Nat) (p : Int) : Nat := (p % (N : Int)).toNat

private theorem residue_lift {N j : Nat} (hj : j < N) (w : Int) :
    residue N ((j : Int) + (N : Int) * w) = j := by
  rw [residue, Int.add_mul_emod_self_left, ← Int.natCast_emod, Nat.mod_eq_of_lt hj,
    Int.toNat_natCast]

private theorem floor_unique {x : R} {u v : Int} (hu : (u : R) ≤ x)
    (hu' : x < (u : R) + 1) (hv : (v : R) ≤ x) (hv' : x < (v : R) + 1) :
    u = v := by
  have h₁ : u < v + 1 := by
    apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
    rw [Ring.intCast_add, Ring.intCast_one]
    grind
  have h₂ : v < u + 1 := by
    apply OrderedRing.lt_of_intCast_lt_intCast (R := R)
    rw [Ring.intCast_add, Ring.intCast_one]
    grind
  omega

theorem cell_unique {N j k : Nat} {x : R} (hj : IsCell N x j) (hk : IsCell N x k) :
    j = k := by
  obtain ⟨h₁, u, hu, hu'⟩ := hj
  obtain ⟨h₂, v, hv, hv'⟩ := hk
  have h := congrArg (residue N) (floor_unique hu hu' hv hv')
  rwa [residue_lift h₁, residue_lift h₂] at h

omit [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem cell_of_floor {N p : Nat} {x : R} (hN : 0 < N)
    (hl : (p : R) ≤ (N : R) * x) (hr : (N : R) * x < (p : R) + 1) :
    IsCell N x (p % N) := by
  refine ⟨Nat.mod_lt _ hN, ↑(p / N), ?_⟩
  rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div, Ring.intCast_natCast]
  exact ⟨hl, hr⟩

/-- The right endpoint of a closed symbolic cylinder is assigned to
the next half-open cell. -/
noncomputable def canonical (n : Nat) (x : Row a R) : Nat := by
  classical
  exact if (↑(a^n : Nat) : R) * x.value < (idx n x : R) + 1 then idx n x
    else (idx n x + 1) % a^n

theorem canonical_isCell (ha : 2 ≤ a) (n : Nat) (x : Row a R) :
    IsCell (a^n) x.value (canonical n x) := by
  have hN : 0 < a^n := Nat.pow_pos (by omega)
  obtain ⟨hl, hr⟩ := tail_bounds ha n x
  unfold canonical
  split
  next h =>
    simpa only [Nat.mod_eq_of_lt (idx_lt n x)] using cell_of_floor hN hl h
  next h =>
    apply cell_of_floor hN
    · rw [Semiring.natCast_succ]
      grind
    · rw [Semiring.natCast_succ]
      grind

def cellChoices (N p : Nat) : List Nat := [p, (p+1) % N]
def digitChoices (N j : Nat) : List Nat := [j, residue N ((j : Int) - 1)]

/-! Both extreme digit streams satisfy the supremum specification. -/

def zeroDigits (ha : 2 ≤ a) : Digits a := fun _ => ⟨0, by omega⟩
def maxDigits (ha : 2 ≤ a) : Digits a := fun _ => ⟨a-1, by omega⟩

theorem trunc_zero (ha : 2 ≤ a) (n : Nat) : trunc (zeroDigits ha) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trunc, ih, Nat.mul_zero]; rfl

theorem trunc_max (ha : 2 ≤ a) (n : Nat) : trunc (maxDigits ha) n + 1 = a^n := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [trunc, Nat.pow_succ', ← ih, Nat.mul_succ]
    have h : (maxDigits ha n).val = a-1 := rfl
    omega

def zeroRow (ha : 2 ≤ a) : Row a R where
  digits := zeroDigits ha
  value := 0
  upper n := by
    rw [trunc_zero, Semiring.natCast_zero, Semiring.mul_zero]
    exact Std.le_refl _
  least p q _ _ := by
    rw [Semiring.mul_zero, ← Semiring.natCast_zero]
    exact OrderedRing.natCast_le_natCast_of_le 0 p (Nat.zero_le p)

def maxRow (ha : 2 ≤ a) : Row a R where
  digits := maxDigits ha
  value := 1
  upper n := by
    rw [Semiring.mul_one]
    exact OrderedRing.natCast_le_natCast_of_le _ _ (Nat.le_of_lt (trunc_lt _ _))
  least p q _ hb := by
    rw [Semiring.mul_one]
    apply OrderedRing.natCast_le_natCast_of_le
    by_cases hp : q ≤ p
    · exact hp
    · have h₁ := hb q
      have h₂ := Nat.mul_le_mul_right (a^q) (show p+1 ≤ q by omega)
      rw [Nat.succ_mul, Nat.mul_comm q] at h₂
      have h₃ := congrArg (fun t => t*q) (trunc_max ha q)
      simp only [Nat.succ_mul] at h₃
      have h₄ : q < a^q := Nat.lt_pow_self ha
      omega

theorem endpoint_cells (ha : 2 ≤ a) (n : Nat) :
    canonical n (zeroRow (R := R) ha) = 0 ∧ canonical n (maxRow (R := R) ha) = 0 := by
  have hN : 0 < a^n := Nat.pow_pos (by omega)
  constructor
  · apply cell_unique (canonical_isCell ha n _)
    change IsCell (a^n) (0 : R) 0
    have h := cell_of_floor (x := (0 : R)) (p := 0) hN (by
      rw [Semiring.natCast_zero, Semiring.mul_zero]
      exact Std.le_refl _) (by
      rw [Semiring.natCast_zero, Semiring.mul_zero]
      grind)
    rwa [Nat.zero_mod] at h
  · apply cell_unique (canonical_isCell ha n _)
    change IsCell (a^n) (1 : R) 0
    have h := cell_of_floor (x := (1 : R)) (p := a^n) hN (by
      rw [Semiring.mul_one]
      exact Std.le_refl _) (by rw [Semiring.mul_one]; grind)
    rwa [Nat.mod_self] at h

theorem two_choices (ha : 2 ≤ a) (n : Nat) (x : Row a R) {j : Nat}
    (hj : IsCell (a^n) x.value j) :
    j ∈ cellChoices (a^n) (idx n x) ∧ idx n x ∈ digitChoices (a^n) j := by
  rw [cell_unique hj (canonical_isCell ha n x)]
  unfold canonical
  split
  · simp [cellChoices, digitChoices]
  · let p := idx n x
    let N := a^n
    have h : ((↑((p+1) % N) : Int) - 1) =
        (p : Int) + (N : Int) * (-↑((p+1) / N)) := by
      have hu : ((↑((p+1) % N) : Int) + (N : Int) * ↑((p+1) / N)) = (p : Int) + 1 := by
        rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div, Int.natCast_succ]
      rw [Int.mul_neg]
      omega
    have hr := congrArg (residue N) h
    rw [residue_lift (idx_lt n x)] at hr
    exact ⟨List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr rfl)),
      List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hr.symm))⟩

/-! ## Uniform bounds for arbitrary finite lists of rows -/

/-- A support bound stated without any assumption of an enumeration.
Every list of distinct possible values has the indicated length bound. -/
def AtMost {β : Type} (k : Nat) (P : β → Prop) : Prop :=
  ∀ zs : List β, zs.Nodup → (∀ z ∈ zs, P z) → zs.length ≤ k

private theorem length_le_cover {β : Type} [DecidableEq β] (xs ys : List β)
    (hnd : xs.Nodup) (hs : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd
    have hx := hs x (by simp)
    have hlen := List.length_pos_of_mem hx
    have hb := ih (ys.erase x) ht (by
      intro z hz
      have hne : z ≠ x := by
        intro he
        exact hn (he ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hs z (List.mem_cons_of_mem _ hz)))
    rw [List.length_erase_of_mem hx] at hb
    rw [List.length_cons]
    omega

private theorem atMost_of_cover {β : Type} [DecidableEq β] {k : Nat} {P : β → Prop}
    (ys : List β) (hlen : ys.length ≤ k) (h : ∀ z, P z → z ∈ ys) : AtMost k P := by
  intro zs hd hs
  exact Nat.le_trans (length_le_cover zs ys hd (fun z hz => h z (hs z hz))) hlen

def choices (f : Nat → List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => (f p).flatMap fun q => (choices f ps).map (q :: ·)

theorem choices_length (f : Nat → List Nat) (hf : ∀ p, (f p).length = 2)
    (ps : List Nat) : (choices f ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => simp [choices]
  | cons p ps ih =>
    simp only [choices, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, hf, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm 2]

private theorem mem_choices {β : Type} (f : Nat → List Nat) (u v : β → Nat)
    (h : ∀ x, v x ∈ f (u x)) (xs : List β) :
    xs.map v ∈ choices f (xs.map u) := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨v x, h x, List.mem_map.mpr ⟨xs.map v, ih, rfl⟩⟩

/-- Either block determines at most 2^m possibilities for the other
block. The bound is uniform in the depth n. -/
theorem block_support (ha : 2 ≤ a) (n : Nat) (fixed : List Nat) :
    AtMost (2 ^ fixed.length) (fun js => ∃ xs : List (Row a R),
      xs.map (idx n) = fixed ∧ xs.map (canonical n) = js) ∧
    AtMost (2 ^ fixed.length) (fun ps => ∃ xs : List (Row a R),
      xs.map (canonical n) = fixed ∧ xs.map (idx n) = ps) := by
  have h (x : Row a R) := two_choices ha n x (canonical_isCell ha n x)
  constructor
  · apply atMost_of_cover (choices (cellChoices (a^n)) fixed)
    · exact Nat.le_of_eq (choices_length _ (fun _ => rfl) fixed)
    · rintro _ ⟨xs, rfl, rfl⟩
      exact mem_choices _ _ _ (fun x => (h x).1) xs
  · apply atMost_of_cover (choices (digitChoices (a^n)) fixed)
    · exact Nat.le_of_eq (choices_length _ (fun _ => rfl) fixed)
    · rintro _ ⟨xs, rfl, rfl⟩
      exact mem_choices _ _ _ (fun x => (h x).2) xs

/-! ## The support of a symbolic sum row -/

/-- Equality of the represented values modulo one. The integer is
unrestricted, so e.g. the output value 1 can represent the sum 0. -/
def IsSum (xs : List (Row a R)) (y : Row a R) : Prop :=
  ∃ w : Int, (xs.map Row.value).sum = y.value + (w : R)

theorem sum_bounds (ha : 2 ≤ a) (n : Nat) (xs : List (Row a R)) :
    ((xs.map (idx n)).sum : R) ≤ (↑(a^n : Nat) : R) * (xs.map Row.value).sum ∧
    (↑(a^n : Nat) : R) * (xs.map Row.value).sum ≤
      ((xs.map (idx n)).sum : R) + (xs.length : R) := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero,
      Semiring.mul_zero, Semiring.add_zero]; grind
  | cons x xs ih =>
    have hx := tail_bounds ha n x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_add,
      Semiring.natCast_one, Semiring.left_distrib]
    grind

/-- The net correction is between -1 and m, including both endpoints.
The first m tails contribute up to m and the last tail subtracts up to 1. -/
theorem correction_range (ha : 2 ≤ a) (n : Nat) (xs : List (Row a R))
    (y : Row a R) (hy : IsSum xs y) :
    ∃ w : Int,
      let delta := (idx n y : Int) + (↑(a^n : Nat) : Int) * w -
        ((xs.map (idx n)).sum : Int)
      (-1 ≤ delta ∧ delta ≤ (xs.length : Int)) := by
  obtain ⟨w, hw⟩ := hy
  obtain ⟨hl, hr⟩ := sum_bounds ha n xs
  rw [hw, Semiring.left_distrib] at hl hr
  obtain ⟨hyl, hyr⟩ := tail_bounds ha n y
  let q := (idx n y : Int) + (↑(a^n : Nat) : Int) * w
  have h₁ : ((xs.map (idx n)).sum : Int) ≤ q + 1 := by
    apply OrderedRing.le_of_intCast_le_intCast (R := R)
    simp only [q, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_one, Ring.intCast_natCast]
    grind
  have h₂ : q ≤ ((xs.map (idx n)).sum : Int) + (xs.length : Int) := by
    apply OrderedRing.le_of_intCast_le_intCast (R := R)
    simp only [q, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast]
    grind
  exact ⟨w, by dsimp only; omega⟩

def sumChoices (N : Nat) (ps : List Nat) : List Nat :=
  (List.range (ps.length + 2)).map fun i : Nat =>
    residue N ((ps.sum : Int) + (i : Int) - 1)

theorem mem_sumChoices (ha : 2 ≤ a) (n : Nat) (xs : List (Row a R))
    (y : Row a R) (hy : IsSum xs y) :
    idx n y ∈ sumChoices (a^n) (xs.map (idx n)) := by
  obtain ⟨w, hw⟩ := correction_range ha n xs y hy
  let delta := (idx n y : Int) + (↑(a^n : Nat) : Int) * w - ((xs.map (idx n)).sum : Int)
  change -1 ≤ delta ∧ delta ≤ (xs.length : Int) at hw
  refine List.mem_map.mpr ⟨(delta + 1).toNat, List.mem_range.mpr ?_, ?_⟩
  · rw [List.length_map]
    omega
  · have he : ((xs.map (idx n)).sum : Int) + ↑(delta + 1).toNat - 1 =
        (idx n y : Int) + (↑(a^n : Nat) : Int) * w := by
      rw [Int.toNat_of_nonneg (by omega)]
      unfold delta
      omega
    rw [he, residue_lift (idx_lt n y)]

/-- Holding the entire input block fixed leaves at most m+2 possible
symbolic output blocks. This strengthens the bound 2(m+1). -/
theorem sum_support (ha : 2 ≤ a) (n : Nat) (ps : List Nat) :
    AtMost (ps.length + 2) (fun q => ∃ (xs : List (Row a R)) (y : Row a R),
      xs.map (idx n) = ps ∧ IsSum xs y ∧ idx n y = q) := by
  apply atMost_of_cover (sumChoices (a^n) ps)
  · simp [sumChoices]
  · rintro _ ⟨xs, y, rfl, hy, rfl⟩
    exact mem_sumChoices ha n xs y hy

theorem paper_sum_support (ha : 2 ≤ a) (n : Nat) (ps : List Nat) :
    AtMost (2 * (ps.length + 1)) (fun q => ∃ (xs : List (Row a R)) (y : Row a R),
      xs.map (idx n) = ps ∧ IsSum xs y ∧ idx n y = q) := by
  intro zs hd hs
  exact Nat.le_trans (sum_support ha n ps zs hd hs) (by omega)

/-! ## Applying these support bounds to block observables

For a probability law the sample space Ω can be restricted to the common
full-measure set on which all the representation and sum identities hold.
The blocks are encoded by lists of prefix indices. -/

variable {Ω : Type}

def Fibers (k : Nat) (F G : Ω → List Nat) : Prop :=
  ∀ x, AtMost k (fun z => ∃ y, F y = F x ∧ G y = z)

def symbols (X : Ω → List (Row a R)) (n : Nat) (x : Ω) :=
  (X x).map (idx n)

noncomputable def cells (X : Ω → List (Row a R)) (n : Nat) (x : Ω) :=
  (X x).map (canonical n)

def joint (X : Ω → List (Row a R)) (Y : Ω → Row a R) (n : Nat) (x : Ω) :=
  idx n (Y x) :: symbols X n x

theorem projection_fibers (ha : 2 ≤ a) (X : Ω → List (Row a R)) (m : Nat)
    (hm : ∀ x, (X x).length = m) (n : Nat) :
    Fibers (2^m) (symbols X n) (cells X n) ∧
    Fibers (2^m) (cells X n) (symbols X n) := by
  constructor
  · intro x zs hd hs
    have h := (block_support (R := R) ha n (symbols X n x)).1 zs hd (by
      intro z hz
      obtain ⟨y, he, he'⟩ := hs z hz
      exact ⟨X y, he, he'⟩)
    simpa only [symbols, List.length_map, hm] using h
  · intro x zs hd hs
    have h := (block_support (R := R) ha n (cells X n x)).2 zs hd (by
      intro z hz
      obtain ⟨y, he, he'⟩ := hs z hz
      exact ⟨X y, he, he'⟩)
    simpa only [cells, List.length_map, hm] using h

theorem joint_fibers (ha : 2 ≤ a) (X : Ω → List (Row a R)) (Y : Ω → Row a R)
    (m : Nat) (hm : ∀ x, (X x).length = m) (hsum : ∀ x, IsSum (X x) (Y x)) (n : Nat) :
    Fibers (m+2) (symbols X n) (joint X Y n) ∧
    Fibers 1 (joint X Y n) (symbols X n) := by
  constructor
  · intro x
    apply atMost_of_cover ((sumChoices (a^n) (symbols X n x)).map (· :: symbols X n x))
    · simp [sumChoices, symbols, hm]
    · rintro _ ⟨y, he, rfl⟩
      rw [← he]
      exact List.mem_map.mpr ⟨idx n (Y y), mem_sumChoices ha n (X y) (Y y) (hsum y), rfl⟩
  · intro x
    apply atMost_of_cover [symbols X n x] (by simp)
    rintro _ ⟨y, he, rfl⟩
    exact List.mem_singleton.mpr (List.cons.inj he).2

/-! ## Squeezing block entropy rates

`IsRate F r` expresses convergence of F(n)/n to r by lower and upper
tests. The two elementary order assumptions below hold over the reals.
They are kept explicit to avoid requiring a theory of limits in Std. -/

def IsRate (F : Nat → R) (r : R) : Prop :=
  (∀ p, p < r → ∃ N : Nat, ∀ n : Nat, N ≤ n → (n : R) * p ≤ F n) ∧
  (∀ q, r < q → ∃ N : Nat, ∀ n : Nat, N ≤ n → F n ≤ (n : R) * q)

theorem rate_le_of_bounded_error
    (dense : ∀ x y : R, x < y → ∃ z, x < z ∧ z < y)
    (arch : ∀ d C : R, 0 < d → ∃ k : Nat, C < (k : R) * d)
    {F G : Nat → R} {r s : R} (hF : IsRate F r) (hG : IsRate G s)
    (C : R) (h : ∀ n, F n ≤ G n + C) : r ≤ s := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨p, hsp, hpr⟩ := dense s r (Std.not_le.mp hnot)
  obtain ⟨q, hpq, hqr⟩ := dense p r hpr
  obtain ⟨i, hi⟩ := hF.1 q hqr
  obtain ⟨j, hj⟩ := hG.2 p hsp
  obtain ⟨k, hk⟩ := arch (q-p) C (by grind)
  let n := i + j + k
  have hlo := hi n (by omega)
  have hhi := hj n (by omega)
  have herr := h n
  have hkn : (k : R) ≤ (n : R) := OrderedRing.natCast_le_natCast_of_le k n (by omega)
  have hgap := OrderedRing.mul_le_mul_of_nonneg_right hkn (show 0 ≤ q-p by grind)
  rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg,
    Semiring.left_distrib, Ring.mul_neg] at hgap
  rw [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg] at hk
  grind

theorem bounded_error_rate_eq
    (dense : ∀ x y : R, x < y → ∃ z, x < z ∧ z < y)
    (arch : ∀ d C : R, 0 < d → ∃ k : Nat, C < (k : R) * d)
    {F G : Nat → R} {r s : R} (hF : IsRate F r) (hG : IsRate G s)
    (C D : R) (h₁ : ∀ n, F n ≤ G n + C) (h₂ : ∀ n, G n ≤ F n + D) :
    r = s :=
  Std.le_antisymm (rate_le_of_bounded_error dense arch hF hG C h₁)
    (rate_le_of_bounded_error dense arch hG hF D h₂)

/-- The external finite entropy input. For Shannon entropy take P to
mean a measurable finite-valued observable and cost k = log k for k > 0.
The chain rule and the support bound on conditional entropy give this
inequality. Their analytic proof is outside this file. -/
def FiniteEntropyBound (P : (Ω → List Nat) → Prop) (H : (Ω → List Nat) → R)
    (cost : Nat → R) : Prop :=
  ∀ f g, P f → P g → ∀ k, 0 < k → Fibers k f g → H g ≤ H f + cost k

/-- Use with `projection_fibers` for the map to canonical cells, or with
`joint_fibers` to adjoin the sum block. Rate existence is an input.
The error bound is derived from the finite entropy law at every depth. -/
theorem rate_eq_of_fibers
    (dense : ∀ x y : R, x < y → ∃ z, x < z ∧ z < y)
    (arch : ∀ d C : R, 0 < d → ∃ k : Nat, C < (k : R) * d)
    {P : (Ω → List Nat) → Prop} {H : (Ω → List Nat) → R} {cost : Nat → R}
    (hH : FiniteEntropyBound P H cost)
    {F G : Nat → Ω → List Nat} {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (hp : ∀ n, P (F n) ∧ P (G n))
    (hfib : ∀ n, Fibers k (F n) (G n) ∧ Fibers l (G n) (F n))
    {r s : R} (hF : IsRate (fun n => H (F n)) r) (hG : IsRate (fun n => H (G n)) s) :
    r = s :=
  bounded_error_rate_eq dense arch hF hG (cost l) (cost k)
    (fun n => hH _ _ (hp n).2 (hp n).1 l hl (hfib n).2)
    (fun n => hH _ _ (hp n).1 (hp n).2 k hk (hfib n).1)

section Applications

variable {P : (Ω → List Nat) → Prop} {H : (Ω → List Nat) → R} {cost : Nat → R}
  (dense : ∀ x y : R, x < y → ∃ z, x < z ∧ z < y)
  (arch : ∀ d C : R, 0 < d → ∃ k : Nat, C < (k : R) * d)
  (hH : FiniteEntropyBound P H cost)
include dense arch hH

theorem projection_rate_eq (ha : 2 ≤ a) (X : Ω → List (Row a R)) (m : Nat)
    (hm : ∀ x, (X x).length = m) (hp : ∀ n, P (symbols X n) ∧ P (cells X n))
    {r s : R} (hs : IsRate (fun n => H (symbols X n)) r)
    (hc : IsRate (fun n => H (cells X n)) s) : r = s :=
  rate_eq_of_fibers dense arch hH (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    hp (projection_fibers ha X m hm) hs hc

theorem joint_rate_eq (ha : 2 ≤ a) (X : Ω → List (Row a R)) (Y : Ω → Row a R)
    (m : Nat) (hm : ∀ x, (X x).length = m) (hsum : ∀ x, IsSum (X x) (Y x))
    (hp : ∀ n, P (symbols X n) ∧ P (joint X Y n))
    {r s : R} (hs : IsRate (fun n => H (symbols X n)) r)
    (hj : IsRate (fun n => H (joint X Y n)) s) : r = s :=
  rate_eq_of_fibers dense arch hH (by omega) (by decide) hp
    (joint_fibers ha X Y m hm hsum) hs hj

end Applications

#print axioms trunc_eq_iff
#print axioms tail_bounds
#print axioms canonical_isCell
#print axioms endpoint_cells
#print axioms two_choices
#print axioms block_support
#print axioms correction_range
#print axioms sum_support
#print axioms paper_sum_support
#print axioms projection_fibers
#print axioms joint_fibers
#print axioms bounded_error_rate_eq
#print axioms rate_eq_of_fibers
#print axioms projection_rate_eq
#print axioms joint_rate_eq

end SymbolicCarries
