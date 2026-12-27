import SymbolicCarries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-a coding with real values and reduction modulo one

Every digit stream has a value in the closed interval [0,1].
Canonical representatives of circle points lie in [0,1). The operations
on representatives throughout are multiplication and addition modulo one.
Continuity is asserted for the real-valued lift on the full shift, not
for reduction modulo one as a map to a half-open real interval.
-/

open SymbolicCarries
open scoped Topology
open Filter Set
noncomputable section
namespace CircleDigits

variable {a : ℕ}

def partialValue (d : Digits a) (n : ℕ) : ℝ :=
  (trunc d n : ℝ) / (↑(a^n : ℕ) : ℝ)

def value (d : Digits a) : ℝ := sSup (Set.range (partialValue d))

theorem power_pos (ha : 2 ≤ a) (n : ℕ) : (0 : ℝ) < ↑(a^n : ℕ) :=
  Nat.cast_pos.mpr (Nat.pow_pos (by omega))

theorem partial_lt_one (ha : 2 ≤ a) (d : Digits a) (n : ℕ) :
    partialValue d n < 1 := by
  rw [partialValue, div_lt_iff₀ (power_pos ha n), one_mul]
  exact Nat.cast_lt.mpr (trunc_lt d n)

theorem partial_le (ha : 2 ≤ a) (d : Digits a) (n : ℕ) :
    partialValue d n ≤ value d := by
  have b : BddAbove (Set.range (partialValue d)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (partial_lt_one ha d m).le
  exact le_csSup b (Set.mem_range_self n)

/-- The real supremum supplies both fields of the symbolic value witness. -/
def row (ha : 2 ≤ a) (d : Digits a) : Row a ℝ where
  digits := d
  value := value d
  upper n := (div_le_iff₀' (power_pos ha n)).mp (partial_le ha d n)
  least := by
    intro p q hq h
    have qp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [← le_div_iff₀' qp]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    unfold partialValue
    rw [div_le_div_iff₀ (power_pos ha n) qp]
    exact_mod_cast h n

theorem bounds (ha : 2 ≤ a) (d : Digits a) (n : ℕ) :
    (trunc d n : ℝ) ≤ (↑(a^n : ℕ) : ℝ) * value d ∧
    (↑(a^n : ℕ) : ℝ) * value d ≤ (trunc d n : ℝ) + 1 :=
  tail_bounds ha n (row ha d)

theorem range_value (ha : 2 ≤ a) (d : Digits a) : value d ∈ Icc (0:ℝ) 1 := by
  simpa only [trunc, pow_zero, Nat.cast_zero, Nat.cast_one, one_mul, zero_add, mem_Icc]
    using bounds ha d 0

theorem large_power (ha : 2 ≤ a) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 1 < (↑(a^n : ℕ) : ℝ) * ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  exact ⟨n, (div_lt_iff₀ he).mp (hn.trans (Nat.cast_lt.mpr (Nat.lt_pow_self ha)))⟩

theorem eq_of_bounds (ha : 2 ≤ a) (d : Digits a) {x : ℝ}
    (h : ∀ n, (trunc d n : ℝ) ≤ (↑(a^n : ℕ) : ℝ) * x ∧
      (↑(a^n : ℕ) : ℝ) * x ≤ (trunc d n : ℝ) + 1) :
    value d = x := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact (div_le_iff₀' (power_pos ha n)).mpr (h n).1
  · by_contra! hlt
    obtain ⟨n, hn⟩ := large_power ha (sub_pos.mpr hlt)
    rw [mul_sub] at hn
    linarith [(bounds ha d n).1, (h n).2]

theorem row_unique (ha : 2 ≤ a) (r : Row a ℝ) :
    value r.digits = r.value :=
  eq_of_bounds ha r.digits (fun n => tail_bounds ha n r)

theorem partial_limit (ha : 2 ≤ a) (d : Digits a) :
    Tendsto (partialValue d) atTop (𝓝 (value d)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := large_power ha (sub_pos.mpr hx)
    apply (eventually_ge_atTop n).mono
    intro m hm
    have le : (↑(a^n : ℕ) : ℝ) ≤ ↑(a^m : ℕ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) hm)
    have h := hn.trans_le (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr hx.le))
    rw [mul_sub] at h
    rw [partialValue, lt_div_iff₀' (power_pos ha m)]
    linarith [(bounds ha d m).2]
  · intro x hx
    exact Eventually.of_forall (fun n => (partial_le ha d n).trans_lt hx)

def shift (d : Digits a) : Digits a := fun n => d (n+1)

theorem trunc_shift (d : Digits a) (n : ℕ) :
    trunc d (n+1) = a^n * (d 0).val + trunc (shift d) n := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [trunc, ih, trunc, pow_succ']
    unfold shift
    ring

/-- The identity also holds for streams ending with maximal digits. -/
theorem shift_value (ha : 2 ≤ a) (d : Digits a) :
    value (shift d) = (a : ℝ) * value d - ↑(d 0).val := by
  apply eq_of_bounds ha
  intro n
  have b := bounds ha d (n+1)
  rw [trunc_shift d n, Nat.cast_add, Nat.cast_mul, pow_succ, Nat.cast_mul] at b
  rw [mul_sub, ← mul_assoc]
  constructor <;> linarith

abbrev Point := Set.Ico (0 : ℝ) 1

def reduce (x : ℝ) : Point := ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩
def imagePoint (d : Digits a) : Point := reduce (value d)
def times (a : ℕ) (x : Point) : Point := reduce (a * x.val)

theorem reduce_eq (x y : ℝ) :
    reduce x = reduce y ↔ ∃ w : ℤ, x = y + (w : ℝ) := by
  rw [Subtype.ext_iff]
  change Int.fract x = Int.fract y ↔ _
  rw [Int.fract_eq_fract]
  exact exists_congr fun w => sub_eq_iff_eq_add'

theorem reduce_val (x : Point) : reduce x.val = x :=
  Subtype.ext (Int.fract_eq_self.mpr x.property)

theorem shift_factor (ha : 2 ≤ a) (d : Digits a) :
    imagePoint (shift d) = times a (imagePoint d) := by
  apply Subtype.ext
  change Int.fract (value (shift d)) = Int.fract ((a : ℝ) * Int.fract (value d))
  rw [shift_value ha, ← Int.cast_natCast (d 0).val, Int.fract_sub_intCast]
  apply Int.fract_eq_fract.mpr
  refine ⟨(a : ℤ) * ⌊value d⌋, ?_⟩
  rw [← mul_sub, Int.cast_mul, Int.cast_natCast]
  exact congrArg ((a : ℝ) * ·) (by linarith [Int.floor_add_fract (value d)])

/-! ## Canonical lift -/

def orbit (a : ℕ) (x : Point) : ℕ → Point
  | 0 => x
  | n+1 => times a (orbit a x n)

theorem digit_lt (ha : 2 ≤ a) (x : Point) : ⌊(a : ℝ) * x.val⌋₊ < a := by
  have pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  rw [Nat.floor_lt (mul_nonneg pos.le x.property.1)]
  exact mul_lt_of_lt_one_right pos x.property.2

def encode (ha : 2 ≤ a) (x : Point) : Digits a :=
  fun n => ⟨⌊(a : ℝ) * (orbit a x n).val⌋₊, digit_lt ha _⟩

theorem orbit_after (a : ℕ) (x : Point) (n : ℕ) :
    orbit a (times a x) n = orbit a x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (times a) ih

theorem encode_times (ha : 2 ≤ a) (x : Point) :
    encode ha (times a x) = shift (encode ha x) := by
  funext n
  apply Fin.ext
  simp only [encode, shift, orbit_after]

theorem orbit_identity (ha : 2 ≤ a) (x : Point) (n : ℕ) :
    (↑(a^n : ℕ) : ℝ) * x.val =
      (trunc (encode ha x) n : ℝ) + (orbit a x n).val := by
  induction n with
  | zero => simp [orbit, trunc]
  | succ n ih =>
    have h : ((encode ha x n).val : ℝ) + (orbit a x (n+1)).val =
        (a : ℝ) * (orbit a x n).val := by
      let y := (a : ℝ) * (orbit a x n).val
      have ypos : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (orbit a x n).property.1
      change (⌊y⌋₊ : ℝ) + Int.fract y = y
      have E : ⌊y⌋ = (⌊y⌋₊ : ℤ) := by
        rw [Int.floor_eq_iff, Int.cast_natCast]
        exact ⟨Nat.floor_le ypos, Nat.lt_floor_add_one y⟩
      simpa only [E, Int.cast_natCast] using Int.floor_add_fract y
    rw [pow_succ', Nat.cast_mul, mul_assoc, ih, trunc, Nat.cast_add, Nat.cast_mul,
      add_assoc, h, mul_add]

theorem prefix_floor (ha : 2 ≤ a) (x : Point) (n : ℕ) :
    trunc (encode ha x) n = ⌊(↑(a^n : ℕ) : ℝ) * x.val⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (mul_nonneg (power_pos ha n).le x.property.1),
    orbit_identity ha x n]
  exact ⟨le_add_of_nonneg_right (orbit a x n).property.1,
    add_lt_add_right (orbit a x n).property.2 _⟩

theorem encode_value (ha : 2 ≤ a) (x : Point) :
    value (encode ha x) = x.val := by
  apply eq_of_bounds ha
  intro n
  rw [prefix_floor]
  exact ⟨Nat.floor_le (mul_nonneg (power_pos ha n).le x.property.1),
    (Nat.lt_floor_add_one _).le⟩

theorem right_inverse (ha : 2 ≤ a) : Function.RightInverse (encode ha) imagePoint := by
  intro x
  rw [imagePoint, encode_value, reduce_val]

theorem encode_terminates (ha : 2 ≤ a) {x : Point} (n k : ℕ)
    (hx : (↑(a^n : ℕ) : ℝ) * x.val = k) :
    ∀ j, n ≤ j → (encode ha x j).val = 0 := by
  have hz : (orbit a x n).val = 0 := by
    have h := orbit_identity ha x n
    rw [prefix_floor, hx, Nat.floor_natCast] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  intro j hj
  have hjz : (orbit a x j).val = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact hz
    | succ j hj ih =>
      change Int.fract ((a : ℝ) * (orbit a x j).val) = 0
      rw [ih, mul_zero, Int.fract_zero]
  simp only [encode, hjz, mul_zero, Nat.floor_zero]

theorem prefix_isCell (ha : 2 ≤ a) (n : ℕ) (x : Point) :
    IsCell (a^n) x.val (trunc (encode ha x) n) := by
  refine ⟨trunc_lt _ _, 0, ?_⟩
  rw [mul_zero, add_zero, Int.cast_natCast, prefix_floor]
  exact ⟨Nat.floor_le (mul_nonneg (power_pos ha n).le x.property.1),
    Nat.lt_floor_add_one _⟩

theorem canonical_prefix (ha : 2 ≤ a) (n : ℕ) (r : Row a ℝ) :
    trunc (encode ha (reduce r.value)) n = canonical n r := by
  apply cell_unique _ (canonical_isCell ha n r)
  obtain ⟨hlt, z, hl, hu⟩ := prefix_isCell ha n (reduce r.value)
  refine ⟨hlt,z + ⌊r.value⌋, ?_⟩
  push_cast at hl hu ⊢
  change _ ≤ _ * Int.fract r.value at hl
  change _ * Int.fract r.value < _ at hu
  have H := congrArg ((a : ℝ)^n * ·) (Int.floor_add_fract r.value)
  constructor <;> linarith

/-! ## Continuity and measurability -/

theorem prefix_near (ha : 2 ≤ a) (d : Digits a) (n : ℕ) :
    ∀ᶠ e in 𝓝 d, trunc e n = trunc d n := by
  have h : ∀ᶠ e in 𝓝 d, ∀ i ∈ Finset.range n, e i = d i := by
    rw [eventually_all_finset]
    intro i _
    have H : Tendsto (fun e : Digits a => e i) (𝓝 d) (𝓝 (d i)) :=
      (continuous_apply i).continuousAt
    rw [nhds_discrete (Fin a), tendsto_pure] at H
    exact H
  exact h.mono (fun e he => (trunc_eq_iff ha e d n).mpr
    (fun i hi => he i (Finset.mem_range.mpr hi)))

theorem continuous_value (ha : 2 ≤ a) : Continuous (value (a := a)) := by
  rw [continuous_iff_continuousAt]
  intro d
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n, hn⟩ := large_power ha he
  apply (prefix_near ha d n).mono
  intro e h
  have hb := bounds ha e n
  rw [h] at hb
  rw [Real.dist_eq, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ (power_pos ha n).le
    rw [mul_neg, mul_sub]
    linarith [(bounds ha d n).2]
  · apply lt_of_mul_lt_mul_left _ (power_pos ha n).le
    rw [mul_sub]
    linarith [(bounds ha d n).1]

theorem continuous_shift : Continuous (shift (a := a)) :=
  continuous_pi_iff.mpr (fun i => continuous_apply (i+1))

theorem measurable_reduce : Measurable reduce := by
  have cast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have fl : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  exact (measurable_id.sub (cast.comp fl)).subtype_mk

theorem measurable_imagePoint (ha : 2 ≤ a) : Measurable (imagePoint (a := a)) :=
  measurable_reduce.comp (continuous_value ha).measurable

theorem measurable_times (a : ℕ) : Measurable (times a) :=
  measurable_reduce.comp (measurable_subtypeVal.const_mul (a : ℝ))

theorem measurable_orbit (a n : ℕ) : Measurable (fun x => orbit a x n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact (measurable_times a).comp ih

theorem measurable_encode (ha : 2 ≤ a) : Measurable (encode ha) := by
  apply Measurable.of_eval
  intro n
  let toFin : ℕ → Fin a := fun i => ⟨i % a, Nat.mod_lt _ (by omega)⟩
  have fl : Measurable (Nat.floor : ℝ → ℕ) := Nat.floor_mono.measurable
  have H := (measurable_of_countable toFin).comp
    (fl.comp ((measurable_orbit a n).subtypeVal.const_mul (a : ℝ)))
  have h : (fun x => encode ha x n) =
      toFin ∘ Nat.floor ∘ (fun x => (a : ℝ) * (orbit a x n).val) := by
    funext x
    apply Fin.ext
    simp only [Function.comp_apply, toFin, encode, Nat.mod_eq_of_lt (digit_lt ha _)]
  rw [h]
  exact H

/-! ## Finite sums modulo one -/

def sumPoint (xs : List Point) : Point := reduce (xs.map Subtype.val).sum

theorem sum_mod_one (xs : List (Digits a)) :
    sumPoint (xs.map imagePoint) = reduce (xs.map value).sum := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    apply Subtype.ext
    have IH := congrArg Subtype.val ih
    change Int.fract ((List.map Subtype.val (xs.map imagePoint)).sum) =
      Int.fract (xs.map value).sum at IH
    unfold sumPoint
    simp only [List.map_cons, List.sum_cons]
    change Int.fract (Int.fract (value d) + _) = Int.fract (value d + _)
    rw [add_comm, Int.fract_add_fract, add_comm,
      ← Int.fract_add_fract, IH, Int.fract_add_fract]

theorem isSum_iff (ha : 2 ≤ a) (xs : List (Digits a)) (y : Digits a) :
    IsSum (xs.map (row ha)) (row ha y) ↔
      sumPoint (xs.map imagePoint) = imagePoint y := by
  rw [sum_mod_one, imagePoint, reduce_eq]
  unfold IsSum
  rw [List.map_map]
  rfl

def sumStream (ha : 2 ≤ a) (xs : List (Digits a)) : Digits a :=
  encode ha (sumPoint (xs.map imagePoint))

theorem sum_witness (ha : 2 ≤ a) (xs : List (Digits a)) :
    IsSum (xs.map (row ha)) (row ha (sumStream ha xs)) := by
  apply (isSum_iff ha _ _).mpr
  exact (right_inverse ha _).symm

#print axioms row
#print axioms row_unique
#print axioms partial_limit
#print axioms shift_factor
#print axioms encode_times
#print axioms prefix_floor
#print axioms right_inverse
#print axioms encode_terminates
#print axioms canonical_prefix
#print axioms continuous_value
#print axioms measurable_encode
#print axioms isSum_iff
#print axioms sum_witness
end CircleDigits
