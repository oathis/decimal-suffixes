import RealScales
import VisitDyadic

/-!
# A single subsequence for the decimal argument

The scale is the actual floor of 2^j/(C log(2^j)). No covering hypothesis
is needed here. The selected set of marked integers has both a cardinal
lower bound and small information cost relative to its density. The mark
function need not be dense among primes.
-/
open Filter Finset EntropyScales VisitBounds.Dyadic
noncomputable section
namespace ChosenScales

def slice (A : ℕ → Bool) (x k : ℕ) : Finset ℕ :=
  ((range k).filter (fun i => A (x+i))).image (fun i => x+i)

theorem slice_count (A : ℕ → Bool) (x k : ℕ) :
    (slice A x k).card = countFrom A x k := by
  unfold slice
  rw [card_image_of_injective _ (fun i j h => Nat.add_left_cancel h)]
  induction k with
  | zero => simp [countFrom]
  | succ k ih =>
    rw [range_add_one, countFrom, filter_insert]
    have h : k ∉ (range k).filter (fun i => A (x+i)) :=
      fun hm => Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp hm).1)
    split
    · rw [card_insert_of_notMem h, ih]
    · simpa using ih

def marked (A : ℕ → Bool) (x : ℕ) := slice A x (x+1)

theorem mem_marked (A : ℕ → Bool) (x p : ℕ) :
    p ∈ marked A x ↔ x ≤ p ∧ p ≤ 2*x ∧ A p = true := by
  simp only [marked, slice, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    exact ⟨by omega, by omega, h⟩
  · rintro ⟨l, u, h⟩
    exact ⟨p-x, ⟨by omega, by rwa [Nat.add_sub_of_le l]⟩, Nat.add_sub_of_le l⟩

def N (A : ℕ → Bool) (C : ℝ) (j : ℕ) := (marked A (X C j)).card

theorem density_eq (A : ℕ → Bool) (C : ℝ) (j : ℕ) :
    realDensity A (X C) j = (N A C j : ℝ) / X C j := by
  rw [N, marked, slice_count]
  rfl

structure Good (A : ℕ → Bool) (C : ℝ) (H : ℕ → ℝ) (f : ℕ → ℕ) : Prop where
  strict : StrictMono f
  late : ∀ i, i < f i
  positive : ∀ i, 0 < X C (f i)
  count : ∀ i, 0 < N A C (f i)
  dense : ∀ i, X C (f i) ≤ (f i)^2 * N A C (f i)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    normalizedInfo H (f i) < ε * ((N A C (f i) : ℝ) / X C (f i))

theorem choose {C : ℝ} (hC : 0 < C) (A : ℕ → Bool) (H : ℕ → ℝ)
    (nonneg : ∀ n, 0 ≤ H n) (sub : ∀ m n, H (m+n) ≤ H m + H n)
    (diverge : ∀ B : ℝ, ∃ n, B < reciprocalSum A n) :
    ∃ f, Good A C H f := by
  obtain ⟨J, hj⟩ := eventually_atTop.mp ((cover hC).and (eventually_ge_atTop (2 : ℕ)))
  obtain ⟨f, mono, bound, sm⟩ := realScaleLimit H nonneg sub A (X C) J (hj J le_rfl).2
    (fun j h => (hj j h).1.1) (fun j h => (hj j h).1.2.1)
    (fun j h => (hj j h).1.2.2) diverge
  have late (i) : i < f i := by
    induction i with
    | zero => exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) (hj J le_rfl).2) (bound 0).1
    | succ i ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (mono (Nat.lt_succ_self _))
  have xp (i) := (hj _ (bound i).1).1.1
  have count (i) : 0 < N A C (f i) := by
    have h := (bound i).2.2
    rw [density_eq] at h
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, Nat.cast_zero, zero_div] at h
    exact lt_irrefl _ h
  refine ⟨f, mono, late, xp, count, ?_, ?_⟩
  · intro i
    have h := (bound i).2.1
    have jp : (0:ℝ) < f i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (late i))
    rw [density_eq, div_le_div_iff₀ (pow_pos jp 2) (Nat.cast_pos.mpr (xp i)),
      one_mul, mul_comm (N A C (f i) : ℝ)] at h
    exact_mod_cast h
  · intro ε he
    obtain ⟨k, hk⟩ := sm ε he
    filter_upwards [eventually_ge_atTop k] with i hi
    have h := (div_lt_iff₀ (bound i).2.2).mp (hk i hi).2
    rwa [density_eq] at h

#print axioms slice_count
#print axioms mem_marked
#print axioms choose
end ChosenScales
