import Std

/-!
# Choosing an offset for nonoverlapping blocks

Digits are numbered 0 through n-1. A full block of length b starts at an
integer s with 0 ≤ s ≤ n-b. The indicator of bad starts is an arbitrary
Boolean function. For ε = p/q, all fraction comparisons are made by
cross-multiplication, with q positive.

The proof counts every start once across the b offsets, proves separation
and coverage, and obtains the factor 3 from the factor 2 in the input count.
The analytic or probabilistic estimate for that input count is not part of
this lemma.
-/

namespace Offsets

/-- Sum on the half-open interval [0, k). -/
def total (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | k+1 => total k f + f k

private theorem total_add (k : Nat) (f g : Nat → Nat) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total, ih]; omega

private theorem total_scale (k c : Nat) (f : Nat → Nat) :
    total k (fun i => c * f i) = c * total k f := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp only [total, ih, Nat.mul_add]

private theorem total_zero (k : Nat) : total k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem total_one (k : Nat) : total k (fun _ => 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, ih]

private theorem total_single (k a w : Nat) :
    total k (fun r => if a = r then w else 0) = if a < k then w else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih]
    split <;> split <;> split <;> omega

/-- Weighted count over starts s < N belonging to residue r. -/
def onOffset (N b r : Nat) (w : Nat → Nat) : Nat :=
  total N (fun s => if s % b = r then w s else 0)

/-- Adding the new start N affects exactly one residue. Thus the partition
identity holds for both unit weights and indicators of bad starts. -/
theorem partition_offsets (N b : Nat) (hb : 0 < b) (w : Nat → Nat) :
    total b (fun r => onOffset N b r w) = total N w := by
  induction N with
  | zero => exact total_zero b
  | succ N ih =>
    change total b (fun r => onOffset N b r w + (if N % b = r then w N else 0)) =
      total N w + w N
    rw [total_add b (fun r => onOffset N b r w)
      (fun r => if N % b = r then w N else 0), ih, total_single, ite_eq_left (Nat.mod_lt N hb)]

private theorem total_mono_length (f : Nat → Nat) {k l : Nat} (h : k ≤ l) :
    total k f ≤ total l f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- There is a residue whose two weighted totals compare in the same
direction as their sums. The nonempty index range is essential here. -/
private theorem some_le_of_total_le {b : Nat} (hb : 0 < b) (f g : Nat → Nat)
    (h : total b f ≤ total b g) : ∃ r, r < b ∧ f r ≤ g r := by
  apply Classical.byContradiction
  intro none
  have strict : ∀ i, i < b → g i < f i :=
    fun i hi => Nat.not_le.mp (fun hle => none ⟨i, hi, hle⟩)
  have prefix_le : ∀ k, k ≤ b → total k g ≤ total k f := by
    intro k
    induction k with
    | zero => exact fun _ => Nat.le_refl _
    | succ k ih =>
      intro hk
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (Nat.le_of_lt (strict k hk))
  cases b with
  | zero => exact (Nat.lt_irrefl 0) hb
  | succ k =>
    have lt : total (k+1) g < total (k+1) f :=
      Nat.add_lt_add_of_le_of_lt (prefix_le k (Nat.le_succ k)) (strict k (Nat.lt_succ_self k))
    exact (Nat.not_le.mpr lt) h

/-- Each full run of b consecutive starts beginning at a multiple of b
contains the start with residue r. -/
private theorem count_full_runs (k b r : Nat) (hr : r < b) :
    k ≤ onOffset (b*k) b r (fun _ => 1) := by
  let f := fun s : Nat => if s % b = r then 1 else 0
  change k ≤ total (b*k) f
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hmid : k ≤ total (b*k + r) f :=
      Nat.le_trans ih (total_mono_length f (Nat.le_add_right _ _))
    have hvalue : f (b*k + r) = 1 := by
      simp only [f, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, ite_true]
    have hstep : k + 1 ≤ total (b*k + r + 1) f := by
      rw [total, hvalue]
      exact Nat.succ_le_succ hmid
    apply Nat.le_trans hstep
    apply total_mono_length
    rw [Nat.mul_succ]
    omega

/-- The number of admissible starts, used below only when n ≥ b. -/
def starts (n b : Nat) := n - b + 1

def blocks (n b r : Nat) := onOffset (starts n b) b r (fun _ => 1)

def badCount (n b : Nat) (bad : Nat → Bool) :=
  total (starts n b) (fun s => (bad s).toNat)

def badAt (n b r : Nat) (bad : Nat → Bool) :=
  onOffset (starts n b) b r (fun s => (bad s).toNat)

/-- Each counted block fits inside the n digits. -/
theorem fits {s n b : Nat} (hnb : b ≤ n) :
    s < starts n b ↔ s + b ≤ n := by
  unfold starts
  omega

/-- Distinct starts in the same offset have disjoint half-open blocks. -/
theorem separated {s t b r : Nat} (hs : s % b = r) (ht : t % b = r)
    (hlt : s < t) : s + b ≤ t := by
  have es := Nat.mod_add_div s b
  have et := Nat.mod_add_div t b
  have hq : s / b < t / b := by
    apply Nat.not_le.mp
    intro h
    have := Nat.mul_le_mul_left b h
    omega
  have hmul := Nat.mul_le_mul_left b (show s / b + 1 ≤ t / b from hq)
  rw [Nat.mul_succ] at hmul
  omega

/-- Since the blocks fit and are disjoint, b times their count is the
number of covered digits. The same bound holds for every offset. -/
theorem coverage {n b r : Nat} (hb : 0 < b) (hr : r < b) :
    n - 2*b ≤ b * blocks n b r := by
  let N := starts n b
  have hk : N / b ≤ blocks n b r := by
    apply Nat.le_trans (count_full_runs (N/b) b r hr)
    exact total_mono_length _ (Nat.mul_div_le N b)
  have hmul := Nat.mul_le_mul_left b hk
  have hdiv := Nat.div_add_mod N b
  have hmod := Nat.mod_lt N hb
  have hN : N = n - b + 1 := rfl
  omega

/-- The weighted pigeonhole estimate before specializing the constants. -/
theorem choose_ratio {n b c q : Nat} (hb : 0 < b) (bad : Nat → Bool)
    (bound : q * badCount n b bad ≤ c * starts n b) :
    ∃ r, r < b ∧ q * badAt n b r bad ≤ c * blocks n b r := by
  apply some_le_of_total_le hb (fun r => q * badAt n b r bad) (fun r => c * blocks n b r)
  unfold badAt blocks
  rw [total_scale, total_scale b c, partition_offsets _ b hb, partition_offsets _ b hb,
    total_one]
  exact bound

/-- For ε = p/q, at most 2εn bad starts imply a bad fraction at most
3ε on some offset, with at least n-2b digits covered. The positivity
conclusions certify that the fraction has a nonzero denominator. -/
theorem offset_pigeonhole {n b p q : Nat} (hb : 0 < b) (hn : 3*b ≤ n)
    (hq : 0 < q) (bad : Nat → Bool) (few : q * badCount n b bad ≤ 2*p*n) :
    ∃ r, r < b ∧ 0 < q * blocks n b r ∧
      q * badAt n b r bad ≤ 3*p * blocks n b r ∧ n - 2*b ≤ b * blocks n b r := by
  have arithmetic : 2*n ≤ 3 * starts n b := by
    unfold starts
    omega
  have scaled : 2*p*n ≤ 3*p * starts n b := by
    rw [Nat.mul_comm 2 p, Nat.mul_comm 3 p, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left p arithmetic
  obtain ⟨r, hr, ratio⟩ := choose_ratio hb bad (Nat.le_trans few scaled)
  have covered := coverage (n := n) hb hr
  have hpos : 0 < blocks n b r := by
    apply Nat.not_le.mp
    intro h
    have hz : blocks n b r = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, Nat.mul_zero] at covered
    omega
  exact ⟨r, hr, Nat.mul_pos hq hpos, ratio, covered⟩

#print axioms partition_offsets
#print axioms separated
#print axioms coverage
#print axioms offset_pigeonhole

end Offsets
