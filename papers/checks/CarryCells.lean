import Std

/-!
# Carries, wraps and heavy output cells

This file checks the finite counting step of Section 8 of *Lower dimension
of convolution powers of invariant measures on the circle*. Write N for
the number of cells (in the application N = a^n) and k for the number of
inputs. The arithmetic works for every positive N, including N = 1.

The abstract argument needs the sum z of k prefixes in [0,N), a carry
c < k, and the output cell (z+c) mod N. It is independent of how the
tails were produced. For a common grid of denominator N*D the file also
derives these conditions from the actual input numerators, using exact
integer division. The grid calculation includes cell boundaries.

The mass bounds use finite lists of outcomes with natural weights. Dividing
by positive total weight gives rational probabilities. No limiting argument
from grids to general measures, proof of independence, or entropy theorem
is included.
-/

namespace CarryCells

set_option autoImplicit false

/-! ## Arithmetic of a single output cell -/

/-- A convenient subtraction-free bound for any sum of prefix indices. -/
theorem sum_add_length_le {N : Nat} (ps : List Nat) (hp : ∀ p ∈ ps, p < N) :
    ps.sum + ps.length ≤ ps.length * N := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp₀ := hp p (by simp)
    have hps := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The wrap count is forced to be less than k, even for a maximal carry. -/
theorem wrap_lt {k N z c : Nat} (hN : 0 < N) (hz : z + k ≤ k * N)
    (hc : c < k) : (z + c) / N < k := by
  apply (Nat.div_lt_iff_lt_mul hN).mpr
  omega

/-- Enumerate a cover, permitting repetitions. Subtraction is truncated on
impossible pairs. For a genuine pair the addition identity makes it exact. -/
def candidates (k N y : Nat) : List Nat :=
  (List.range k).flatMap fun w => (List.range k).map fun c => y + N * w - c

theorem candidates_length (k N y : Nat) : (candidates k N y).length = k * k := by
  simp only [candidates, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate_nat]

theorem mem_candidates {k N y z c : Nat} (hN : 0 < N) (hz : z + k ≤ k * N)
    (hc : c < k) (hy : y = (z + c) % N) : z ∈ candidates k N y := by
  refine List.mem_flatMap.mpr ⟨(z + c) / N, List.mem_range.mpr (wrap_lt hN hz hc), ?_⟩
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc,
    Nat.sub_eq_of_eq_add (by rw [hy, Nat.mod_add_div])⟩

private theorem nodup_length_le (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ z ∈ xs, z ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    have hx := hsub x (by simp)
    have hlen : 0 < ys.length := List.length_pos_of_mem hx
    have h := ih (ys.erase x) hrest (by
      intro z hz
      have hne : z ≠ x := by
        intro heq
        exact hnot (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem _ hz)))
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

/-- Every list of distinct attainable integer sums for a fixed cell has
at most k² entries. Each witness can have its own carry and prefix list. -/
theorem distinct_sums_le {k N y : Nat} (hN : 0 < N) (zs : List Nat)
    (hnd : zs.Nodup)
    (h : ∀ z ∈ zs, ∃ (ps : List Nat) (c : Nat), ps.length = k ∧
        (∀ p ∈ ps, p < N) ∧ ps.sum = z ∧ c < k ∧ y = (z + c) % N) :
    zs.length ≤ k * k := by
  rw [← candidates_length k N y]
  apply nodup_length_le _ _ hnd
  intro z hz
  obtain ⟨ps, c, hlen, hp, heq, hc, hy⟩ := h z hz
  have hbound := sum_add_length_le ps hp
  rw [hlen, heq] at hbound
  exact mem_candidates hN hbound hc hy

/-! ## Derivation on an exact grid -/

/-- x represents the point x / (N*D). Thus x / D in Nat is its prefix. -/
def prefixes (D : Nat) (xs : List Nat) : List Nat := xs.map (· / D)

def tails (D : Nat) (xs : List Nat) : List Nat := xs.map (· % D)

def carry (D : Nat) (xs : List Nat) : Nat := (tails D xs).sum / D

def wraps (N D : Nat) (xs : List Nat) : Nat := xs.sum / (N * D)

/-- Reduce the sum on the circle first, then read its half-open cell. -/
def cell (N D : Nat) (xs : List Nat) : Nat := xs.sum % (N * D) / D

theorem grid_prefix_bound {N D : Nat} (hD : 0 < D) (xs : List Nat)
    (hxs : ∀ x ∈ xs, x < N * D) : (prefixes D xs).sum + xs.length ≤ xs.length * N := by
  have hp : ∀ p ∈ prefixes D xs, p < N := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact (Nat.div_lt_iff_lt_mul hD).mpr (hxs x hx)
  simpa only [prefixes, List.length_map] using sum_add_length_le _ hp

theorem carry_lt {D : Nat} (hD : 0 < D) (xs : List Nat) (hk : 0 < xs.length) :
    carry D xs < xs.length := by
  have ht : ∀ t ∈ tails D xs, t < D := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact Nat.mod_lt x hD
  have hb := sum_add_length_le _ ht
  simp only [tails, List.length_map] at hb
  unfold carry tails
  apply (Nat.div_lt_iff_lt_mul hD).mpr
  omega

theorem wraps_lt {N D : Nat} (hN : 0 < N) (hD : 0 < D) (xs : List Nat)
    (hk : 0 < xs.length) (hxs : ∀ x ∈ xs, x < N * D) :
    wraps N D xs < xs.length := by
  have hb := sum_add_length_le xs hxs
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hN hD)).mpr
  omega

private theorem sum_decomp (D : Nat) (xs : List Nat) :
    D * (prefixes D xs).sum + (tails D xs).sum = xs.sum := by
  unfold prefixes tails
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hx := Nat.div_add_mod x D
    omega

theorem prefix_add_carry {D : Nat} (hD : 0 < D) (xs : List Nat) :
    (prefixes D xs).sum + carry D xs = xs.sum / D := by
  unfold carry
  rw [← Nat.mul_add_div hD, sum_decomp]

theorem grid_cell_eq {D : Nat} (hD : 0 < D) (N : Nat) (xs : List Nat) :
    cell N D xs = ((prefixes D xs).sum + carry D xs) % N := by
  rw [cell, Nat.mod_mul_left_div_self, prefix_add_carry hD]

/-- Exact additive form of z = y + N*w - c. There is no rounding ambiguity. -/
theorem grid_identity {D : Nat} (hD : 0 < D) (N : Nat) (xs : List Nat) :
    (prefixes D xs).sum + carry D xs = cell N D xs + N * wraps N D xs := by
  rw [grid_cell_eq hD, prefix_add_carry hD, wraps, Nat.mul_comm N D,
    ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

theorem grid_mem_candidates {N D : Nat} (hN : 0 < N) (hD : 0 < D)
    (xs : List Nat) (hk : 0 < xs.length) (hxs : ∀ x ∈ xs, x < N * D) :
    (prefixes D xs).sum ∈ candidates xs.length N (cell N D xs) :=
  mem_candidates hN (grid_prefix_bound hD xs hxs) (carry_lt hD xs hk)
    (grid_cell_eq hD N xs)

/-! ## Weighted finite events -/

variable {α : Type}

/-- Finite mass in common integer units. Repeated outcomes are allowed. -/
def mass (w : α → Nat) (p : α → Prop) [DecidablePred p] (Ω : List α) : Nat :=
  (Ω.map fun x => if p x then w x else 0).sum

def total (w : α → Nat) (Ω : List α) : Nat := (Ω.map w).sum

private theorem mass_le_total (w : α → Nat) (p : α → Prop) [DecidablePred p]
    (Ω : List α) : mass w p Ω ≤ total w Ω := by
  induction Ω with
  | nil => simp [mass, total]
  | cons x Ω ih =>
    simp only [mass, total, List.map_cons, List.sum_cons] at ih ⊢
    split <;> omega

private theorem mass_subadd (w : α → Nat) (Ω : List α) (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ x ∈ Ω, p x → q x ∨ r x) :
    mass w p Ω ≤ mass w q Ω + mass w r Ω := by
  induction Ω with
  | nil => simp [mass]
  | cons x Ω ih =>
    have hx := h x (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [mass, List.map_cons, List.sum_cons] at ht ⊢
    grind

private theorem mass_disjoint (w : α → Nat) (Ω : List α) (p q r : α → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hd : ∀ x, p x → ¬ q x) (h : ∀ x, p x ∨ q x → r x) :
    mass w p Ω + mass w q Ω ≤ mass w r Ω := by
  induction Ω with
  | nil => simp [mass]
  | cons x Ω ih =>
    have hd₀ := hd x
    have hr := h x
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- Union bound. The covering events may overlap and keys may repeat. -/
theorem mass_cover (w : α → Nat) (Ω : List α) (keys : List Nat)
    (events : Nat → α → Prop) [∀ i, DecidablePred (events i)]
    (p : α → Prop) [DecidablePred p] (M : Nat)
    (hcov : ∀ x ∈ Ω, p x → ∃ i ∈ keys, events i x)
    (hb : ∀ i ∈ keys, mass w (events i) Ω ≤ M) :
    mass w p Ω ≤ keys.length * M := by
  induction keys generalizing p with
  | nil =>
    have hnone : ∀ x ∈ Ω, ¬ p x := by
      intro x hx hp
      obtain ⟨i, hi, _⟩ := hcov x hx hp
      simp at hi
    clear hcov hb
    induction Ω with
    | nil => simp [mass]
    | cons x Ω ih =>
      have h := ih (fun t ht => hnone t (List.mem_cons_of_mem _ ht))
      simpa only [mass, List.map_cons, List.sum_cons, ite_eq_right (hnone x (by simp)),
        Nat.zero_add] using h
  | cons i keys ih =>
    have hhead := hb i (by simp)
    have htail := ih (fun x => p x ∧ ¬ events i x) (by
      intro x hx hp
      obtain ⟨j, hj, he⟩ := hcov x hx hp.1
      rcases List.mem_cons.mp hj with hji | hj'
      · exact False.elim (hp.2 (hji ▸ he))
      · exact ⟨j, hj', he⟩) (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have hu := mass_subadd w Ω p (events i) (fun x => p x ∧ ¬ events i x) (by
      intro x _ hp
      by_cases h : events i x
      · exact Or.inl h
      · exact Or.inr ⟨hp, h⟩)
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Compute the heavy cells among 0,...,N-1 for the original mass. -/
def heavy (N H : Nat) (w : α → Nat) (Ω : List α) (Y : α → Nat) : List Nat :=
  (List.range N).filter fun y => decide (H ≤ mass w (fun x => Y x = y) Ω)

private theorem distinct_cells_mass (w : α → Nat) (Ω : List α) (Y : α → Nat)
    (ys : List Nat) (H : Nat) (hnd : ys.Nodup)
    (hb : ∀ y ∈ ys, H ≤ mass w (fun x => Y x = y) Ω) :
    ys.length * H ≤ mass w (fun x => Y x ∈ ys) Ω := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    have ht := ih hrest (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    have hh := hb y (by simp)
    have hu := mass_disjoint w Ω (fun x => Y x = y) (fun x => Y x ∈ ys)
        (fun x => Y x ∈ y :: ys) (by
      intro x he hm
      exact hnot (he ▸ hm)) (fun _ h => List.mem_cons.mpr h)
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem heavy_count (N H : Nat) (w : α → Nat) (Ω : List α) (Y : α → Nat)
    (hH : 0 < H) : (heavy N H w Ω Y).length ≤ total w Ω / H := by
  apply (Nat.le_div_iff_mul_le hH).mpr
  refine Nat.le_trans (distinct_cells_mass w Ω Y (heavy N H w Ω Y) H
    (List.nodup_range.sublist List.filter_sublist) ?_) (mass_le_total _ _ _)
  intro y hy
  exact of_decide_eq_true (List.mem_filter.mp hy).2

/-! ## The finite heavy-cell estimate -/

/-- L bounds the mass of rejection of each coordinate. U bounds the
*joint* mass of retention and each particular prefix sum. An upper bound
on conditional point probabilities times the total mass suffices for U.

The hypotheses on z, c, Y are integer conditions only. For ordinary
prefixes use `sum_add_length_le`. No assumption of independence between
the integer sum and the carry, or between the rejection events, is made. -/
theorem heavy_mass_bound {k N H L U : Nat} (hN : 0 < N) (hH : 0 < H)
    (w : α → Nat) (Ω : List α) (z c Y : α → Nat)
    (keep : α → Prop) [DecidablePred keep]
    (bad : Nat → α → Prop) [∀ i, DecidablePred (bad i)]
    (hz : ∀ x ∈ Ω, z x + k ≤ k * N)
    (hc : ∀ x ∈ Ω, c x < k)
    (hy : ∀ x ∈ Ω, Y x = (z x + c x) % N)
    (hloss : ∀ x ∈ Ω, ¬ keep x → ∃ i < k, bad i x)
    (hL : ∀ i < k, mass w (bad i) Ω ≤ L)
    (hU : ∀ s, mass w (fun x => keep x ∧ z x = s) Ω ≤ U) :
    mass w (fun x => Y x ∈ heavy N H w Ω Y) Ω ≤
      k * L + (total w Ω / H) * (k * k * U) := by
  have hbad : mass w (fun x => ¬ keep x) Ω ≤ k * L := by
    have h := mass_cover w Ω (List.range k) bad (fun x => ¬ keep x) L (by
      intro x hx hfail
      obtain ⟨i, hi, hb⟩ := hloss x hx hfail
      exact ⟨i, List.mem_range.mpr hi, hb⟩) (fun i hi => hL i (List.mem_range.mp hi))
    simpa only [List.length_range] using h
  have hcell (y : Nat) :
      mass w (fun x => keep x ∧ Y x = y) Ω ≤ k * k * U := by
    rw [← candidates_length k N y]
    apply mass_cover w Ω _ (fun s x => keep x ∧ z x = s) _ U
    · intro x hx hp
      have hy' := hp.2.symm.trans (hy x hx)
      exact ⟨z x, mem_candidates hN (hz x hx) (hc x hx) hy', hp.1, rfl⟩
    · exact fun s _ => hU s
  let ys := heavy N H w Ω Y
  have hkept := mass_cover w Ω ys (fun y x => keep x ∧ Y x = y)
    (fun x => keep x ∧ Y x ∈ ys) (k * k * U)
    (fun x _ hp => ⟨Y x, hp.2, hp.1, rfl⟩) (fun y _ => hcell y)
  have hcount := heavy_count N H w Ω Y hH
  have hsplit := mass_subadd w Ω (fun x => Y x ∈ ys) (fun x => ¬ keep x)
    (fun x => keep x ∧ Y x ∈ ys) (by
      intro x _ hx
      by_cases h : keep x
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h)
  exact Nat.le_trans hsplit (Nat.add_le_add hbad
    (Nat.le_trans hkept (Nat.mul_le_mul_right _ hcount)))

/-- Specialization to arbitrary weighted finite samples of k points on
the grid with denominator N*D. Only the loss and atom estimates and the
domain of the inputs are assumed. The grid identity and all carry, wrap
and heavy-cell counts have been proved above. -/
theorem grid_heavy_mass_bound {k N D H L U : Nat}
    (hk : 0 < k) (hN : 0 < N) (hD : 0 < D) (hH : 0 < H)
    (w : α → Nat) (Ω : List α) (inputs : α → List Nat)
    (keep : α → Prop) [DecidablePred keep]
    (bad : Nat → α → Prop) [∀ i, DecidablePred (bad i)]
    (hlen : ∀ x ∈ Ω, (inputs x).length = k)
    (hrange : ∀ x ∈ Ω, ∀ t ∈ inputs x, t < N * D)
    (hloss : ∀ x ∈ Ω, ¬ keep x → ∃ i < k, bad i x)
    (hL : ∀ i < k, mass w (bad i) Ω ≤ L)
    (hU : ∀ s, mass w (fun x => keep x ∧ (prefixes D (inputs x)).sum = s) Ω ≤ U) :
    let Y := fun x => cell N D (inputs x)
    mass w (fun x => Y x ∈ heavy N H w Ω Y) Ω ≤
      k * L + (total w Ω / H) * (k * k * U) := by
  refine heavy_mass_bound hN hH w Ω (fun x => (prefixes D (inputs x)).sum)
    (fun x => carry D (inputs x)) (fun x => cell N D (inputs x)) keep bad
    ?_ ?_ (fun x _ => grid_cell_eq hD N (inputs x)) hloss hL hU
  · intro x hx
    rw [← hlen x hx]
    exact grid_prefix_bound hD (inputs x) (hrange x hx)
  · intro x hx
    rw [← hlen x hx]
    exact carry_lt hD (inputs x) (by rw [hlen x hx]; exact hk)

#print axioms distinct_sums_le
#print axioms grid_identity
#print axioms carry_lt
#print axioms wraps_lt
#print axioms grid_mem_candidates
#print axioms heavy_count
#print axioms heavy_mass_bound
#print axioms grid_heavy_mass_bound

end CarryCells
