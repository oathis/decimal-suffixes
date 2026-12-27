import Std

/-!
# Multiplying predictable factors on a finite probability tree

This is the iteration in Section 6 of the second decimal prime suffixes draft,
for a fixed offset and rational data. A state may contain the entire
history, so the tree can have arbitrary dependence. At time t, K t x
lists the weighted children of x. Crucially a t x is chosen before a
child is drawn. The local bound on the weighted sum is a hypothesis.

For probability rows and a probability initial law, the two sides of
`predictable_product` are E[Q_end / product of the factors] and E[Q_start].
Normalization is unnecessary for this implication. With arbitrary
nonnegative weights both sides denote raw weighted sums. This file
does not derive the local estimate or construct a rational model of
the real-valued process.
-/

namespace Predictable

variable {α : Type}

abbrev Weights (α : Type) := List (Rat × α)

def Nonnegative (μ : Weights α) : Prop := ∀ p ∈ μ, 0 ≤ p.1

def weighted (f : α → Rat) : Weights α → Rat
  | [] => 0
  | (w, x) :: rest => w * f x + weighted f rest

theorem weighted_mono {μ : Weights α} (hμ : Nonnegative μ)
    {f g : α → Rat} (h : ∀ x, f x ≤ g x) :
    weighted f μ ≤ weighted g μ := by
  induction μ with
  | nil => exact Rat.le_refl
  | cons p rest ih =>
    obtain ⟨w, x⟩ := p
    have hw : 0 ≤ w := hμ (w, x) (List.mem_cons.mpr (.inl rfl))
    have hr : Nonnegative rest :=
      fun q hq => hμ q (List.mem_cons.mpr (.inr hq))
    exact Rat.le_trans
      (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left (h x) hw))
      (Rat.add_le_add_left.mpr (ih hr))

theorem weighted_div (μ : Weights α) (f : α → Rat) (d : Rat) :
    weighted (fun x => f x / d) μ = weighted f μ / d := by
  induction μ with
  | nil => exact (Rat.zero_mul _).symm
  | cons p rest ih =>
    obtain ⟨w, x⟩ := p
    rw [weighted, ih, weighted, Rat.div_def, Rat.div_def,
        Rat.div_def, Rat.add_mul, Rat.mul_assoc]

private theorem cancel_factor (q d a : Rat) (ha : 0 < a) :
    (a * q) / (d * a) = q / d := by
  rw [Rat.div_def, Rat.inv_mul_rev, Rat.mul_comm a q,
      ← Rat.mul_assoc, Rat.mul_assoc q a, Rat.mul_inv_cancel a (Rat.ne_of_gt ha),
      Rat.mul_one, Rat.div_def]

/-- The path weight is the product of edge weights. The denominator d
is the product of factors already encountered. The leaf uses Q at its
own time and divides it by the full accumulated product. -/
def terminal (K : Nat → α → Weights α) (Q a : Nat → α → Rat) :
    Nat → Nat → α → Rat → Rat
  | 0, t, x, d => Q t x / d
  | n+1, t, x, d =>
    weighted (fun y => terminal K Q a n (t+1) y (d * a t x)) (K t x)

/-- The hypotheses are required only for the finite time interval
from 0 up to (and excluding) the horizon H. -/
structure LocalBound (K : Nat → α → Weights α) (Q a : Nat → α → Rat)
    (H : Nat) : Prop where
  weights : ∀ t, t < H → ∀ x, Nonnegative (K t x)
  positive : ∀ t, t < H → ∀ x, 0 < a t x
  step : ∀ t, t < H → ∀ x, weighted (Q (t+1)) (K t x) ≤ a t x * Q t x

variable {K : Nat → α → Weights α} {Q a : Nat → α → Rat} {H : Nat}

theorem terminal_le (h : LocalBound K Q a H)
    (n t : Nat) (ht : t+n ≤ H) (x : α) (d : Rat) (hd : 0 < d) :
    terminal K Q a n t x d ≤ Q t x / d := by
  induction n generalizing t x d with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have htime : t < H := by omega
    have ha := h.positive t htime x
    have hd' := Rat.mul_pos hd ha
    have hn : t+1+n ≤ H := by omega
    rw [terminal]
    calc
      _ ≤ weighted (fun y => Q (t+1) y / (d * a t x)) (K t x) :=
        weighted_mono (h.weights t htime x) (fun y => ih (t+1) hn y _ hd')
      _ = weighted (Q (t+1)) (K t x) / (d * a t x) := weighted_div _ _ _
      _ ≤ (a t x * Q t x) / (d * a t x) := by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right (h.step t htime x)
          (Rat.le_of_lt (Rat.inv_pos.mpr hd'))
      _ = Q t x / d := cancel_factor _ _ _ ha

/-- Start with an empty product, then average over the initial history.
No factor is allowed to depend on the child selected at its step. -/
theorem predictable_product (h : LocalBound K Q a H)
    {μ : Weights α} (hμ : Nonnegative μ) :
    weighted (fun x => terminal K Q a H 0 x 1) μ ≤ weighted (Q 0) μ := by
  apply weighted_mono hμ
  intro x
  have hb := terminal_le h H 0 (by omega) x 1 (by decide)
  rw [← Rat.mul_one (Q 0 x), Rat.mul_div_cancel (by decide : (1 : Rat) ≠ 0)] at hb
  exact hb

/-- In the draft Q is at most one. For an initial probability law
this gives the displayed upper bound of one. -/
theorem predictable_product_le_one (h : LocalBound K Q a H)
    {μ : Weights α} (hμ : Nonnegative μ)
    (hmass : weighted (fun _ => 1) μ = 1) (hQ : ∀ x, Q 0 x ≤ 1) :
    weighted (fun x => terminal K Q a H 0 x 1) μ ≤ 1 := by
  calc
    _ ≤ weighted (Q 0) μ := predictable_product h hμ
    _ ≤ weighted (fun _ => 1) μ := weighted_mono hμ hQ
    _ = 1 := hmass

#print axioms terminal_le
#print axioms predictable_product
#print axioms predictable_product_le_one

end Predictable
