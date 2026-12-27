import JointEntropy
import Residues
import SieveConclusion

/-!
# The missing word in the decimal proof

Entropy is in nats. At fixed flanks each full word chooses one pair of
surviving states for each modulus. The states need not be unique. We
derive the conditional entropy bound from the congruences and the
finite sets of available states, with a separate capacity at every pair
of flanks. All rows may include zero masses.
-/
open Finset FiniteEntropy DecimalAudit SieveConclusion
noncomputable section
namespace GapEntropy

abbrev Choices := ℕ → Finset ℕ

def capacity (L R : Choices) : List ℕ → ℕ
  | [] => 1
  | d :: ds => ((L d).card * (R d).card) * capacity L R ds

def value (L : Choices) : List ℕ → ℝ
  | [] => 0
  | d :: ds => Real.log (L d).card + value L ds

/-- Split into fibers of the first pair, then iterate over the remaining
moduli. The only injectivity required is on the chosen source subset. -/
theorem tuple_count {α : Type} (S : Finset α) (L R : Choices)
    (a b : α → ℕ → ℕ) (ps : List ℕ)
    (mem : ∀ i ∈ S, ∀ d ∈ ps, a i d ∈ L d ∧ b i d ∈ R d)
    (uniq : ∀ i ∈ S, ∀ j ∈ S, (∀ d ∈ ps, a i d = a j d ∧ b i d = b j d) → i = j) :
    S.card ≤ capacity L R ps := by
  induction ps generalizing S with
  | nil =>
    apply card_le_one.mpr
    intro i hi j hj
    exact uniq i hi j hj (by simp)
  | cons d ds ih =>
    let f := fun i => (a i d, b i d)
    let T := (L d) ×ˢ (R d)
    have ok : ∀ i ∈ S, f i ∈ T := fun i hi => mem_product.mpr (mem i hi d (by simp))
    calc
      S.card = ∑ t ∈ T, (S.filter (fun i => f i = t)).card := by
        rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem ok]
      _ ≤ ∑ _t ∈ T, capacity L R ds := by
        apply sum_le_sum
        intro t _
        apply ih
        · intro i hi x hx
          exact mem i (mem_filter.mp hi).1 x (List.mem_cons_of_mem _ hx)
        · intro i hi j hj h
          obtain ⟨ii, ie⟩ := mem_filter.mp hi
          obtain ⟨jj, je⟩ := mem_filter.mp hj
          apply uniq i ii j jj
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Prod.mk.inj (ie.trans je.symm)
          · exact h _ hm
      _ = _ := by rw [sum_const, smul_eq_mul, card_product, capacity]

theorem cap_log (ps : List ℕ) (L R : Choices)
    (ok : ∀ d ∈ ps, (L d).Nonempty ∧ (R d).Nonempty) :
    0 < capacity L R ps ∧
    Real.log (capacity L R ps) = value L ps + value R ps := by
  induction ps with
  | nil => simp [capacity, value]
  | cons d ds ih =>
    obtain ⟨hl, hr⟩ := ok d (by simp)
    obtain ⟨ht, he⟩ := ih (fun x hx => ok x (by simp [hx]))
    have l := card_pos.mpr hl
    have r := card_pos.mpr hr
    have lp : 0 < ((L d).card : ℝ) := Nat.cast_pos.mpr l
    have rp : 0 < ((R d).card : ℝ) := Nat.cast_pos.mpr r
    have tp : 0 < (capacity L R ds : ℝ) := Nat.cast_pos.mpr ht
    refine ⟨Nat.mul_pos (Nat.mul_pos l r) ht, ?_⟩
    rw [capacity, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_pos lp rp).ne' tp.ne',
      Real.log_mul lp.ne' rp.ne', he, value, value]
    ac_rfl

variable {p q : Row}

theorem variable_cost (P : Projection p q) (hp : UnitMass p)
    (k : Idx q → ℕ) (pos : ∀ j, 0 < k j)
    (fib : ∀ j, (univ.filter (fun i => P.f i = j)).card ≤ k j) :
    score q - score p ≤ ∑ j, v q j * Real.log (k j) := by
  have kp (j) : (0 : ℝ) < k j := Nat.cast_pos.mpr (pos j)
  let w := fun i => v q (P.f i) / (k (P.f i) : ℝ)
  have tot : ∑ i, w i ≤ 1 := by
    rw [← sum_fiberwise univ P.f w]
    refine le_trans ?_ (le_of_eq (show ∑ j, v q j = 1 from P.unit hp))
    apply sum_le_sum
    intro j _
    calc
      _ = ∑ i with P.f i = j, v q j / (k j : ℝ) := by
        apply sum_congr rfl
        intro i hi
        unfold w
        rw [(mem_filter.mp hi).2]
      _ ≤ (k j : ℝ) * (v q j / (k j : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fib j))
          (div_nonneg (nn q j) (kp j).le)
      _ = _ := mul_div_cancel₀ _ (kp j).ne'
  have g := gibbs hp w (fun i => div_nonneg (nn _ _) (kp _).le)
    (fun i hi => div_pos (hi.trans_le (P.below i)) (kp _)) tot
  rw [sub_le_comm]
  refine le_trans (le_of_eq ?_) g
  rw [← P.log_sum, ← P.integrate (fun j => Real.log (k j)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (nn p i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul, zero_mul, sub_zero]
  · unfold w
    rw [Real.log_div (h.trans_le (P.below _)).ne' (kp _).ne', mul_sub]

/-- Full-word labels encode the two flanks and the gap. Each endpoint
witness satisfies the modular trajectory relation across the missing word. -/
structure Witness (p q : Row) (ps : List ℕ) (n : ℕ) where
  forget : Projection p q
  gap : Idx p → ℕ
  short : ∀ i, gap i < 10^n
  label : Function.Injective (fun i => (forget.f i, gap i))
  L : Idx q → Choices
  R : Idx q → Choices
  possible : ∀ j, ∀ d ∈ ps, (L j d).Nonempty ∧ (R j d).Nonempty
  a : Idx p → ℕ → ℕ
  b : Idx p → ℕ → ℕ
  available : ∀ i, ∀ d ∈ ps, a i d ∈ L (forget.f i) d ∧ b i d ∈ R (forget.f i) d
  link : ∀ i, ∀ d ∈ ps, (a i d + gap i) % d = (10^n * b i d) % d

namespace Witness
variable {ps : List ℕ} {n : ℕ} (W : Witness p q ps n)

theorem count (sep : separate ps) (cap : 10^n ≤ ps.prod) (j : Idx q) :
    (univ.filter (fun i => W.forget.f i = j)).card ≤ capacity (W.L j) (W.R j) ps := by
  apply tuple_count _ _ _ W.a W.b
  · intro i hi d hd
    have h := W.available i d hd
    rw [(mem_filter.mp hi).2] at h
    exact h
  · intro i hi k hk eq
    apply W.label
    apply Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    apply gap_unique ps sep cap (W.short i) (W.short k) (W.a i) (W.b i) (W.link i)
    intro d hd
    rw [(eq d hd).1, (eq d hd).2]
    exact W.link k d hd

theorem entropy (hp : UnitMass p) (sep : separate ps) (cap : 10^n ≤ ps.prod) :
    score q - score p ≤
      (∑ j, v q j * value (W.L j) ps) + ∑ j, v q j * value (W.R j) ps := by
  have h := variable_cost W.forget hp _ (fun j => (cap_log _ _ _ (W.possible j)).1)
    (W.count sep cap)
  rw [← sum_add_distrib]
  refine le_trans h (le_of_eq ?_)
  apply sum_congr rfl
  intro j _
  rw [(cap_log _ _ _ (W.possible j)).2, mul_add]
end Witness

#print axioms tuple_count
#print axioms variable_cost
#print axioms Witness.count
#print axioms Witness.entropy
end GapEntropy
