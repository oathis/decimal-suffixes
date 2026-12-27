import FourierProduct
import Mathlib.Data.Nat.ModEq

/-!
# Reduced frequencies for the decimal Fourier estimates

Multiplication by a power of ten permutes the reduced residue classes.
The spacing statement includes both the direct and wrap-around distances
on the unit circle. It requires distinct pairs of reduced numerator and
denominator, even when the two denominators are equal.
-/
open Finset
noncomputable section
namespace FourierResidues

abbrev Reduced (q : ℕ) := {u : Fin q // Nat.Coprime q u.val}

theorem positive {q : ℕ} (hq : 1 < q) (a : Reduced q) : 0 < a.val.val := by
  by_contra! h
  have z : a.val.val = 0 := by omega
  have cop := a.property
  rw [z, Nat.coprime_zero_right] at cop
  omega

def slide {q : ℕ} (cop : Nat.Coprime q 10) (u : ℕ) (a : Reduced q) : Reduced q :=
  ⟨⟨10^u * a.val.val % q, Nat.mod_lt _ (Nat.zero_le a.val.val |>.trans_lt a.val.isLt)⟩,
    Nat.Coprime.symm (by
      change Nat.gcd ((10^u * a.val.val) % q) q = 1
      rw [← Nat.gcd_rec]
      exact (cop.pow_right u).mul_right a.property)⟩

theorem slide_inj {q : ℕ} (cop : Nat.Coprime q 10) (u : ℕ) :
    Function.Injective (slide cop u) := by
  intro a b h
  apply Subtype.ext
  apply Fin.ext
  have same : 10^u * a.val.val ≡ 10^u * b.val.val [MOD q] :=
    congrArg (fun i : Reduced q => i.val.val) h
  exact (Nat.ModEq.cancel_left_of_coprime (cop.pow_right u) same).eq_of_lt_of_lt
    a.val.isLt b.val.isLt

def perm {q : ℕ} (cop : Nat.Coprime q 10) (u : ℕ) : Equiv.Perm (Reduced q) :=
  Equiv.ofBijective (slide cop u) ⟨slide_inj cop u, Finite.surjective_of_injective (slide_inj cop u)⟩

/-- Equation (6) in its magnitude form. Each of the copies may have a
different digit shift. The factorization into Fourier magnitudes and the
bounds on the remaining factors come from the probability model. -/
theorem shifted {q : ℕ} (cop : Nat.Coprime q 10) (k : ℕ)
    (B : Reduced q → ℝ) (u : Fin (2*k) → ℕ)
    {I : Type} [Fintype I] (rest : I → Reduced q → ℝ) (U : Reduced q → ℝ)
    (nn : ∀ a, 0 ≤ B a) (other : ∀ i a, 0 ≤ rest i a ∧ rest i a ≤ 1)
    (factor : ∀ a, U a ≤ (∏ j, B (slide cop (u j) a)) * ∏ i, rest i a) :
    ∑ a, U a ≤ ∑ a, B a ^ (2*k) :=
  FourierProduct.concatenate k B (fun j => perm cop (u j)) rest U nn other factor

theorem deter {a b p q : ℕ} (hp : 0 < p)
    (h : Nat.Coprime p a) (k : Nat.Coprime q b) (diff : (a,p) ≠ (b,q)) :
    a*q ≠ p*b := by
  intro same
  have pq : p ∣ q := h.dvd_of_dvd_mul_left (same.symm ▸ dvd_mul_right p b)
  have qp : q ∣ p := k.dvd_of_dvd_mul_right (same ▸ dvd_mul_left q a)
  have e := Nat.dvd_antisymm pq qp
  subst q
  rw [mul_comm p b] at same
  exact diff (Prod.ext (Nat.mul_right_cancel hp same) rfl)

theorem gap {u v d : ℕ} (hu : u < d) (hv : v < d) (ne : u ≠ v) :
    1 ≤ |(u:ℝ) - v| ∧ |(u:ℝ) - v| ≤ (d : ℝ) - 1 := by
  have h : (u:ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hu
  have g : (v:ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hv
  constructor
  · rcases lt_or_gt_of_ne ne with a|a
    · have z : (u:ℝ) + 1 ≤ v := by exact_mod_cast Nat.succ_le_of_lt a
      exact (show 1 ≤ -((u:ℝ) - v) by linarith).trans (neg_le_abs _)
    · have z : (v:ℝ) + 1 ≤ u := by exact_mod_cast Nat.succ_le_of_lt a
      exact (show 1 ≤ (u:ℝ) - v by linarith).trans (le_abs_self _)
  · exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) u],
      by linarith [Nat.cast_nonneg (α := ℝ) v]⟩

/-- The usual distance on the unit circle in the interval [0,1). -/
def distance (x y : ℝ) := min |x-y| (1 - |x-y|)

theorem spacing {a b p q : ℕ} {M : ℝ}
    (ha : a < p) (hb : b < q) (h : Nat.Coprime p a) (k : Nat.Coprime q b)
    (diff : (a,p) ≠ (b,q)) (pm : (p : ℝ) ≤ M) (qm : (q : ℝ) ≤ M) :
    1 / M^2 ≤ distance ((a:ℝ)/p) ((b:ℝ)/q) := by
  have hp := (Nat.zero_le a).trans_lt ha
  have hq := (Nat.zero_le b).trans_lt hb
  have P : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have Q : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have dpos := mul_pos P Q
  have high : (p:ℝ)*q ≤ M^2 := by
    rw [sq]
    exact mul_le_mul pm qm Q.le (P.le.trans pm)
  obtain ⟨lo, up⟩ := gap (Nat.mul_lt_mul_of_pos_right ha hq) (Nat.mul_lt_mul_of_pos_left hb hp)
    (deter hp h k diff)
  simp only [Nat.cast_mul] at lo up
  unfold distance
  rw [div_sub_div _ _ P.ne' Q.ne', abs_div, abs_of_pos dpos]
  apply le_trans (div_le_div_of_nonneg_left zero_le_one dpos high)
  apply le_min (div_le_div_of_nonneg_right lo dpos.le)
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ dpos, one_mul]
  linarith

theorem single_spacing {a b p q : ℕ} {X : ℝ}
    (ha : a < p) (hb : b < q) (h : Nat.Coprime p a) (k : Nat.Coprime q b)
    (diff : (a,p) ≠ (b,q)) (pm : (p : ℝ) ≤ 2*X) (qm : (q : ℝ) ≤ 2*X) :
    1 / (4 * X^2) ≤ distance ((a:ℝ)/p) ((b:ℝ)/q) := by
  rw [show 4 * X^2 = (2*X)^2 by ring]
  exact spacing ha hb h k diff pm qm

theorem double_spacing {a b p q : ℕ} {X : ℝ}
    (ha : a < p) (hb : b < q) (h : Nat.Coprime p a) (k : Nat.Coprime q b)
    (diff : (a,p) ≠ (b,q)) (pm : (p : ℝ) ≤ 4*X^2) (qm : (q : ℝ) ≤ 4*X^2) :
    1 / (16 * X^4) ≤ distance ((a:ℝ)/p) ((b:ℝ)/q) := by
  rw [show 16 * X^4 = (4*X^2)^2 by ring]
  exact spacing ha hb h k diff pm qm

#print axioms positive
#print axioms perm
#print axioms shifted
#print axioms spacing
#print axioms single_spacing
#print axioms double_spacing
end FourierResidues
