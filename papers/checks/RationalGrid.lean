import FourierResidues
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Non-overlapping discrete intervals for distinct reduced fractions

The grid can be arbitrarily fine subject to a common divisibility
condition. The inverse spacing term is exactly M², where M is an integer
upper bound on the denominators. There is no rounding loss.
-/
namespace RationalGrid

structure Samples (I : Type) (M : ℕ) where
  pos : 0 < M
  u : I → ℕ
  p : I → ℕ
  below : ∀ i, u i < p i
  bound : ∀ i, p i ≤ M
  cop : ∀ i, Nat.Coprime (p i) (u i)
  distinct : Function.Injective (fun i => (u i,p i))

variable {I : Type} {M : ℕ} (S : Samples I M)

def width (M D : ℕ) := (D+1) * M.factorial

theorem positive (D : ℕ) : 0 < width M D :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)

theorem fine (D : ℕ) (hM : 0 < M) : D ≤ width M D * M^2 := by
  have large : D+1 ≤ width M D := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  exact (Nat.le_succ _).trans (large.trans (Nat.le_mul_of_pos_right _ (pow_pos hM 2)))

namespace Samples
variable (D : ℕ)

def start (i : I) := S.u i * ((width M D * M^2) / S.p i)

theorem spec (i : I) : S.start D i * S.p i = S.u i * (width M D * M^2) := by
  have div : S.p i ∣ width M D * M^2 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.dvd_factorial ((Nat.zero_le _).trans_lt (S.below i)) (S.bound i)) _) _
  rw [start, mul_assoc, Nat.div_mul_cancel div]

theorem fits (i : I) : S.start D i + width M D ≤ width M D * M^2 := by
  have hp := (Nat.zero_le _).trans_lt (S.below i)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [add_mul, S.spec]
  have small : width M D * S.p i ≤ width M D * M^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ ((S.bound i).trans (Nat.le_mul_of_pos_right _ S.pos))
  refine (Nat.add_le_add_left small _).trans ?_
  rw [← Nat.succ_mul, mul_comm _ (S.p i)]
  exact Nat.mul_le_mul_right _ (S.below i)

theorem separated {i j : I} (lt : S.u i * S.p j < S.p i * S.u j) :
    S.start D i + width M D ≤ S.start D j := by
  have hp := (Nat.zero_le _).trans_lt (S.below i)
  have hq := (Nat.zero_le _).trans_lt (S.below j)
  have a : S.start D i * (S.p i * S.p j) = S.u i * S.p j * (width M D * M^2) := by
    rw [← mul_assoc, S.spec]
    ring
  have b : S.start D j * (S.p i * S.p j) = S.p i * S.u j * (width M D * M^2) := by
    rw [mul_comm (S.p i), ← mul_assoc, S.spec]
    ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
  rw [add_mul, a, b]
  have small : width M D * (S.p i * S.p j) ≤ width M D * M^2 :=
    Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul (S.bound _) (S.bound _))
  refine (Nat.add_le_add_left small _).trans ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ lt

theorem injective : Function.Injective (fun ij : I × Fin (width M D) =>
    S.start D ij.1 + ij.2.val) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  change S.start D i + x.val = S.start D j + y.val at e
  by_cases eq : i = j
  · subst j
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel e))
  have diff := FourierResidues.deter ((Nat.zero_le _).trans_lt (S.below i))
    (S.cop i) (S.cop j) (fun h => eq (S.distinct h))
  rcases lt_or_gt_of_ne diff with h|h
  · have s := S.separated D h
    omega
  · rw [mul_comm (S.p i), mul_comm (S.u i)] at h
    have s := S.separated D h
    omega

#print axioms RationalGrid.positive
#print axioms RationalGrid.fine
#print axioms spec
#print axioms fits
#print axioms separated
#print axioms injective
end Samples
end RationalGrid
