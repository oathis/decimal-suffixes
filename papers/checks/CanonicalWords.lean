import PrefixTree

/-!
# Canonical finite words in base a

The integer x below a^n represents its n base-a digits with leading zeros
allowed. Dividing by a^(n-j) gives the prefix at level j, and the
normalized observation x/a^n makes all prefix fibers narrow.
-/

noncomputable section
open Finset
namespace PrefixTree.Tree

variable {a n : ℕ}

theorem nested_quotients (i j : ℕ) (h : i ≤ j) (x y : Fin (a^n))
    (e : x.val / a^(n-j) = y.val / a^(n-j)) :
    x.val / a^(n-i) = y.val / a^(n-i) := by
  have sub : n-j ≤ n-i := Nat.sub_le_sub_left h n
  have eq : a^(n-i) = a^(n-j) * a^((n-i)-(n-j)) := by
    rw [← pow_add, Nat.add_sub_of_le sub]
  rw [eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]

theorem quotient_width (x y q : ℕ) (positive : 0 < q) (e : x/q = y/q) :
    |(x:ℝ) - y| ≤ q := by
  have le (u v : ℕ) (h : u/q = v/q) : (u:ℝ) - v ≤ q := by
    have ueq := Nat.mod_add_div u q
    have veq := Nat.mod_add_div v q
    have lt := Nat.mod_lt u positive
    rw [h] at ueq
    have hnat : u ≤ q + v := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)
  exact abs_sub_le_iff.mpr ⟨le x y e, le y x e.symm⟩

theorem narrow_quotients (ha : 2 ≤ a) (j : ℕ) (hj : j ≤ n) (x y : Fin (a^n))
    (e : x.val / a^(n-j) = y.val / a^(n-j)) :
    |(a:ℝ)^j * ((x.val:ℝ)/(a:ℝ)^n - (y.val:ℝ)/(a:ℝ)^n)| ≤ 1 := by
  have hp : 0 < a := by omega
  have h : 0 < (a:ℝ) := Nat.cast_pos.mpr hp
  have w := quotient_width _ _ _ (pow_pos hp _) e
  rw [Nat.cast_pow] at w
  rw [← sub_div, ← mul_div_assoc, abs_div, abs_mul, abs_of_pos (pow_pos h j),
    abs_of_pos (pow_pos h n), div_le_iff₀ (pow_pos h n), one_mul]
  apply (mul_le_mul_of_nonneg_left w (pow_pos h j).le).trans
  rw [← pow_add, Nat.add_sub_of_le hj]

variable (ha : 2 ≤ a) (p : Fin (a^n) → ℝ)
  (nn : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1)

def canonical : Tree (Fin (a^n)) a n where
  p := p
  nn := nn
  total := tot
  Y := fun x => (x.val:ℝ)/(a:ℝ)^n
  key := fun j x => x.val / a^(n-j)
  nested := nested_quotients
  narrow := narrow_quotients ha

theorem canonical_event {k : ℕ} (w : Fin k → Fin (a^n)) (u : ℕ) :
    (∑ i, (w i).val) = u ↔ (∑ i, (canonical ha p nn tot).Y (w i)) = (u:ℝ)/(a:ℝ)^n := by
  have hp : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
  change _ ↔ (∑ i, ((w i).val:ℝ)/(a:ℝ)^n) = _
  rw [← sum_div, ← Nat.cast_sum, div_left_inj₀ (pow_pos hp n).ne', Nat.cast_inj]

#print axioms canonical
#print axioms canonical_event
end PrefixTree.Tree
