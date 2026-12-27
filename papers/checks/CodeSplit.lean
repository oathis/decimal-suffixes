import HeavyGeometry
import CircleTails

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {a : ℕ} (ha : 2 ≤ a)

/-! Splitting half-open cells at an arbitrary prefix depth. -/

def rep (n : ℕ) (i : Word a n) : Point :=
  ⟨(i.val:ℝ)/↑(a^n : ℕ), div_nonneg (Nat.cast_nonneg _) (power_pos ha n).le,
   (div_lt_one (power_pos ha n)).mpr (Nat.cast_lt.mpr i.isLt)⟩

theorem cell_rep (n : ℕ) (i : Word a n) : cell ha n (rep ha n i) = i := by
  apply Fin.ext
  rw [cell_floor, rep]
  simp only [mul_div_cancel₀ _ (power_pos ha n).ne', Nat.floor_natCast]

def price (n : ℕ) (F : Point → ℝ) := ∑ i : Word a n, F (rep ha n i)

def LocalAt (n : ℕ) (F : Point → ℝ) :=
  ∀ x y, cell ha n x = cell ha n y → F x = F y

theorem price_mass (σ : Measure Point) [IsProbabilityMeasure σ] (n : ℕ) :
    price ha n (atomMass ha σ n) = 1 := by
  simpa only [price, atomMass, cell_rep] using cells_total ha σ n

variable {n l : ℕ}

theorem concat_cell (hl : l ≤ n) (x : Point) :
    (cell ha n x).val =
      a^(n-l) * (cell ha l x).val + (cell ha (n-l) ((times a)^[l] x)).val := by
  have h := circle_digits ha n x
  have h' := circle_digits ha (n-l) ((times a)^[l] x)
  have hn : (a:ℝ)^n = (a:ℝ)^(n-l) * (a:ℝ)^l := by rw [← pow_add, Nat.sub_add_cancel hl]
  have he : (times a)^[n-l] ((times a)^[l] x) = (times a)^[n] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl]
  rw [hn, mul_assoc, circle_digits ha l x, mul_add, h', he] at h
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  linarith

theorem split_cell (hl : l ≤ n) (x y : Point) :
    cell ha n x = cell ha n y ↔ cell ha l x = cell ha l y ∧
      cell ha (n-l) ((times a)^[l] x) = cell ha (n-l) ((times a)^[l] y) := by
  constructor
  · intro h
    have e := congrArg Fin.val h
    rw [concat_cell ha hl, concat_cell ha hl] at e
    have q := congrArg (fun t => t % a^(n-l)) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (cell ha (n-l) _).isLt] at q
    refine ⟨?_,Fin.ext q⟩
    rw [q] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < a) _)
      (Nat.add_right_cancel e))
  · rintro ⟨h1,h2⟩
    exact Fin.ext (by rw [concat_cell ha hl, concat_cell ha hl, h1, h2])


theorem split_local (hl : l ≤ n) {F G : Point → ℝ}
    (hf : LocalAt ha l F) (hg : LocalAt ha (n-l) G) :
    LocalAt ha n (fun x => F x * G ((times a)^[l] x)) := by
  intro x y he
  obtain ⟨h1,h2⟩ := (split_cell ha hl x y).mp he
  exact congrArg₂ (· * ·) (hf x y h1) (hg _ _ h2)

theorem price_split (hl : l ≤ n) {F G : Point → ℝ}
    (hf : LocalAt ha l F) (hg : LocalAt ha (n-l) G) :
    price ha n (fun x => F x * G ((times a)^[l] x)) = price ha l F * price ha (n-l) G := by
  let f : Word a n → Word a l × Word a (n-l) :=
    fun i => (cell ha l (rep ha n i),cell ha (n-l) ((times a)^[l] (rep ha n i)))
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j h
      have he := (split_cell ha hl (rep ha n i) (rep ha n j)).mpr
        ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      simpa only [cell_rep] using he
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        ← pow_add, Nat.add_sub_of_le hl]
  calc
    _ = ∑ p : Word a l × Word a (n-l), F (rep ha l p.1) * G (rep ha (n-l) p.2) := by
      apply Fintype.sum_equiv (Equiv.ofBijective f bij)
      intro i
      exact congrArg₂ (· * ·) (hf _ _ (cell_rep ha _ _).symm) (hg _ _ (cell_rep ha _ _).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type, price, price, sum_mul]
      simp only [mul_sum]

#print axioms cell_rep
#print axioms price_mass
#print axioms split_cell
#print axioms split_local
#print axioms price_split
end HeavyCells
