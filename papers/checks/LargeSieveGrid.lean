import FourierHit

/-!
# Discrete large sieve on a common rational grid

R.q is the denominator of a sufficiently fine grid. The root R.ζ has
order R.q, norm one and a supplied chord estimate. Its target subset is
irrelevant here. The frequencies are sampled at distinct grid positions
with disjoint right intervals of length L. The proof uses a geometric
sum, Parseval on this grid and a one-sided variation estimate.
-/
noncomputable section
namespace LargeSieve
open Finset ComplexConjugate
open FourierHit (Target)

variable (R : Target) {D : ℕ} (a : Fin D → ℂ)

def signal (t : ℕ) : ℂ := ∑ j, a j * R.freq t j.val

def energy : ℝ := ∑ j, ‖a j‖ ^ 2

theorem norm2 (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem dual (t j : ℕ) (hj : j < R.q) :
    conj (R.freq t j) = R.freq t (R.q-j) := by
  have e : R.freq t j * conj (R.freq t j) = 1 := by
    rw [← norm2, R.norm_freq, one_pow, Complex.ofReal_one]
  have ne : R.freq t j ≠ 0 := by intro h; simp [h] at e
  apply mul_left_cancel₀ ne
  rw [e, FourierHit.Target.freq, FourierHit.Target.freq, ← mul_pow, ← pow_add,
    Nat.add_sub_of_le hj.le, (R.order R.q).mpr (dvd_refl _), one_pow]

theorem pair_sum (hD : D ≤ R.q) (i j : Fin D) :
    ∑ t ∈ range R.q, (a i * R.freq t i.val) * conj (a j * R.freq t j.val) =
    if i = j then (R.q : ℂ) * ((‖a i‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hi := i.isLt.trans_le hD
  have hj := j.isLt.trans_le hD
  have per (t : ℕ) :
      (a i * R.freq t i.val) * conj (a j * R.freq t j.val) =
        (a i * conj (a j)) * (R.freq t (R.q-j.val) * R.freq t i.val) := by
    rw [map_mul, dual R t j.val hj]
    ring
  simp only [per, ← mul_sum, R.character_sum _ _ hj, Nat.mod_eq_of_lt hi, Fin.val_inj]
  by_cases eq : i = j
  · subst j
    simp only [ite_true, norm2]
    ring
  · simp only [eq, ite_false, mul_zero]

theorem parseval (hD : D ≤ R.q) :
    ∑ t ∈ range R.q, ‖signal R a t‖ ^ 2 = (R.q : ℝ) * energy a := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [norm2, signal, map_sum, sum_mul]
  rw [sum_comm]
  unfold energy
  rw [Complex.ofReal_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  rw [sum_comm]
  simp only [pair_sum R a hD, sum_ite_eq, mem_univ, ite_true]

def diff (j : Fin D) : ℂ := a j * (R.ζ^j.val - 1)

theorem signal_diff (t : ℕ) :
    signal R (diff R a) t = signal R a (t+1) - signal R a t := by
  unfold signal
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold diff FourierHit.Target.freq
  rw [pow_succ]
  ring

theorem chord_pow (j : ℕ) : ‖R.ζ^j - 1‖ ≤ (j : ℝ) * ‖R.ζ - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_pow, R.unit, one_pow, sum_const, nsmul_eq_mul, card_range, mul_one]
    using norm_sum_le (range j) (fun t => R.ζ^t)

theorem diff_energy {z : ℝ} (hz : (D : ℝ) * ‖R.ζ-1‖ ≤ z) :
    energy (diff R a) ≤ z^2 * energy a := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have h := (chord_pow R j.val).trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr j.isLt.le) (norm_nonneg _)).trans hz)
  rw [diff, norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

def fall (f : ℕ → ℝ) (t : ℕ) := max 0 (f t - f (t+1))

theorem step (x y : ℂ) {z : ℝ} (hz : 0 < z) :
    z * max 0 (‖x‖^2 - ‖y‖^2) ≤ z^2 * ‖x‖^2 + ‖y-x‖^2 := by
  rw [mul_max_of_nonneg _ _ hz.le, mul_zero]
  apply max_le (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have h := norm_sub_norm_le x y
  rw [norm_sub_rev] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hz.le (norm_nonneg x)),
    mul_nonneg hz.le (sq_nonneg (‖x‖-‖y‖)), sq_nonneg (z*‖x‖ - ‖y-x‖)]

theorem variation (hD : D ≤ R.q) {z : ℝ} (hp : 0 < z) (hz : (D : ℝ)*‖R.ζ-1‖ ≤ z) :
    ∑ t ∈ range R.q, fall (fun x => ‖signal R a x‖^2) t ≤ 2*z*((R.q:ℝ)*energy a) := by
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range R.q, (z^2 * ‖signal R a t‖^2 + ‖signal R (diff R a) t‖^2) := by
      apply sum_le_sum
      intro t _
      rw [signal_diff]
      exact step _ _ hp
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, parseval R a hD, parseval R (diff R a) hD]
      linarith only [mul_le_mul_of_nonneg_left (diff_energy R a hz) (Nat.cast_nonneg (α:=ℝ) R.q)]

theorem telescoping (f : ℕ → ℝ) (s n : ℕ) :
    f s ≤ f (s+n) + ∑ t ∈ range n, fall f (s+t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    have h : f (s+n) - f (s+n+1) ≤ fall f (s+n) := le_max_right _ _
    linarith

theorem local_bound (f : ℕ → ℝ) (s L : ℕ) :
    (L:ℝ)* f s ≤ (∑ j ∈ range L, f (s+j)) + (L:ℝ) * ∑ j ∈ range L, fall f (s+j) := by
  have each (j) (hj : j ∈ range L) : f s ≤ f (s+j) + ∑ t ∈ range L, fall f (s+t) :=
    (telescoping f s j).trans (add_le_add le_rfl
      (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
        (fun _ _ _ => le_max_left _ _)))
  have agg := sum_le_sum each
  rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul] at agg
  exact agg

variable {I : Type} [Fintype I] (s : I → ℕ) {L Q : ℕ}

theorem packed (fit : ∀ i, s i + L ≤ Q)
    (inj : Function.Injective (fun ij : I × Fin L => s ij.1 + ij.2.val))
    (f : ℕ → ℝ) (nn : ∀ t, 0 ≤ f t) :
    ∑ i, ∑ j ∈ range L, f (s i + j) ≤ ∑ t ∈ range Q, f t := by
  let g := fun ij : I × Fin L => s ij.1 + ij.2.val
  have sub : univ.image g ⊆ range Q := by
    intro p hp
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_image.mp hp
    exact mem_range.mpr ((Nat.add_lt_add_left j.isLt _).trans_le (fit i))
  have h := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => nn t)
  rw [sum_image inj.injOn, Fintype.sum_prod_type] at h
  simp only [sum_range (n := L)]
  exact h

theorem sample (fit : ∀ i, s i + L ≤ Q)
    (inj : Function.Injective (fun ij : I × Fin L => s ij.1 + ij.2.val))
    (f : ℕ → ℝ) (nn : ∀ t, 0 ≤ f t) :
    (L:ℝ) * (∑ i, f (s i)) ≤ (∑ t ∈ range Q, f t) + (L:ℝ) * ∑ t ∈ range Q, fall f t := by
  have h := sum_le_sum (s:=univ) (fun i _ => local_bound f (s i) L)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  exact h.trans (add_le_add (packed s fit inj f nn)
    (mul_le_mul_of_nonneg_left (packed s fit inj (fall f) (fun _=>le_max_left _ _))
      (Nat.cast_nonneg _)))

/-- Discrete large sieve for disjoint intervals on an equally spaced grid. -/
theorem bound (hL : 0 < L) (fit : ∀ i, s i + L ≤ R.q)
    (inj : Function.Injective (fun ij : I × Fin L => s ij.1 + ij.2.val))
    (hD : D ≤ R.q) {γ : ℝ} (hg : 0 < γ) (chord : ‖R.ζ-1‖ ≤ γ / (R.q:ℝ)) :
    ∑ i, ‖signal R a (s i)‖ ^ 2 ≤ ((R.q : ℝ) / L + 2 * γ * D) * energy a := by
  by_cases h : D = 0
  · subst D
    simp [signal,energy]
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have qp : 0 < (R.q:ℝ) := Nat.cast_pos.mpr R.positive
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hz := mul_le_mul_of_nonneg_left chord dp.le
  have var := variation R a hD (mul_pos dp (div_pos hg qp)) hz
  have v : ∑ t ∈ range R.q, fall (fun x => ‖signal R a x‖^2) t ≤ 2*γ*D*energy a := by
    apply var.trans
    apply le_of_eq
    calc
      _ = 2* (D:ℝ)* (γ/(R.q:ℝ)*(R.q:ℝ))*energy a := by ring
      _ = _ := by rw [div_mul_cancel₀ _ qp.ne']; ring
  apply le_of_mul_le_mul_left _ lp
  have sm := sample s fit inj (fun t=> ‖signal R a t‖^2) (fun _ => sq_nonneg _)
  rw [parseval R a hD] at sm
  apply sm.trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left v lp.le)).trans
  apply le_of_eq
  rw [← mul_assoc (L:ℝ) (_ + _) (energy a), mul_add, mul_div_cancel₀ _ lp.ne']
  ring

#print axioms parseval
#print axioms variation
#print axioms sample
#print axioms bound
end LargeSieve
