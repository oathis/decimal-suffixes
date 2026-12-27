import ShiftSpace
/-!
# Coding a finite family of digit paths by sliding windows

For an offset r below l, transmit the uncompressed initial l digits
and all l-blocks starting at t < N with t congruent to r modulo l.
These determine the first N digits even if the final block runs past
time N. Its cost is already counted by the shift average. The argument
also works for l > N and empty families of starting positions.
-/

open MeasureTheory Filter Finset DigitReversal Real
noncomputable section
namespace PathSource

namespace WindowCode

def starts (N l r : ℕ) := (range N).filter fun t => t % l = r

def word (l t : ℕ) (x : Seq) := U S digit l ((S^[t]) x)

def frame (N l r : ℕ) (x : Seq) : Fin (10^l) × (starts N l r → Fin (10^l)) :=
  (U S digit l x, fun t => word l t.val x)

theorem cover {N l r i : ℕ} (hr : r < l) (hi : i < N) (hil : l ≤ i) :
    ∃ t ∈ starts N l r, t ≤ i ∧ i - t < l := by
  let t := l * ((i-r) / l) + r
  have hm := Nat.div_add_mod (i-r) l
  have hs := Nat.mod_lt (i-r) (show 0 < l by omega)
  have ht : t + (i-r) % l = i := by unfold t; omega
  refine ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega, by omega⟩
  rw [show t = l * ((i-r) / l) + r from rfl, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem determine {N l r : ℕ} (hr : r < l) (x y : Seq)
    (h : frame N l r x = frame N l r y) : U S digit N x = U S digit N y := by
  apply (U_eq_iff S digit (by decide) N _ _).mpr
  intro i hi
  by_cases hl : i < l
  · exact (U_eq_iff S digit (by decide) l _ _).mp (congrArg Prod.fst h) i hl
  obtain ⟨t, ht, hti, hlt⟩ := cover hr hi (le_of_not_gt hl)
  have he : word l t x = word l t y := congrFun (congrArg Prod.snd h) ⟨t, ht⟩
  have hu := (U_eq_iff S digit (by decide) l _ _).mp he (i - t) hlt
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hti] at hu

variable (W : Finset Seq) (hw : W.Nonempty) (N : ℕ)
  (inj : Set.InjOn (U S digit N) (W : Set Seq))

include inj in
/-- A weighted version of the counting bound for the injective frame. -/
theorem product_total {l r : ℕ} (hr : r < l) (p : Fin (10^l) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    (∑ x ∈ W, ∏ t ∈ starts N l r, p (word l t x)) ≤ (10 : ℝ) ^ l := by
  classical
  let J := starts N l r
  let cost (z : Fin (10^l) × (J → Fin (10^l))) := ∏ t : J, p (z.2 t)
  have hf : Set.InjOn (frame N l r) (W : Set Seq) :=
    fun x hx y hy h => inj hx hy (determine hr x y h)
  have he : ∑ x ∈ W, ∏ t ∈ starts N l r, p (word l t x) =
      ∑ z ∈ W.image (frame N l r), cost z := by
    rw [sum_image hf]
    exact sum_congr rfl fun x _ => (prod_coe_sort J (fun t => p (word l t x))).symm
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ =>
    show 0 ≤ cost z from prod_nonneg (fun _ _ => hp _))).trans_eq ?_
  have hsum : ∑ z : J → Fin (10^l), ∏ j, p (z j) = 1 := by
    rw [← Fintype.prod_sum (fun _ : J => p)]
    simp [ht]
  rw [Fintype.sum_prod_type]
  simp only [cost, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]

include hw in
/-- Cross-entropy inequality for uniform counting measure. -/
theorem log_bound (q : Seq → ℝ) (hq : ∀ x ∈ W, 0 < q x) (d : ℝ)
    (hd : 0 < d) (total : ∑ x ∈ W, q x ≤ d) :
    (W.card : ℝ) * log W.card ≤ (W.card : ℝ) * log d + ∑ x ∈ W, -log (q x) := by
  have hpos : 0 < (W.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  have hterm (x : Seq) (hx : x ∈ W) : log (W.card : ℝ) ≤
      log d + -log (q x) + ((W.card : ℝ) / d * q x - 1) := by
    have hk := log_le_sub_one_of_pos (mul_pos (div_pos hpos hd) (hq x hx))
    rw [log_mul (div_pos hpos hd).ne' (hq x hx).ne', log_div hpos.ne' hd.ne'] at hk
    linarith only [hk]
  have h := sum_le_sum hterm
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h
  have hh := mul_le_mul_of_nonneg_left total (div_pos hpos hd).le
  rw [div_mul_cancel₀ _ hd.ne'] at hh
  linarith only [h, hh]

include hw inj in
theorem offset_cost {l r : ℕ} (hr : r < l) (p : Fin (10^l) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (positive : ∀ t ∈ range N, ∀ x ∈ W, 0 < p (word l t x)) :
    (W.card : ℝ) * log W.card ≤
      (W.card : ℝ) * ((l : ℝ) * log 10) +
        ∑ t ∈ starts N l r, ∑ x ∈ W, -log (p (word l t x)) := by
  let q := fun x => ∏ t ∈ starts N l r, p (word l t x)
  have hp' (x : Seq) (hx : x ∈ W) (t : ℕ) (ht' : t ∈ starts N l r) :
      0 < p (word l t x) := positive t (mem_filter.mp ht').1 x hx
  have hq (x : Seq) (hx : x ∈ W) : 0 < q x := prod_pos (hp' x hx)
  have h := log_bound W hw q hq _ (pow_pos (by norm_num : 0 < (10:ℝ)) l)
    (product_total W N inj hr p hp ht)
  rw [Real.log_pow] at h
  refine h.trans_eq ?_
  rw [sum_comm (s := starts N l r)]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [sum_neg_distrib]
  exact congrArg Neg.neg (Real.log_prod (fun t ht' => (hp' x hx t ht').ne'))

include hw inj in
theorem all_cost (l : ℕ) (hl : 0 < l) (p : Fin (10^l) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (positive : ∀ t ∈ range N, ∀ x ∈ W, 0 < p (word l t x)) :
    (l : ℝ) * ((W.card : ℝ) * log W.card) ≤
      (l : ℝ) * ((W.card : ℝ) * ((l : ℝ) * log 10)) +
        ∑ t ∈ range N, ∑ x ∈ W, -log (p (word l t x)) := by
  have h := sum_le_sum (s := range l) (fun _ hr =>
    offset_cost W hw N inj (mem_range.mp hr) p hp ht positive)
  have maps : ∀ t ∈ range N, t % l ∈ range l := fun t _ => mem_range.mpr (Nat.mod_lt _ hl)
  unfold starts at h
  rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    sum_fiberwise_of_maps_to (g := fun t => t % l) maps] at h
  exact h

#print axioms cover
#print axioms determine
#print axioms product_total
#print axioms log_bound
#print axioms offset_cost
#print axioms all_cost
end WindowCode
end PathSource
