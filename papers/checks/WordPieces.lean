import WordLayout

/-! The split word law is indexed by a genuine Cartesian product. -/
open Finset MeasureTheory DigitReversal DecimalSmoothing
noncomputable section
namespace WordArrays
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

variable {n : ℕ}

def stream (k t d : ℕ) (i : Word n) : Samples k d :=
  fun j => cut (t+j.val*d) d i

def assemble {k d : ℕ} (x : Samples k d) :=
  ∑ j : Fin (2*k), 10^(j.val*d) * (x j).val

theorem segment (i : Word n) (t d r : ℕ) :
    future t i =
      (∑ j : Fin r, 10^(j.val*d) * (cut (t+j.val*d) d i).val) +
        10^(r*d) * future (t+r*d) i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.add_assoc]
    congr 1
    have e (s : ℕ) : future s i = (cut s d i).val + 10^d * future (s+d) i := by
      unfold future cut
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      exact (Nat.mod_add_div _ _).symm
    rw [e (t+r*d), Nat.mul_add, Nat.succ_mul, Nat.pow_add, Nat.add_assoc t, Nat.mul_assoc]

variable (k m a b : ℕ)

abbrev Pieces := Word m × Samples k a × Samples k b

def parts (i : Full k m a b) : Pieces k m a b :=
  (history m i, stream k m a i, stream k (m+2*k*a) b i)

theorem future_eq (i : Full k m a b) :
    future m i = assemble (parts k m a b i).2.1 +
      10^(2*k*a) * assemble (parts k m a b i).2.2 := by
  have e : future (m+2*k*a+2*k*b) i = 0 := by
    rw [show m+2*k*a+2*k*b = size k m a b by unfold size; ring]
    exact Nat.div_eq_of_lt i.isLt
  rw [segment i m a (2*k), segment i (m+2*k*a) b (2*k), e, mul_zero, add_zero]
  rfl

theorem parts_bijective : Function.Bijective (parts k m a b) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j h
    have he : future m i = future m j := by rw [future_eq, h, ← future_eq]
    have hh : history m i = history m j := congrArg Prod.fst h
    apply Fin.ext
    exact (reconstruct m i).symm.trans (by rw [he, hh, reconstruct])
  · simp only [Full, Word, Pieces, Samples, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, ← pow_mul, ← pow_add]
    unfold size
    ring_nf

theorem sum_parts {R : Type} [AddCommMonoid R] (F : Pieces k m a b → R) :
    (∑ i : Full k m a b, F (parts k m a b i)) =
      ∑ h : Word m, ∑ x : Samples k a, ∑ y : Samples k b, F (h,x,y) := by
  rw [show (∑ i : Full k m a b, F (parts k m a b i)) = ∑ u, F u from
    (Equiv.ofBijective _ (parts_bijective k m a b)).sum_comp F]
  simp only [Pieces, Fintype.sum_prod_type]

def slots : Fin (2*k) ⊕ Fin (2*k) ≃ Fin (4*k) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem first (j : Fin (2*k)) : (slots k (.inl j)).val = j.val := rfl
theorem second (j : Fin (2*k)) : (slots k (.inr j)).val = 2*k + j.val := rfl

theorem len_sum : ∑ j, len k a b j = 2*k*(a+b) := by
  rw [← (slots k).sum_comp, Fintype.sum_sum_type]
  simp [len, first, second, Nat.mul_add]

theorem slot_bound (j : Fin (4*k)) :
    start k m a b j + len k a b j ≤ size k m a b := by
  unfold start len size
  rw [Nat.mul_add]
  split
  next h =>
    have e := Nat.mul_le_mul_right a (show j.val+1 ≤ 2*k from h)
    rw [Nat.succ_mul] at e
    omega
  next h =>
    have e := Nat.mul_le_mul_right b (show j.val-2*k+1 ≤ 2*k by omega)
    rw [Nat.succ_mul] at e
    omega

theorem slot_prod (i : Full k m a b) (F : ∀ d, Word d → ℝ) :
    (∏ j, F (len k a b j) (slot k m a b j i)) =
      (∏ j, F a ((parts k m a b i).2.1 j)) * ∏ j, F b ((parts k m a b i).2.2 j) := by
  rw [← (slots k).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    simp [slot, start, len, first, parts, stream]
    exact congrArg (fun d => F d (cut (m+j.val*a) d i)) (ite_eq_left j.isLt)
  · refine prod_congr rfl fun j _ => ?_
    simp [slot, start, len, second, parts, stream]
    exact congrArg (fun d => F d (cut (m+2*k*a+j.val*b) d i))
      (ite_eq_right (show ¬2*k+j.val < 2*k by omega))

#print axioms parts_bijective
#print axioms sum_parts
#print axioms len_sum
#print axioms slot_bound
#print axioms slot_prod
end WordArrays
