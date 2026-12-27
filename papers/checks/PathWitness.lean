import PathRun
import ShiftSpace

/-! Finite legal decimal paths, represented by two-sided observations padded
with zero outside their recorded interval. No admissibility claim is made
for windows crossing either padding boundary. -/

open DecimalTransfer DigitReversal Finset
open scoped Classical
noncomputable section
namespace PathSource

private def raw {n : ℕ} (w : Fin n → Fin 10) (i : ℕ) : Fin 10 :=
  if h : i < n then w ⟨i,h⟩ else 0

private def values {n : ℕ} (w : Fin n → Fin 10) (i : ℕ) := (raw w i).val

private def pad {n : ℕ} (w : Fin n → Fin 10) : Seq :=
  fun i => if 0 ≤ i then raw w i.toNat else 0

private theorem pad_nat {n : ℕ} (w : Fin n → Fin 10) (i : ℕ) :
    pad w (i:ℤ) = raw w i := by simp [pad]

private theorem read_back {n : ℕ} {u v : Fin n → Fin 10}
    (h : U S digit n (pad u) = U S digit n (pad v)) : u = v := by
  have e := (U_eq_iff S digit (by decide) n _ _).mp h
  funext i
  specialize e i.val i.isLt
  simpa only [digit_iterate, pad_nat, raw, dite_eq_left i.isLt] using e

private theorem count (G : Sieve) (n x : ℕ) :
    (∑ w : Fin n → Fin 10, if accepts G n x (values w) then 1 else 0) = G.paths n x := by
  induction n generalizing x with
  | zero =>
    by_cases hx : G.unit x = true <;> simp [accepts, Sieve.paths, hx]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin 10)
    have hd (d : Fin 10) (w : Fin n → Fin 10) : values (e (d,w)) 0 = d.val := by
      simp only [values, raw, dite_eq_left (Nat.zero_lt_succ _)]
      rfl
    have hw (d : Fin 10) (w : Fin n → Fin 10) :
        (fun j => values (e (d,w)) (j+1)) = values w := by
      funext i
      by_cases h : i < n
      · simp only [values, raw, dite_eq_left h, dite_eq_left (Nat.succ_lt_succ h)]
        rfl
      · simp only [values, raw, dite_eq_right h,
          dite_eq_right (show ¬ i+1 < n+1 by omega)]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Sieve.paths]
    by_cases hx : G.unit x = true
    · rw [ite_eq_left hx, total_eq_sum, ← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro d _
      simp only [accepts, hx, true_and, hd, hw]
      exact ih _
    · simp [accepts,hx]

theorem path_words (G : Sieve) (n x : ℕ) :
    ∃ W : Finset Seq, W.card = G.paths n x ∧ Set.InjOn (U S digit n) ↑W ∧
      ∀ y ∈ W, ∀ t w : ℕ, t+w ≤ n → ∀ p : ℕ, Nat.Prime p → p ∣ G.q →
        (SharedWindows.survivors (fun j => (y (↑(t+j : ℕ))).val) w p).Nonempty := by
  let A := univ.filter (fun w : Fin n → Fin 10 => accepts G n x (values w))
  refine ⟨A.image pad, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (fun u v h => read_back (congrArg (U S digit n) h))]
    unfold A
    rw [card_filter]
    exact count G n x
  · intro y hy z hz h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact congrArg pad (read_back h)
  · intro y hy t w hw p hp hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    simp only [pad_nat]
    exact window_survives (mem_filter.mp hu).2 t w hw hp hq

#print axioms path_words
end PathSource
