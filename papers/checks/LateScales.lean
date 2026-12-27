import SharedWindows

/-!
# Whole sequences of usable scales

Initial dyadic indices may give width zero or one. Dropping a finite
prefix preserves all selection conditions. Every later frame has its
literal positive length and the marked set provides the prime list.
-/
open Filter ChosenScales VisitBounds VisitBounds.Dyadic
noncomputable section
namespace ActualDigits
variable (P : Process)

structure Large (f : ℕ → ℕ)  : Prop extends P.Suitable f where
  wide : ∀ i, 1 < X P.params.C (f i)
  positiveR : ∀ i, 0 < threshold P.params.C (4*P.params.c) (f i)

theorem shifted {f : ℕ → ℕ} (hf : P.Suitable f) (m : ℕ) :
    P.Suitable (fun i => f (i+m)) where
  strict := fun _ _ h => hf.strict (Nat.add_lt_add_right h m)
  late i := (Nat.le_add_right i m).trans_lt (hf.late _)
  positive i := hf.positive (i+m)
  count i := hf.count (i+m)
  dense i := hf.dense (i+m)
  small ε he := (tendsto_add_atTop_nat m).eventually (hf.small ε he)

theorem late : ∃ f, Large P f := by
  obtain ⟨f,hf⟩ := P.select
  have big := ((X_top P.params.CPos).comp hf.strict.tendsto_atTop).eventually
    (eventually_gt_atTop (1:ℝ))
  have pos := hf.strict.tendsto_atTop.eventually
    (threshold_large P.params.CPos (mul_pos (by norm_num : (0:ℝ)<4) P.params.cPos))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (big.and pos)
  refine ⟨_,shifted P hf m, fun i => ?_, fun i => ?_⟩
  · exact Nat.one_lt_cast.mp (hm (i+m) (Nat.le_add_left _ _)).1
  · exact (pow_pos ((Nat.zero_le _).trans_lt (hf.late (i+m))) 5).trans_le
      (hm (i+m) (Nat.le_add_left _ _)).2

theorem length_pos {k x : ℕ} (hk : 0 < k) (hx : 1 < x) : 0 < blockLength k x := by
  have hp := Real.log_pos (Nat.one_lt_cast.mpr hx : (1:ℝ)<x)
  have h : 0 < ⌈2*Real.log x / Real.log 10⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (mul_pos two_pos hp) (Real.log_pos (by norm_num)))
  exact Nat.mul_pos (by omega) (by omega)

def scale {f : ℕ → ℕ} (hf : Large P f)
    (prime : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) (k i : ℕ) : Scale where
  X := X P.params.C (f i)
  R := threshold P.params.C (4*P.params.c) (f i)
  lag := blockLength k (X P.params.C (f i)) - 1
  start := 2^(f i) / 2
  n := 2^(f i) / 2 + 1
  ps := marked P.A (X P.params.C (f i))
  hX := hf.wide i
  hR := hf.positiveR i
  hn := Nat.succ_pos _
  hN := hf.count i
  prime p h := (prime p ((mem_marked _ _ _).mp h).2.2).1
  cop p h := (prime p ((mem_marked _ _ _).mp h).2.2).2
  low _ h := ((mem_marked _ _ _).mp h).1
  high _ h := ((mem_marked _ _ _).mp h).2.1

theorem lag_length {f : ℕ → ℕ} (hf : Large P f)
    (prime : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) {k : ℕ} (hk : 0 < k)
    (i : ℕ) : (scale P hf prime k i).lag + 1 =
      blockLength k (scale P hf prime k i).X := Nat.sub_add_cancel (length_pos hk (hf.wide i))

#print axioms shifted
#print axioms late
#print axioms scale
#print axioms lag_length
end ActualDigits
