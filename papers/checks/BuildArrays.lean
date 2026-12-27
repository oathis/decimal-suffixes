import SingleScale

/-! Assembly from a genuine stationary source. All estimates refer to
the same sequence of scales, length law, and marked primes. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits DecimalSmoothing
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 1024

open WordArrays

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D)
  (he : Ergodic T κ) (hp : PositiveRate ten κ T D hD) (M : Marking)
local notation "P₀" => process κ T D hD he hp M
variable {f : ℕ → ℕ} (hf : Large (process κ T D hD he hp M) f) (k : ℕ)
local notation "s₀" => scale (P₀) hf M.prime k

set_option maxRecDepth 6000

theorem build_arrays (adm : Admissible κ T D M) (v : ℝ) (hv : 0 < v)
    (ret : Smoothing.Retains ten (law ten κ T D hD) exponent v) (hk : 0 < k) :
    Nonempty (Arrays κ T D hD P₀ hf M.prime v k) := by
  let P := P₀
  let L := law ten κ T D hD
  let s := s₀
  let O := observed κ T D hD he hp M hf k adm
  let D₁ : Experiments ℝ := ⟨P.params,O.window⟩
  let X (i : ℕ) := ((s i).X:ℝ)
  have length (i : ℕ) : ∑ j, windowLen k (X i) j = (s i).lag+1 :=
    (windowLen_sum k (s i).X).trans (lag_length P hf M.prime hk i).symm
  let R (i : ℕ) (j : Fin (s i).n) :=
    record κ T D hD he v k (s i) (2^(f i)) (span_le P hf M.prime k i) P.params.c
      j P.params.cPos (lag_length P hf M.prime hk i)
  obtain ⟨h,lower,rate⟩ := ScaleFacts.rate P
  obtain ⟨B,bp,short⟩ := ScaleFacts.short P hf M.prime hk
  have grow := ScaleFacts.growth P hf M.prime k
  have small : P.params.c ≤ 1/32 := ScaleFacts.small κ T D hD he hp M
  let E : DecimalSmoothing.Data L v D₁ := {
    k := 4*k
    positive := Nat.mul_pos (by decide) hk
    words := fun i j => (R i j).W
    link := fun i j => (R i j).link
    X := X
    growth := grow
    δ := P.params.c
    C := 8
    pos := P.params.cPos
    nn := by norm_num
    H := P.H
    h := h
    decreasing := P.dec
    lower := lower
    rate := rate
    past := fun i j => (s i).start + (show Fin (s i).n from j).val
    len := fun i => windowLen k (X i)
    long := WordArrays.long k X grow
    B := B
    bpos := bp
    short := by
      obtain ⟨n,hn⟩ := short
      refine ⟨n,fun i hi => ?_⟩
      dsimp only
      rw [length i,Nat.cast_add,Nat.cast_one]
      exact hn i hi
    full := fun i j => (R i j).full
    history := fun i j => (R i j).hist
    marginal := fun i j => (R i j).marginal
    oneBlock := by
      intro ε hε
      obtain ⟨n,hn⟩ := loss_small k X grow L v hv ret ε hε
      refine ⟨n,fun i hi j l => ?_⟩
      exact ((R i j).loss l).le.trans (hn i hi l)
    c := P.params.c/16
    β := 4*P.params.c
    copies := k
    blocks := rfl
    cp := div_pos P.params.cPos (by norm_num)
    small := le_rfl
    small' := by linarith only [small]
    room := le_rfl
    hits := by
      obtain ⟨n,hn⟩ := ScaleFacts.dense P hf M.prime k
      exact ⟨n, fun i hi j => (R i j).hits (hn i hi) (ScaleFacts.cutoff P hf M.prime k i)⟩ }
  refine ⟨⟨O,E,rfl,rfl,fun _ => rfl,rfl,?_,length,?_⟩⟩
  · intro i j hj
    exact congrArg ((s i).start + ·) (slot_eq (s i) hj)
  · intro i j
    change windowLen k (X i) j = FourierProduct.ell (X i) (if j.val < 2*k then 2 else 4)
    unfold windowLen len
    split <;> rfl

#print axioms build_arrays
end Assembly
