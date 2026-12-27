import WordMarginals

/-!
# Building the reference law from stationary decimal windows

Every word occurs exactly once in the product of history and future
alphabets. Only the reference mass factors, not the original law.
-/
open Finset MeasureTheory DigitReversal DecimalSmoothing
noncomputable section
namespace WordArrays
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

open PrefixTree

theorem samples_total (k d : ℕ) (p : Word d → ℝ) (hp : ∑ x, p x = 1) :
    ∑ x : Samples k d, ∏ j, p (x j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin (2*k)) (x : Word d) => p x)]
  simp [hp]

theorem normalized (P : Source) (k m a b : ℕ) :
    ∑ i : Full k m a b, (P m).p (history m i) *
      (∏ j, (P (len k a b j)).p (slot k m a b j i)) = 1 := by
  let F (u : Pieces k m a b) := (P m).p u.1 *
    ((∏ j, (P a).p (u.2.1 j)) * ∏ j, (P b).p (u.2.2 j))
  have e (i : Full k m a b) : (P m).p (history m i) *
      (∏ j, (P (len k a b j)).p (slot k m a b j i)) = F (parts k m a b i) := by
    rw [slot_prod k m a b i (fun d => (P d).p)]
    rfl
  simp only [e]
  rw [sum_parts k m a b F]
  simp only [F, ← mul_sum,
    samples_total k b _ (P b).total, mul_one,
    samples_total k a _ (P a).total, (P m).total]

def good (P : Source) (v : ℝ) (d z : ℕ) : Bool :=
  decide ((⟨z % 10^d, Nat.mod_lt _ (by positivity)⟩ : Word d) ∈ (P d).safe ten exponent v)

theorem good_at (P : Source) (v : ℝ) (d : ℕ) (x : Word d) :
    good P v d x.val = true ↔ x ∈ (P d).safe ten exponent v := by
  simp [good, Nat.mod_eq_of_lt x.isLt]

theorem loss_good (P : Source) (v : ℝ) (d : ℕ) :
    (∑ x, (P d).p x * (if good P v d x.val then 0 else 1)) =
      1 - (P d).mass ten exponent v := by
  have e (x : Word d) : (P d).p x * (if good P v d x.val then 0 else 1) =
      (P d).p x - (if x ∈ (P d).safe ten exponent v then (P d).p x else 0) := by
    by_cases h : x ∈ (P d).safe ten exponent v <;> simp [good_at, h]
  simp only [e, sum_sub_distrib, (P d).total, ← sum_filter]
  rw [show univ.filter (fun x => x ∈ (P d).safe ten exponent v) =
    (P d).safe ten exponent v by ext x; simp]
  rfl

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (he : Ergodic T κ) (D : Θ → Fin 10) (hD : Measurable D)
  (v : ℝ) (k m a b : ℕ) (F : Flags m)

local notation "P" => law ten κ T D hD
local notation "N" => size k m a b

include he in
theorem reference (i : Full k m a b) :
    BlockTransfer.marginal (P N).p (history m) i *
      (∏ j, BlockTransfer.marginal (P N).p (fun x => (slot k m a b j x).val) i) =
      (P m).p (history m i) * (∏ j, (P (len k a b j)).p (slot k m a b j i)) := by
  rw [marginal_history κ T he D hD (Nat.le_add_right m _)]
  congr 1
  exact prod_congr rfl fun j _ => marginal_cut κ T he D hD (slot_bound k m a b j) i

def words : BlockTransfer.Words (4*k) where
  count := 10^N
  histories := 10^m
  p := (P N).p
  p_nn := (P N).nn
  p_one := (P N).total
  history := history m
  block j i := (slot k m a b j i).val
  good j := good P v (len k a b j)
  high := F.high
  z i := F.z (history m i) (future m i)
  miss i := F.miss (history m i) (future m i)
  low i := F.low _ _
  normalized := by
    simp only [reference κ T he D hD k m a b]
    exact normalized P k m a b

local notation "W" => words κ T he D hD v k m a b F

theorem full : (W).joint = H (P N).p := by
  rw [H, sum_neg_distrib]
  rfl

theorem hist : (W).entropy (W).history = H (P m).p :=
  entropy_history κ T he D hD (Nat.le_add_right m (2*k*(a+b)))

theorem marginal (j : Fin (4*k)) :
    (W).entropy ((W).block j) = H (P (len k a b j)).p :=
  entropy_cut κ T he D hD (slot_bound k m a b j)

theorem oneBlock (j : Fin (4*k)) :
    (W).loss j = 1 - (P (len k a b j)).mass ten exponent v := by
  rw [← loss_good, ← expect_cut κ T he D hD (slot_bound k m a b j)
    (fun x => if good P v (len k a b j) x.val then 0 else 1)]
  refine sum_congr rfl fun i _ => ?_
  change (if good P v (len k a b j) (slot k m a b j i).val then 0 else (P N).p i) =
    (P N).p i * (if good P v (len k a b j) (slot k m a b j i).val then 0 else 1)
  split <;> simp

#print axioms normalized
#print axioms words
#print axioms full
#print axioms hist
#print axioms marginal
#print axioms oneBlock
end WordArrays
