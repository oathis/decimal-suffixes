import ChosenScales
import VisitScales
import BlockTransfer
import GapSupply

/-!
# Common scales and histories for the two sides of the contradiction

The same threshold c determines the entropy rate, the offset test
and the acceptable information cost. Our upper bound on information
is only required for all sufficiently late members of one subsequence.
-/
noncomputable section
open SieveConclusion EntropyScales VisitBounds.Dyadic
open scoped Topology
namespace ChosenScales

/-- Concavity of stationary block entropy implies subadditivity. -/
theorem subadd {H : ℕ → ℝ} (start : H 0 = 0)
    (dec : ∀ i, H (i+2) - H (i+1) ≤ H (i+1) - H i) :
    ∀ m n, H (m+n) ≤ H m + H n := by
  have anti : Antitone (fun i => H (i+1) - H i) := antitone_nat_of_succ_le dec
  intro m n
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have e : H (m+n+1) - H (m+n) ≤ H (n+1) - H n := anti (Nat.le_add_left n m)
    rw [← Nat.add_assoc]
    linarith

/-- Data fixed before selecting any scale. -/
structure Process where
  params : Parameters ℝ
  dLe : params.d ≤ 1
  A : ℕ → Bool
  divergent : ∀ B : ℝ, ∃ n, B < reciprocalSum A n
  H : ℕ → ℝ
  zero : H 0 = 0
  dec : ∀ i, H (i+2) - H (i+1) ≤ H (i+1) - H i
  floor : ∀ n : ℕ, (n:ℝ) * (32 * params.c * Real.log 10) ≤ H n

namespace Process
variable (P : Process)
abbrev Suitable (f : ℕ → ℕ) := Good P.A P.params.C P.H f

theorem select : ∃ f, P.Suitable f := by
  have lp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  apply choose P.params.CPos P.A P.H _ (subadd P.zero P.dec) P.divergent
  intro n
  refine le_trans ?_ (P.floor n)
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) P.params.cPos.le) lp.le)

theorem increments (i : ℕ) :
    P.H i + 32 * P.params.c * Real.log 10 ≤ P.H (i+1) := by
  linarith [BlockTransfer.increment P.dec P.floor i]

open Filter
variable {f : ℕ → ℕ}

/-- Both finite side conditions for the missing-word argument now hold on
the subsequence supplied by selection. No estimates on prime densities
beyond divergence of the marked reciprocal sum were used to select f. -/
theorem ready (g : P.Suitable f) :
    ∀ᶠ i in atTop,
    let j := f i
    let Xj := (X P.params.C j : ℝ)
    let Nj := (N P.A P.params.C j : ℝ)
    4 * Real.log 10 ≤ Nj * Real.log Xj ∧
    2 * P.H (2^j) - P.H (2 * 2^j) ≤ 4 * P.params.c * (Nj * Real.log Xj) := by
  have hC := P.params.CPos
  have q := (scale_ratio hC).comp g.strict.tendsto_atTop
  have logtop := (Real.tendsto_log_atTop.comp (X_top hC)).comp g.strict.tendsto_atTop
  have lp : 0 < 1/P.params.C := one_div_pos.mpr hC
  let a := (1 / P.params.C) / 2
  have ap : 0 < a := half_pos lp
  have small := g.small (4*P.params.c*a)
    (mul_pos (mul_pos (by norm_num) P.params.cPos) ap)
  filter_upwards [logtop.eventually (eventually_ge_atTop (4*Real.log 10)),
    q.eventually_const_lt (show a < 1/P.params.C from half_lt_self lp), small] with i hl hq hs
  let j := f i
  let x := (X P.params.C j : ℝ)
  let n := (N P.A P.params.C j : ℝ)
  have xp : 0 < x := Nat.cast_pos.mpr (g.positive i)
  have np : 1 ≤ n := Nat.one_le_cast.mpr (g.count i)
  have pow : 0 < (2:ℝ)^j := pow_pos zero_lt_two _
  change 4 * Real.log 10 ≤ Real.log x at hl
  change a < x * Real.log x / (2:ℝ)^j at hq
  change (2 * P.H (2^j) - P.H (2 * 2^j)) / (2:ℝ)^j < 4*P.params.c*a*(n/x) at hs
  constructor
  · have hlog : 0 ≤ Real.log x := le_trans
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10))) hl
    exact hl.trans (le_mul_of_one_le_left hlog np)
  · refine ((div_lt_iff₀ pow).mp hs).le.trans ?_
    calc
      _ = (4*P.params.c*(n/x))*(a*(2:ℝ)^j) := by ring
      _ ≤ (4*P.params.c*(n/x))*(x * Real.log x) := mul_le_mul_of_nonneg_left
        ((lt_div_iff₀ pow).mp hq).le (mul_nonneg
          (mul_nonneg (by norm_num) P.params.cPos.le)
          (div_nonneg (zero_le_one.trans np) xp.le))
      _ = _ := by rw [mul_assoc, ← mul_assoc (n/x), div_mul_cancel₀ _ xp.ne']

end Process

#print axioms subadd
#print axioms Process.select
#print axioms Process.increments
#print axioms Process.ready
end ChosenScales
