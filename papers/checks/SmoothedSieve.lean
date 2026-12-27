import DecimalSmoothing

/-!
# Supplying the smoothing estimate to the common experiments

The remaining input is a precise correspondence with the retained
product laws and the reduced-mode sums. No atom or large sieve estimate
is an input field. Both block lengths use the same k.
-/
open FourierHit (Target)
open FourierBlocks (Law Product)
open BlockTransfer SieveConclusion Real Smoothing
open FourierProduct (ell)
open scoped Topology
noncomputable section
namespace DecimalSmoothing
set_option maxHeartbeats 1100000
variable {n k : ℕ} {W : Words n} {h : Fin W.histories} {X β c : ℝ}
  {L : Source} {v : ℝ}

theorem ell_grows (x : ℕ → ℝ) (g : ∀ M : ℝ, Eventually fun n => M ≤ x n)
    (r : ℕ) (hr : 1 ≤ r) : Filter.Tendsto (fun n => ell (x n) r) Filter.atTop Filter.atTop := by
  have lp : 0 < log 10 := log_pos (by norm_num)
  apply Filter.tendsto_atTop.mpr
  intro m
  obtain ⟨k, hk⟩ := g (exp ((m:ℝ) * log 10))
  apply Filter.eventually_atTop.mpr
  refine ⟨k, fun n hn => ?_⟩
  have h1 : 1 ≤ x n := (one_le_exp (by exact mul_nonneg (Nat.cast_nonneg _) lp.le)).trans (hk n hn)
  have hlog := log_le_log (exp_pos _) (hk n hn)
  rw [log_exp] at hlog
  have bound := (FourierProduct.ceiling h1 r).1
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_right _ lp
  exact hlog.trans ((le_mul_of_one_le_left (log_nonneg h1) rr).trans bound)

structure Hits (L : Source) (v : ℝ) (W : Words n) (h : Fin W.histories) (X β c : ℝ) (k : ℕ) where
  m : ℕ
  positive : 0 < m
  U : Fin W.count → ℕ
  target : Fin m → Target
  cop : ∀ j, (target j).q.Coprime 10
  R : ℝ
  cap : ∀ j, (target j).b ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, (target j).hit (U i)
  density : c * X ≤ (m : ℝ) * (Real.log X)^2
  cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X
  product : Product W h U k (block L v (ell X 2)) (block L v (ell X 4))
  large : 1 ≤ X
  first : Sampling (block L v (ell X 2)) X 2 k (∑ j, (product.first (cop j)).power)
  second : Sampling (block L v (ell X 4)) X 4 k
    ((∑ j, ∑ l, if j ≠ l then (product.second (cop j) (cop l)).power else 0) / 2)

def Hits.grid (V : Hits L v W h X β c k) {hk : 0 < k}
    (e2 : Atoms L v (ell X 2) k hk) (e4 : Atoms L v (ell X 4) k hk) :
    GridTransfer.Hits W h X β c k where
  m := V.m
  positive := V.positive
  U := V.U
  target := V.target
  cop := V.cop
  R := V.R
  cap := V.cap
  score := V.score
  density := V.density
  cutoff := V.cutoff
  P := block L v (ell X 2)
  Q := block L v (ell X 4)
  firstWidth := rfl
  secondWidth := rfl
  product := V.product
  large := V.large
  first := spectrum L v e2 V.first
  second := spectrum L v e4 V.second

variable {D : Experiments ℝ}

structure Data (L : Source) (v : ℝ) (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  β : ℝ
  copies : ℕ
  blocks : k = 4 * copies
  cp : 0 < c
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits L v (words n w) h (X n) β c copies)

namespace Data
variable (A : Data L v D)

def grid (hs : Smooth ten L exponent v A.copies) : GridTransfer.Data D where
  toSource := A.toSource
  c := A.c
  β := A.β
  copies := A.copies
  blocks := A.blocks
  cp := A.cp
  small := A.small
  small' := A.small'
  room := A.room
  hits := by
    apply Filter.eventually_atTop.mp
    have large2 := (ell_grows A.X A.growth 2 (by decide)).eventually (atoms L v hs)
    have large4 := (ell_grows A.X A.growth 4 (by decide)).eventually (atoms L v hs)
    filter_upwards [Filter.eventually_atTop.mpr A.hits, large2, large4] with i hit e2 e4
    intro w h high
    obtain ⟨V⟩ := hit w h high
    exact ⟨V.grid e2 e4⟩

theorem bad (hs : Smooth ten L exponent v A.copies) : D.BadHistories :=
  (A.grid hs).bad
end Data
#print axioms ell_grows
#print axioms Hits.grid
#print axioms Data.grid
#print axioms Data.bad
end DecimalSmoothing
