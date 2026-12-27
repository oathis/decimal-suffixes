import PaperMoments
import FourierHit

/-!
# From absolute Fourier sums to the dependent-process estimate

All quantities are evaluated separately on a fixed history, under the
retained part of the reference law, before division by its mass. The only
frequency assumptions are the aggregate single and mixed upper bounds.
The zero retained-mass case is allowed. Neither the indicator discrepancy
nor the variance estimate is assumed. In the mixed sum both orders occur
and the diagonal is absent.
-/
noncomputable section
namespace FourierData
open SieveConclusion BlockTransfer Finset FourierHit
open PairMoments (E mass weight mass_nn)

variable {k : ℕ} {W : Words k} {h : Fin W.histories} {X β c K : ℝ}

def fiber (W : Words k) (h : Fin W.histories) :=
  univ.filter (fun i => W.history i = h)

def singles {m : ℕ} (W : Words k) (h : Fin W.histories)
    (U : Fin W.count → ℕ) (target : Fin m → Target) (j : Fin m) :=
  spectrum (fiber W h) (weight W) U (target j)

def pairs {m : ℕ} (W : Words k) (h : Fin W.histories)
    (U : Fin W.count → ℕ) (target : Fin m → Target) (j l : Fin m) :=
  if j = l then 0 else mixed (fiber W h) (weight W) U (target j) (target l)

theorem normalize {M t A : ℝ} (hm : 0 ≤ M) (bound : t ≤ M * A) (ha : 0 ≤ A) :
    t / M ≤ A := by
  rcases hm.eq_or_lt with e|p
  · rw [← e, div_zero]
    exact ha
  · rw [div_le_iff₀' p]
    exact bound

theorem recover {M z t A : ℝ} (hm : 0 ≤ M) (le : z ≤ t) (bound : t ≤ M * A) :
    z ≤ M * (z / M) := by
  rcases hm.eq_or_lt with e|p
  · rw [← e, zero_mul] at bound ⊢
    exact le.trans bound
  · rw [mul_div_cancel₀ _ p.ne']

structure Hits (W : Words k) (h : Fin W.histories) (X β c K : ℝ) where
  m : ℕ
  positive : 0 < m
  U : Fin W.count → ℕ
  target : Fin m → Target
  R : ℝ
  cap : ∀ j, (target j).b ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, (target j).hit (U i)
  density : c * X ≤ (m : ℝ) * (Real.log X)^2
  cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X
  one : ∑ j, singles W h U target j ≤ mass W h * (K * Real.exp (Real.log X / 2))
  two : ∑ j, ∑ l, pairs W h U target j l ≤ mass W h * (K * X)

namespace Hits
variable (V : Hits W h X β c K)

def A (j : Fin V.m) := singles W h V.U V.target j / mass W h
def F (j l : Fin V.m) := pairs W h V.U V.target j l / mass W h

theorem single_nn (j : Fin V.m) : 0 ≤ singles W h V.U V.target j := by
  unfold singles FourierHit.spectrum
  exact sum_nonneg (fun _ _ => norm_nonneg _)

theorem pair_nn (j l : Fin V.m) : 0 ≤ pairs W h V.U V.target j l := by
  unfold pairs
  split
  · exact le_refl _
  · exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))

theorem one_mode (j : Fin V.m) :
    singles W h V.U V.target j ≤ mass W h * V.A j :=
  recover (mass_nn W h) (single_le_sum (fun i _ => V.single_nn i) (mem_univ j)) V.one

theorem pair_mode (j l : Fin V.m) :
    pairs W h V.U V.target j l ≤ mass W h * V.F j l := by
  apply recover (mass_nn W h) _ V.two
  exact le_trans (single_le_sum (fun i _ => V.pair_nn j i) (mem_univ l))
    (single_le_sum (fun t _ => sum_nonneg (fun i _ => V.pair_nn t i)) (mem_univ j))

theorem single_bound (j : Fin V.m) :
    |E W h (fun i => (V.target j).hit (V.U i)) - mass W h| ≤ mass W h * V.A j :=
  (FourierHit.single (fiber W h) (weight W) V.U (V.target j)).trans (V.one_mode j)

theorem pair_bound (j l : Fin V.m) (ne : j ≠ l) :
    E W h (fun i => (V.target j).hit (V.U i) * (V.target l).hit (V.U i)) ≤
      mass W h * (1 + V.A j + V.A l + V.F j l) := by
  have hf := V.pair_mode j l
  rw [pairs, ite_eq_right ne] at hf
  have both := FourierHit.pair (fiber W h) (weight W) V.U (V.target j) (V.target l)
  have upper :
      E W h (fun i => (V.target j).hit (V.U i) * (V.target l).hit (V.U i)) - mass W h ≤
        mass W h * V.A j + mass W h * V.A l + mass W h * V.F j l :=
    (le_abs_self _).trans (both.trans (add_le_add (add_le_add (V.one_mode j) (V.one_mode l)) hf))
  linarith

def paper (hx : 0 ≤ X) (hk : 0 ≤ K) : PaperMoments.Hits W h X β c K where
  m := V.m
  positive := V.positive
  J := fun j i => (V.target j).flag (V.U i)
  b := fun j => (V.target j).b
  R := V.R
  bp := fun j => (V.target j).b_pos.le
  cap := V.cap
  score := V.score
  A := V.A
  F := V.F
  ann j := div_nonneg (V.single_nn j) (mass_nn W h)
  fnn j l := div_nonneg (V.pair_nn j l) (mass_nn W h)
  single := V.single_bound
  pair := V.pair_bound
  density := V.density
  cutoff := V.cutoff
  singles := by
    simp only [A, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact normalize (mass_nn W h) V.one (mul_nonneg hk (Real.exp_pos _).le)
  pairs := by
    simp only [F, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact normalize (mass_nn W h) V.two (mul_nonneg hk hx)

end Hits

variable {D : Experiments ℝ}

/-- Frequency inputs for the scalar budget. The word law, dimensions,
and all time-uniform hypotheses refer to one source. -/
structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  K : ℝ
  β : ℝ
  cp : 0 < c
  kn : 0 ≤ K
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits (words n w) h (X n) β c K)

namespace Data

def paper (A : Data D) : PaperMoments.Data D where
  toSource := A.toSource
  c := A.c
  K := A.K
  β := A.β
  cp := A.cp
  small := A.small
  small' := A.small'
  room := A.room
  hits := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    obtain ⟨n₁, hn₁⟩ := A.growth 0
    refine ⟨n₀+n₁, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n (by omega) w h high
    exact ⟨V.paper (hn₁ n (by omega)) A.kn⟩

theorem bad (A : Data D) : D.BadHistories := A.paper.bad

end Data

#print axioms recover
#print axioms Hits.single_bound
#print axioms Hits.pair_bound
#print axioms Hits.paper
#print axioms Data.bad

end FourierData
