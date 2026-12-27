import GridSieve

/-!
# From rational samples to the common bad-history estimate

No large-sieve inequality is assumed. The remaining Fourier bookkeeping
is the exact identification of each transform sum with the sum indexed
by distinct reduced fractions, including both orders of a pair.
The maximum-atom bound is an independent smoothing hypothesis.
-/
open FourierHit (Target)
open FourierBlocks (Law Product)
open BlockTransfer SieveConclusion Real
open FourierProduct (ell)
noncomputable section
namespace GridTransfer

structure Spectrum (P : Law) (X : ℝ) (r k : ℕ) (total : ℝ) where
  size : ℕ
  M : ℕ
  samples : RationalGrid.Samples (Fin size) M
  match_total : total = samples.total P k
  limit : (M : ℝ)^2 ≤ 16 * X^r
  positive : 0 < k
  atom : ∀ i, P.coefficient positive i ≤ Real.exp (-(3/4 * ((P.width : ℝ) * Real.log 10)))

def Spectrum.coefficients {P : Law} {X : ℝ} {r k : ℕ} {total : ℝ}
    (A : Spectrum P X r k total) (hx : 1 ≤ X) (hw : P.width = ell X r) :
    SieveFourier.Coefficients X (4 * π) r k total := by
  rw [A.match_total]
  exact A.samples.coefficients P A.positive hw hx A.limit A.atom

variable {n k : ℕ} {W : Words n} {h : Fin W.histories} {X β c : ℝ}

structure Hits (W : Words n) (h : Fin W.histories) (X β c : ℝ) (k : ℕ) where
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
  P : Law
  Q : Law
  firstWidth : P.width = ell X 2
  secondWidth : Q.width = ell X 4
  product : Product W h U k P Q
  large : 1 ≤ X
  first : Spectrum P X 2 k (∑ j, (product.first (cop j)).power)
  second : Spectrum Q X 4 k
    ((∑ j, ∑ l, if j ≠ l then (product.second (cop j) (cop l)).power else 0) / 2)

def Hits.blocks (V : Hits W h X β c k) : FourierBlocks.Hits W h X β c (4 * π) k where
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
  P := V.P
  Q := V.Q
  firstWidth := V.firstWidth
  secondWidth := V.secondWidth
  product := V.product
  first := V.first.coefficients V.large V.firstWidth
  second := V.second.coefficients V.large V.secondWidth

variable {D : Experiments ℝ}

structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  β : ℝ
  copies : ℕ
  blocks : k = 4 * copies
  cp : 0 < c
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits (words n w) h (X n) β c copies)

namespace Data

def sieve (A : Data D) : FourierBlocks.Data D where
  toSource := A.toSource
  c := A.c
  β := A.β
  γ := 4 * π
  copies := A.copies
  blocks := A.blocks
  cp := A.cp
  gn := mul_nonneg (by norm_num) pi_pos.le
  small := A.small
  small' := A.small'
  room := A.room
  hits := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    refine ⟨n₀, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n hn w h high
    exact ⟨V.blocks⟩

theorem bad (A : Data D) : D.BadHistories := A.sieve.bad

end Data

#print axioms Spectrum.coefficients
#print axioms Hits.blocks
#print axioms Data.sieve
#print axioms Data.bad
end GridTransfer
