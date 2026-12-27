import LongBlocks

/-!
# One number of copies for the entire sequence

All sets and probabilities refer to the actual word laws. Short words
for which the chosen set has tiny or zero mass use the entire alphabet.
The power k is selected before the block length n.
-/
open Finset Real Filter PrefixTree
open scoped Topology
noncomputable section
namespace Smoothing
set_option maxHeartbeats 1000000
variable {a b n : ℕ} {s v : ℝ} (ha : 2 ≤ a)

namespace WordLaw
variable (P : WordLaw a n)

def safe (s v : ℝ) :=
  if 1/2 ≤ P.u ha s v then P.keep ha s v else univ

def mass (s v : ℝ) := (P.tree ha).retained (P.safe ha s v)

theorem mass_pos : 0 < P.mass ha s v := by
  unfold mass safe
  split
  next h => exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h
  next _ => rw [Tree.retained, (P.tree ha).total]; norm_num

def sumProb (s v : ℝ) (k m : ℕ) :=
  ∑ w : Fin k → Fin (a^n) with (∑ i, (w i).val) = m,
    (P.tree ha).trimJoint (P.safe ha s v) w

def restrictedProb (s v : ℝ) (k m : ℕ) :=
  ∑ w : Fin k → Fin (a^n) with (∑ i, (w i).val) = m ∧ ∀ i, w i ∈ P.safe ha s v,
    (P.tree ha).joint w

theorem restricted_le (k m : ℕ) :
    P.restrictedProb ha s v k m ≤ P.sumProb ha s v k m := by
  have pos : 0 < P.mass ha s v := P.mass_pos ha
  have upper : P.mass ha s v ≤ 1 := (P.tree ha).retained_le _
  have prob : 0 ≤ P.sumProb ha s v k m :=
    sum_nonneg (fun w _ => prod_nonneg (fun i _ => (P.tree ha).trim_nn _ _))
  have e : P.sumProb ha s v k m = P.restrictedProb ha s v k m / (P.mass ha s v)^k := by
    rw [sumProb, Tree.trim_event, restrictedProb, mass]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp
  exact ((eq_div_iff (pow_pos pos k).ne').mp e).symm.le.trans
    (mul_le_of_le_one_right prob (pow_le_one₀ pos.le upper))

theorem pointwise (h : Ready a b s v) (l : Long a b n s) (hu : 1/2 ≤ P.u ha s v) (m : ℕ) :
    P.sumProb ha s v ((a^b)^2) m ≤ exp (-(s * ((n:ℝ)*log a))) := by
  rw [sumProb, safe, ite_eq_left hu]
  exact P.atom ha h l hu m

end WordLaw

variable (P : ∀ n, WordLaw a n)

def Retains (s v : ℝ) := Tendsto (fun n => (P n).u ha s v) atTop (𝓝 1)

structure Smooth (s v : ℝ) (k : ℕ) : Prop where
  positive : 0 < k
  limit : Tendsto (fun n => (P n).mass ha s v) atTop (𝓝 1)
  bound : ∀ᶠ n in atTop, ∀ m, (P n).sumProb ha s v k m ≤ exp (-(s * ((n:ℝ)*log a)))

theorem smooth (hs : 0 < s) (hu : s < 1) (hv : 0 < v) (h : Retains ha P s v) :
    ∃ k, Smooth ha P s v k := by
  obtain ⟨b, hb⟩ := choose ha hs hu hv
  have large : ∀ᶠ n in atTop, 1/2 ≤ (P n).u ha s v :=
    h.eventually (le_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  refine ⟨(a^b)^2, pow_pos (lt_of_lt_of_le (by decide : 0 < 2) hb.large) _, ?_, ?_⟩
  · apply Tendsto.congr' _ h
    filter_upwards [large] with n hn
    rw [WordLaw.mass, WordLaw.safe, ite_eq_left hn]
    rfl
  · filter_upwards [large, eventually_long hb] with n hn hl
    exact (P n).pointwise ha hb hl hn

theorem Smooth.untrimmed {k : ℕ} (h : Smooth ha P s v k) :
    ∀ᶠ n in atTop, ∀ m, (P n).restrictedProb ha s v k m ≤ exp (-(s * ((n:ℝ)*log a))) := by
  filter_upwards [h.bound] with n hn
  intro m
  exact ((P n).restricted_le ha k m).trans (hn m)

#print axioms WordLaw.mass_pos
#print axioms WordLaw.restricted_le
#print axioms WordLaw.pointwise
#print axioms smooth
#print axioms Smooth.untrimmed
end Smoothing
