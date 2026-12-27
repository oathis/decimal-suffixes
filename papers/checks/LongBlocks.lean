import FiniteSmoothing
import CanonicalWords
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Uniformity in the length and the actual integer sum

For fixed a, s, v one choice of b and hence one k works for all
sufficiently large n and every word law retaining at least half its
mass. The length may be very large. No computation over a^n is needed.
-/
open Real Filter Finset PrefixTree
open scoped Topology
noncomputable section
namespace Smoothing
set_option maxHeartbeats 1000000
variable {a b n : ℕ} {s v : ℝ}
local notation "T" => (a^b : ℕ)

def Long (a b n : ℕ) (s : ℝ) : Prop :=
  3*b ≤ n ∧ (b:ℝ) * exp ((↑(a^b : ℕ) : ℝ) - rate s * ((n:ℝ) - 2*b) * log a) ≤
    exp (-(s * ((n:ℝ) * log a))) * ((1:ℝ)/2)^((a^b)^2 : ℕ)

theorem eventually_long (h : Ready a b s v) : ∀ᶠ n in atTop, Long a b n s := by
  have lp := log_base h.base
  have gap := sub_pos.mpr (rate_gt h.gap)
  let C := log (b:ℝ) + T + 2 * rate s * b * log a -
    (↑(T^2 : ℕ) : ℝ) * log (1/2)
  have big : ∀ᶠ n : ℕ in atTop, C / ((rate s - s) * log a) < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big, eventually_ge_atTop (3*b)] with n hn size
  refine ⟨size, ?_⟩
  have e := (div_lt_iff₀ (mul_pos gap lp)).mp hn
  unfold C at e
  conv_lhs => lhs; rw [← exp_log (Nat.cast_pos.mpr h.pos : (0:ℝ) < b)]
  have eq : ((1:ℝ)/2)^(T^2) = exp ((↑(T^2 : ℕ) : ℝ)*log (1/2)) := by
    rw [exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 1/2)]
  rw [← exp_add, eq, ← exp_add, exp_le_exp]
  linarith only [e]

theorem absorb (l : Long a b n s)
    {u : ℝ} (hu : 1/2 ≤ u) :
    (b:ℝ)*exp ((T:ℝ) - rate s * ((n:ℝ) - 2*b) * log a) / u^(T^2) ≤
      exp (-(s * ((n:ℝ) * log a))) := by
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < u) _)]
  exact l.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hu _) (exp_pos _).le)

structure WordLaw (a n : ℕ) where
  p : Fin (a^n) → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace WordLaw
variable (P : WordLaw a n) (ha : 2 ≤ a)

def tree := Tree.canonical ha P.p P.nn P.total

def keep (s v : ℝ) := (P.tree ha).keep v (eps s)

def u (s v : ℝ) := (P.tree ha).retained (P.keep ha s v)

def atSum (s v : ℝ) (k m : ℕ) :=
  ∑ w : Fin k → Fin (a^n) with (∑ i, (w i).val) = m,
    (P.tree ha).trimJoint (P.keep ha s v) w

theorem atom (h : Ready a b s v) (l : Long a b n s) (hu : 1/2 ≤ P.u ha s v) (m : ℕ) :
    P.atSum ha s v (T^2) m ≤ exp (-(s * ((n:ℝ) * log a))) := by
  have pos : 0 < P.u ha s v := lt_of_lt_of_le (by norm_num) hu
  have step := (P.tree ha).trimmed_bound h l.1 ((m:ℝ)/(a:ℝ)^n) pos
  have eq : P.atSum ha s v (T^2) m =
      ∑ w : Fin (T^2) → Fin (a^n) with (∑ i, (P.tree ha).Y (w i)) = (m:ℝ)/(a:ℝ)^n,
        (P.tree ha).trimJoint (P.keep ha s v) w := by
    unfold atSum
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact Tree.canonical_event ha P.p P.nn P.total w m
  rw [eq]
  exact step.trans (absorb l hu)

end WordLaw

theorem universal (ha : 2 ≤ a) (hs : 0 < s) (hu : s < 1) (hv : 0 < v) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ P : WordLaw a n,
      1/2 ≤ P.u ha s v → ∀ m, P.atSum ha s v k m ≤ exp (-(s * ((n:ℝ) * log a))) := by
  obtain ⟨b, h⟩ := choose ha hs hu hv
  refine ⟨(a^b)^2, pow_pos (lt_of_lt_of_le (by decide : 0 < 2) h.large) _, ?_⟩
  exact (eventually_long h).mono (fun _ l P => P.atom ha h l)

#print axioms eventually_long
#print axioms absorb
#print axioms WordLaw.atom
#print axioms universal
end Smoothing
