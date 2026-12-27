import VisitBudget

/-!
# From per-sample digit identities to both asymptotic visit estimates

The late-time averaging and score identities specify how the finite
experiments are built. No bound on their expected charges is an input.
A polynomial threshold j^5 suffices in this variant of Section 8 because
we use the coarser repeat count 4L for each of the possible earlier times.
The alignment of the scales with the logarithmic construction in Section 3
is separate from this argument.
-/
open SieveConclusion Filter Finset
open scoped Topology
noncomputable section
namespace VisitBounds

namespace Scale
variable (S : Scale)

/-- Conditions eventually needed for repeated visits. Here j is the
original dyadic index of a selected scale, not its subsequence number. -/
def Sparse (K j : ℕ) : Prop :=
  S.lag + 1 ≤ K * j ∧ S.X ≤ j^2 * S.ps.card ∧ j^5 ≤ S.R

theorem sparse_budget {K j : ℕ} (s : S.Sparse K j) (hj : 0 < j) :
    S.tailBound ≤ (8 * (K : ℝ) * K) / j := by
  have arith :
      S.lag * (4 * (S.lag+1) * (2 * S.X)) * j ≤ 8 * K * K * (S.R * S.ps.card) := by
    calc
      _ ≤ (K*j) * (4 * (K*j) * (2 * (j^2 * S.ps.card))) * j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_trans (Nat.le_succ _) s.1)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ s.1) (Nat.mul_le_mul_left _ s.2.1)))
      _ = 8 * K * K * (j^5 * S.ps.card) := by ring
      _ ≤ 8 * K * K * (S.R * S.ps.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s.2.2)
  unfold tailBound price
  rw [← mul_div_assoc, ← mul_div_assoc, div_div, div_le_div_iff₀
    (mul_pos (Nat.cast_pos.mpr S.hR) (Nat.cast_pos.mpr S.hN)) (Nat.cast_pos.mpr hj)]
  exact_mod_cast arith

def spacing : ℝ := (S.n : ℝ) / (S.X * Real.log S.X)

theorem budget_as_ratio :
    S.budget / S.n =
      2 * (1 + (1 + Real.log 2) / Real.log S.X) / S.spacing := by
  have x : 1 < (S.X : ℝ) := Nat.one_lt_cast.mpr S.hX
  have logne := (Real.log_pos x).ne'
  unfold budget spacing
  rw [div_div_eq_mul_div, Real.log_mul (by norm_num) (zero_lt_one.trans x).ne']
  congr 1
  rw [show ∀ u v : ℝ, 2 * u * (S.X * v) = 2 * (S.X : ℝ) * (u * v) from
      fun _ _ => by ring]
  rw [add_mul, one_mul, div_mul_cancel₀ _ logne]
  ring

end Scale

/-- A particular realization of a window by the actual gated first and
repeat terms. The number of time slots is n and the blocks have length
lag+1. Time is averaged uniformly. The sample distribution is arbitrary. -/
structure Frame (V : Window ℝ) where
  scale : Scale
  digits : V.Sample → ℕ → ℕ
  decimal : ∀ x i, digits x i < 10
  slot : ℕ → V.Time
  average : ∀ f, V.T.E f = (∑ i ∈ range scale.n, f (slot i)) / scale.n
  new_score : ∀ x i, i ∈ range scale.n →
    V.gate (slot i) x * V.first (slot i) x =
      (∑ p ∈ scale.ps, fresh (digits x) scale.R scale.lag (scale.start+i) p) / scale.ps.card
  old_score : ∀ x i, i ∈ range scale.n →
    V.gate (slot i) x * V.repeatPart (slot i) x =
      (∑ p ∈ scale.ps, old (digits x) scale.R scale.lag (scale.start+i) p) / scale.ps.card

namespace Frame
variable {V : Window ℝ} (F : Frame V)

theorem first_cost (x : V.Sample) :
    V.cost V.first x ≤ F.scale.budget / F.scale.n := by
  unfold Window.cost
  rw [F.average, sum_congr rfl (F.new_score x)]
  exact F.scale.fresh_average (F.digits x)

theorem repeated_cost (x : V.Sample) :
    V.cost V.repeatPart x ≤ F.scale.tailBound := by
  unfold Window.cost
  rw [F.average, sum_congr rfl (F.old_score x)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr F.scale.hn)).mpr
  have h := sum_le_sum (s := range F.scale.n) (fun i _ =>
    F.scale.old_bound (F.digits x) (F.decimal x) (F.scale.start+i))
  rw [sum_const, nsmul_eq_mul, card_range, mul_comm] at h
  exact h
end Frame

/-- Data for a common sequence of windows. The two scale assumptions
are X → ∞ and n/(X log X) → C/2. The latter uses the literal number n of
time slots, e.g. W/2+1. The size hypotheses are purely arithmetic. -/
structure Data (D : Experiments ℝ) where
  frames : ∀ i, Frame (D.atScale i)
  grow : Tendsto (fun i => ((frames i).scale.X : ℝ)) atTop atTop
  mesh : Tendsto (fun i => (frames i).scale.spacing) atTop (𝓝 (D.params.C / 2))
  K : ℕ
  sparse : ∀ᶠ i in atTop, ∃ j, i < j ∧ (frames i).scale.Sparse K j

namespace Data
variable {D : Experiments ℝ} (H : Data D)

theorem first_limit :
    Tendsto (fun i => (H.frames i).scale.budget / (H.frames i).scale.n)
      atTop (𝓝 D.params.cap) := by
  have cap : D.params.cap = 2 * (1 + (0 : ℝ)) / (D.params.C / 2) := by
    rw [eq_div_iff (div_pos D.params.CPos zero_lt_two).ne']
    linarith [D.params.scale]
  have ht : Tendsto (fun i => (1 + Real.log 2) / Real.log (H.frames i).scale.X)
      atTop (𝓝 0) := (Real.tendsto_log_atTop.comp H.grow).const_div_atTop _
  rw [cap]
  simp only [Scale.budget_as_ratio]
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.add ht)).div H.mesh
    (div_pos D.params.CPos zero_lt_two).ne'

include H in
theorem first : D.FirstVisits := by
  intro ε hε
  apply eventually_atTop.mp
  exact (H.first_limit.eventually_lt_const (lt_add_of_pos_right _ hε)).mono
    (fun i hi x => ((H.frames i).first_cost x).trans hi.le)

include H in
theorem repeated : D.Repetitions := by
  intro ε hε
  obtain ⟨a, ha⟩ := exists_nat_gt ((8 * (H.K : ℝ) * H.K) / ε)
  obtain ⟨b, hb⟩ := eventually_atTop.mp H.sparse
  refine ⟨a+b, ?_⟩
  intro i hi x
  obtain ⟨j, hj, sparse⟩ := hb i (by omega)
  have jpos : 0 < j := by omega
  apply ((H.frames i).repeated_cost x).trans
  apply ((H.frames i).scale.sparse_budget sparse jpos).trans
  have lt := ha.trans_le (Nat.cast_le.mpr (show a ≤ j by omega))
  rw [div_le_iff₀ (Nat.cast_pos.mpr jpos), mul_comm ε]
  exact ((div_lt_iff₀ hε).mp lt).le

#print axioms Scale.sparse_budget
#print axioms Frame.first_cost
#print axioms Frame.repeated_cost
#print axioms first_limit
#print axioms first
#print axioms repeated

end Data
end VisitBounds
