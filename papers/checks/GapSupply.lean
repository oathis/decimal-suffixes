import GapEntropy

/-!
# From the missing-word entropy to the supply of surviving offsets

The argument proves the inequalities (2) and (3) of the decimal paper.
The log of the survivor count is integrated against the finite law on
the same window that is used for the later charge comparison.
-/
open FiniteEntropy DecimalAudit SieveConclusion GapEntropy
noncomputable section
namespace GapSupply

def heavy (r : ℕ) (L : Choices) (ps : List ℕ) :=
  (ps.filter (fun d => decide (r ≤ (L d).card))).length

theorem many_or_small {r : ℕ} {X c : ℝ} (hx : 2 ≤ X) (hc : 0 < c)
    (hr : Real.log r ≤ 4 * c * Real.log X) (L : Choices) (ps : List ℕ)
    (size : ∀ d ∈ ps, ((L d).card : ℝ) ≤ 2 * X) :
    value L ps ≤ ps.length * (4 * c * Real.log X) + heavy r L ps * (2 * Real.log X) := by
  have lx := Real.log_nonneg (show 1 ≤ X by linarith)
  have pos : 0 ≤ 4*c*Real.log X := mul_nonneg (by linarith) lx
  induction ps with
  | nil => simp [value, heavy]
  | cons d ds ih =>
    have tail := ih (fun x hm => size x (List.mem_cons_of_mem _ hm))
    have large : Real.log (L d).card ≤ 2 * Real.log X := by
      by_cases z : (L d).card = 0
      · rw [z, Nat.cast_zero, Real.log_zero]
        linarith
      have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))
        (size d (by simp))
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hx]
    rw [value, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases b : r ≤ (L d).card
    · have eq : heavy r L (d::ds) = heavy r L ds + 1 := by simp [heavy, b]
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith
    · have eq : heavy r L (d::ds) = heavy r L ds := by simp [heavy, b]
      rw [eq]
      have small : Real.log (L d).card ≤ 4 * c * Real.log X := by
        by_cases z : (L d).card = 0
        · simpa [z] using pos
        exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z))
          (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge b)))).trans hr
      linarith

theorem force_event (V : Window ℝ) (ps : List ℕ) (L : V.Sample → Choices)
    {X c : ℝ} {r : ℕ} (hx : 2 ≤ X) (hc : 0 < c) (cnt : 0 < ps.length)
    (hr : Real.log r ≤ 4 * c * Real.log X)
    (size : ∀ x, ∀ d ∈ ps, ((L x d).card : ℝ) ≤ 2 * X)
    (detect : ∀ x, c * ps.length ≤ (heavy r (L x) ps : ℝ) → V.A x = true)
    (low : 10*c*(ps.length * Real.log X) ≤ V.P.E (fun x => value (L x) ps)) :
    c ≤ V.P.E V.ind := by
  let U := (ps.length : ℝ) * Real.log X
  have up : 0 < U := mul_pos (Nat.cast_pos.mpr cnt) (Real.log_pos (by linarith))
  have per (x : V.Sample) : value (L x) ps ≤ 6*c*U + (2*U)*V.ind x := by
    have ck : (heavy r (L x) ps : ℝ) ≤ c * ps.length + (ps.length : ℝ)*V.ind x := by
      have hn : (heavy r (L x) ps : ℝ) ≤ ps.length :=
        Nat.cast_le.mpr (List.length_filter_le _ _)
      have hp := mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) ps.length)
      unfold Window.ind
      split
      · linarith
      · rename_i h
        have sm := lt_of_not_ge (fun h' => h (detect x h'))
        linarith
    have step := mul_le_mul_of_nonneg_right ck
      (show 0 ≤ 2*Real.log X from mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    unfold U
    linarith [many_or_small hx hc hr (L x) ps (size x)]
  have h := low.trans (V.P.mono per)
  rw [Law.add, Law.constant, Law.scale] at h
  apply le_of_mul_le_mul_right _ up
  change 10*c*U ≤ _ at h
  linarith [mul_pos hc up]

/-- The information bound is needed only at the selected width.
The window length n is characterized by its two integer powers of ten.
The entropy assumptions here specify marginals and a lower bound on
single-step increments. The flanks need not be independent. -/
structure Scale (V : Window ℝ) (c : ℝ) where
  X : ℝ
  xlarge : 2 ≤ X
  ps : List ℕ
  sep : separate ps
  n : ℕ
  cut : 10^n ≤ ps.prod
  floor_upper : ps.prod < 10^(n+1)
  primes_ge : ∀ d ∈ ps, X ≤ d
  large : 4 * Real.log 10 ≤ ps.length * Real.log X
  W : ℕ
  H : ℕ → ℝ
  inc : ∀ i, H i + 32*c*Real.log 10 ≤ H (i+1)
  info : 2*H W - H (2*W) ≤ 4*c*(ps.length * Real.log X)
  whole : Row
  flanks : Row
  single : Row
  joint : UnitMass whole
  witness : Witness whole flanks ps n
  left : Projection flanks single
  right : Projection flanks single
  pair : Function.Injective (fun j => (left.f j, right.f j))
  block : -score whole = H (2*W+n)
  marginal : -score single = H W
  m : V.Sample → Choices
  stationaryL : (∑ j, v flanks j * value (witness.L j) ps) = V.P.E (fun x => value (m x) ps)
  stationaryR : (∑ j, v flanks j * value (witness.R j) ps) = V.P.E (fun x => value (m x) ps)
  bounded : ∀ x, ∀ d ∈ ps, ((m x d).card : ℝ) ≤ 2 * X
  detect : ∀ x, c * ps.length ≤ (heavy ⌊Real.exp (4*c*Real.log X)⌋₊ (m x) ps : ℝ) →
    V.A x = true

variable {V : Window ℝ} {c : ℝ} (S : Scale V c)

theorem Scale.inequality_two :
    (S.n : ℝ) * (32*c*Real.log 10) - (2*S.H S.W - S.H (2*S.W)) ≤
      2 * V.P.E (fun x => value (S.m x) S.ps) := by
  have h := S.witness.entropy S.joint S.sep S.cut
  rw [S.stationaryL, S.stationaryR] at h
  have sub := pair_score S.left S.right (S.witness.forget.unit S.joint) S.pair
  have grow (k : ℕ) : S.H (2*S.W) + (k : ℝ)*(32*c*Real.log 10) ≤ S.H (2*S.W+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.add_succ]
      linarith [S.inc (2*S.W+k)]
  linarith [grow S.n, S.block, S.marginal]

theorem prod_log {ps : List ℕ} {X : ℝ} (hx : 2 ≤ X)
    (hd : ∀ d ∈ ps, X ≤ d) : 0 < (ps.prod : ℝ) ∧
      ps.length * Real.log X ≤ Real.log ps.prod := by
  induction ps with
  | nil => simp
  | cons d ds ih =>
    have h := hd d (by simp)
    have a : 0 < X := by linarith
    have b := a.trans_le h
    obtain ⟨pos, low⟩ := ih (fun e he => hd e (by simp [he]))
    rw [List.prod_cons, Nat.cast_mul, List.length_cons, Nat.cast_succ,
      Real.log_mul b.ne' pos.ne']
    exact ⟨mul_pos b pos, by linarith [Real.log_le_log a h]⟩

include S in
theorem Scale.supply (hc : 0 < c) : c ≤ V.P.E V.ind := by
  have t : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have cnt : 0 < S.ps.length := by
    by_contra! h
    have z : S.ps.length = 0 := by omega
    have l := S.large
    rw [z, Nat.cast_zero, zero_mul] at l
    linarith
  let z := 4*c*Real.log S.X
  have zp : 0 ≤ z := mul_nonneg (by linarith)
    (Real.log_nonneg (show 1 ≤ S.X by linarith [S.xlarge]))
  have hr : Real.log ↑⌊Real.exp z⌋₊ ≤ z := by
    by_cases h : ⌊Real.exp z⌋₊ = 0
    · simpa [h] using zp
    have k := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      (Nat.floor_le (Real.exp_pos z).le)
    rwa [Real.log_exp] at k
  apply force_event V S.ps S.m S.xlarge hc cnt hr S.bounded S.detect
  obtain ⟨pos, lower⟩ := prod_log S.xlarge S.primes_ge
  have up : (S.ps.prod : ℝ) ≤ (10:ℝ)^(S.n+1) := by exact_mod_cast S.floor_upper.le
  have a := lower.trans (Real.log_le_log pos up)
  rw [Real.log_pow, Nat.cast_succ] at a
  have b : 3 * (S.ps.length * Real.log S.X) ≤ 4 * ((S.n : ℝ) * Real.log 10) := by
    linarith [S.large]
  linarith [mul_le_mul_of_nonneg_left b hc.le, S.info, S.inequality_two]

def Data (D : Experiments ℝ) : Prop :=
  Eventually fun i => Nonempty (Scale (D.atScale i) D.params.c)

theorem Data.supply {D : Experiments ℝ} (H : Data D) : D.Supply := by
  obtain ⟨k, h⟩ := H
  refine ⟨k, fun i hi => ?_⟩
  obtain ⟨S⟩ := h i hi
  exact S.supply D.params.cPos

#print axioms many_or_small
#print axioms force_event
#print axioms Scale.inequality_two
#print axioms Scale.supply
#print axioms Data.supply
end GapSupply
