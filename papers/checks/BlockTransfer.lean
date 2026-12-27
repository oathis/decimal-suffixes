import BadTransfer

/-!
# Product comparison before trimming, Section 7

The alphabet consists of complete finite words. A projection gives their
history, and the others give the succeeding block labels. Marginals are
computed from the true joint masses. The comparison density is the product
of these untrimmed marginals. Its finite normalization is specified. No
independence of the blocks under the true law is used.

A fixed upper bound on the scaled conditional second moment remains an
input. The last theorem constructs BadTransfer.Data, including its
uniform reference-event, information and discard estimates.
-/
noncomputable section
namespace BlockTransfer
open SieveConclusion Finset
open BadTransfer (Times missMass)

variable {k : ℕ}

/-- Marginal probability evaluated at the observation of atom i. -/
def marginal {n : ℕ} {β : Type} [DecidableEq β]
    (p : Fin n → ℝ) (f : Fin n → β) (i : Fin n) : ℝ :=
  ∑ j with f j = f i, p j

theorem below {n : ℕ} {β : Type} [DecidableEq β]
    (p : Fin n → ℝ) (pos : ∀ i, 0 ≤ p i) (f : Fin n → β) (i : Fin n) :
    p i ≤ marginal p f i :=
  single_le_sum (fun j _ => pos j) (mem_filter.mpr ⟨mem_univ i, rfl⟩)

/-- Prefix mass, labels of each complete word and the retention tests.
The history space is finite and the blocks can have different lengths.
The variable z is Z/m on a high history, arbitrary otherwise. -/
structure Words (k : ℕ) where
  count : ℕ
  histories : ℕ
  p : Fin count → ℝ
  p_nn : ∀ i, 0 ≤ p i
  p_one : ∑ i, p i = 1
  history : Fin count → Fin histories
  block : Fin k → Fin count → ℕ
  good : Fin k → ℕ → Bool
  high : Fin histories → Bool
  z : Fin count → ℝ
  miss : Fin count → Bool
  low : ∀ i, miss i = true → high (history i) = true ∧ z i ≤ 1 / 2
  normalized : ∑ i, marginal p history i * ∏ j, marginal p (block j) i = 1

namespace Words
variable (W : Words k)

def q (i : Fin W.count) :=
  marginal W.p W.history i * ∏ j, marginal W.p (W.block j) i

def retained (i : Fin W.count) : Bool :=
  decide (∀ j, W.good j (W.block j i) = true)

theorem q_nn (i : Fin W.count) : 0 ≤ W.q i :=
  mul_nonneg ((W.p_nn i).trans (below W.p W.p_nn _ i))
    (prod_nonneg fun _ _ => (W.p_nn i).trans (below W.p W.p_nn _ i))

theorem supp (i : Fin W.count) (hi : 0 < W.p i) : 0 < W.q i :=
  mul_pos (hi.trans_le (below W.p W.p_nn _ i))
    (prod_pos fun _ _ => hi.trans_le (below W.p W.p_nn _ i))

def table : BadTransfer.Table where
  size := W.count
  p := W.p
  q := W.q
  p_nn := W.p_nn
  q_nn := W.q_nn
  p_one := W.p_one
  q_one := W.normalized
  supp := W.supp
  retained := W.retained
  miss := W.miss

def entropy {β : Type} [DecidableEq β] (f : Fin W.count → β) : ℝ :=
  -∑ i, W.p i * Real.log (marginal W.p f i)

def joint : ℝ := -∑ i, W.p i * Real.log (W.p i)

/-- Exact relative entropy against the untrimmed product law. -/
theorem kl_formula :
    W.table.kl = W.entropy W.history + ∑ j, W.entropy (W.block j) - W.joint := by
  have step (i : Fin W.count) :
      W.p i * Real.log (W.q i) =
      W.p i * Real.log (marginal W.p W.history i) +
      ∑ j, W.p i * Real.log (marginal W.p (W.block j) i) := by
    rcases (W.p_nn i).eq_or_lt with h|h
    · simp only [← h, zero_mul, sum_const_zero, add_zero]
    · have pos (j : Fin k) : 0 < marginal W.p (W.block j) i :=
        h.trans_le (below W.p W.p_nn _ i)
      have hist := h.trans_le (below W.p W.p_nn W.history i)
      rw [q, Real.log_mul hist.ne' (prod_pos fun j _ => pos j).ne',
        Real.log_prod (fun j _ => (pos j).ne'), mul_add, mul_sum]
  change ∑ i, W.p i * (Real.log (W.p i) - Real.log (W.q i)) = _
  simp only [mul_sub, step, sum_sub_distrib, sum_add_distrib, entropy, joint, sum_neg_distrib]
  rw [sum_comm (f := fun i j => W.p i * Real.log (marginal W.p (W.block j) i))]
  ring

def loss (j : Fin k) :=
  ∑ i, if W.good j (W.block j i) then 0 else W.p i

theorem union_bound : W.table.discarded ≤ ∑ j, W.loss j := by
  unfold loss
  rw [sum_comm]
  change ∑ i, (if (!W.retained i) then W.p i else 0) ≤ _
  apply sum_le_sum
  intro i _
  have nn (j : Fin k) (_ : j ∈ univ) : 0 ≤ if W.good j (W.block j i) then 0 else W.p i := by
    split
    · exact le_refl _
    · exact W.p_nn _
  by_cases keep : ∀ j, W.good j (W.block j i) = true
  · simp only [retained, decide_eq_true keep, Bool.not_true, Bool.false_eq_true, ite_false]
    exact sum_nonneg nn
  · obtain ⟨j, hj⟩ := not_forall.mp keep
    have h := single_le_sum nn (mem_univ j)
    rw [ite_eq_right hj] at h
    split
    · exact h
    · exact sum_nonneg nn

def moment (i : Fin W.count) :=
  if W.retained i then W.q i * (W.z i - 1)^2 else 0

/-- A per-history second moment estimate for the retained part. A bound
conditional on retention implies this by dropping the retention factor. -/
def Control (r : ℝ) : Prop :=
  ∀ h, W.high h = true →
    ∑ i with W.history i = h, W.moment i ≤
      r * ∑ i with W.history i = h, W.q i

theorem rare_of_control {r : ℝ} (hr : 0 ≤ r) (hc : W.Control r) :
    W.table.event W.table.q W.table.keptMiss ≤ 4 * r := by
  let charge := fun i => if W.retained i && W.miss i then W.q i else 0
  have one (i : Fin W.count) : charge i ≤ 4 * W.moment i := by
    unfold charge moment
    cases e : W.retained i <;> cases hm : W.miss i <;> simp only [Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true, mul_zero]
    · exact le_refl _
    · exact le_refl _
    · exact mul_nonneg (by norm_num) (mul_nonneg (W.q_nn i) (sq_nonneg _))
    · have low := (W.low i hm).2
      have bound : 1 ≤ 4 * (W.z i - 1)^2 := by
        nlinarith [sq_nonneg (W.z i - 1 / 2)]
      linarith [mul_le_mul_of_nonneg_left bound (W.q_nn i)]
  have each (h : Fin W.histories) :
      ∑ i with W.history i = h, charge i ≤
      4 * r * ∑ i with W.history i = h, W.q i := by
    by_cases high : W.high h = true
    · have hs := sum_le_sum (s := univ.filter (fun i => W.history i = h)) (fun i _ => one i)
      rw [← mul_sum] at hs
      rw [mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_left (hc h high) (by norm_num))
    · have z : ∑ i with W.history i = h, charge i = 0 := by
        apply sum_eq_zero
        intro i hi
        have hm : W.miss i ≠ true := by
          intro m
          exact high ((mem_filter.mp hi).2 ▸ (W.low i m).1)
        simp [charge, hm]
      rw [z]
      exact mul_nonneg (mul_nonneg (by norm_num) hr) (sum_nonneg fun i _ => W.q_nn i)
  have all := sum_le_sum (s := univ) (fun h _ => each h)
  rw [sum_fiberwise, ← mul_sum, sum_fiberwise, show ∑ i, W.q i = 1 from W.normalized, mul_one] at all
  exact all

end Words

/-- Concavity and a lower bound on normalized block entropy imply a
lower bound for every increment, even very far from the origin. -/
theorem increment {F : ℕ → ℝ} {h : ℝ}
    (decreasing : ∀ i, F (i+2) - F (i+1) ≤ F (i+1) - F i)
    (lower : ∀ n : ℕ, (n : ℝ) * h ≤ F n) (m : ℕ) :
    h ≤ F (m+1) - F m := by
  by_contra! bad
  let d := F (m+1) - F m
  have cap (j : ℕ) : F (m+j+1) - F (m+j) ≤ d := by
    induction j with
    | zero => exact le_refl _
    | succ j ih => exact (decreasing (m+j)).trans ih
  have upper (j : ℕ) : F (m+j) ≤ F m + j * d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc m j 1]
      linarith [cap j]
  have gap : 0 < h - d := sub_pos.mpr bad
  obtain ⟨j, hj⟩ := exists_nat_gt ((F m - m * h) / (h - d))
  have boom := (div_lt_iff₀ gap).mp hj
  have low := lower (m+j)
  rw [Nat.cast_add] at low
  linarith [upper j]

theorem after_prefix {F : ℕ → ℝ} {h : ℝ}
    (decreasing : ∀ i, F (i+2) - F (i+1) ≤ F (i+1) - F i)
    (lower : ∀ n : ℕ, (n : ℝ) * h ≤ F n) (m n : ℕ) :
    F m + (n : ℝ) * h ≤ F (m+n) := by
  induction n with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc m j 1]
    linarith [increment decreasing lower (m+j)]

variable {D : Experiments ℝ}

/-- Stationary entropy data and contributions of each of k future blocks.
Here k is the total number of blocks, equal to 4k in the paper's notation.
The untrimmed joint and marginal entropy identities are separate from the
per-history estimate for the retained reference law. -/
structure Source (D : Experiments ℝ) where
  k : ℕ
  positive : 0 < k
  words : ∀ n, Times D n → Words k
  link : ∀ n w, missMass D n w =
    let T := (words n w).table
    T.event T.p T.miss
  X : ℕ → ℝ
  growth : ∀ M : ℝ, Eventually fun n => M ≤ X n
  δ : ℝ
  C : ℝ
  pos : 0 < δ
  nn : 0 ≤ C
  H : ℕ → ℝ
  h : ℝ
  decreasing : ∀ i, H (i+2) - H (i+1) ≤ H (i+1) - H i
  lower : ∀ i : ℕ, (i : ℝ) * h ≤ H i
  rate : ∀ ε : ℝ, 0 < ε → Eventually fun i => H i ≤ (i : ℝ) * (h+ε)
  past : ∀ n, Times D n → ℕ
  len : ℕ → Fin k → ℕ
  long : ∀ M : ℕ, Eventually fun n => ∀ j, M ≤ len n j
  B : ℝ
  bpos : 0 < B
  short : Eventually fun n => (↑(∑ j, len n j) : ℝ) ≤ B * Real.log (X n)
  full : ∀ n w, (words n w).joint = H (past n w + ∑ j, len n j)
  history : ∀ n w, (words n w).entropy (words n w).history = H (past n w)
  marginal : ∀ n w j, (words n w).entropy ((words n w).block j) = H (len n j)
  oneBlock : ArbitrarilySmall fun ε n => ∀ w j, (words n w).loss j ≤ ε

/-- Second-moment route. PairMoments gives a further reduction to the
single and pair bounds for the same underlying source. -/
structure Data (D : Experiments ℝ) extends Source D where
  moment : Eventually fun n => ∀ w,
    (words n w).Control (C * Real.exp (-(δ * Real.log (X n))))

namespace Data
variable (A : Data D)

theorem kl_upper (n : ℕ) (w : Times D n) :
    (A.words n w).table.kl ≤
      ∑ j, (A.H (A.len n j) - (A.len n j : ℝ) * A.h) := by
  have low := after_prefix A.decreasing A.lower (A.past n w) (∑ j, A.len n j)
  rw [Words.kl_formula, A.history, A.full]
  simp only [A.marginal, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum]
  linarith

theorem kl_small :
    ArbitrarilySmall fun ε n => ∀ w, (A.words n w).table.kl ≤ ε * Real.log (A.X n) := by
  intro ε hε
  have d := div_pos hε A.bpos
  obtain ⟨m, hm⟩ := A.rate _ d
  obtain ⟨n₀, hn₀⟩ := A.long m
  obtain ⟨n₁, hn₁⟩ := A.short
  refine ⟨n₀+n₁, ?_⟩
  intro n hn w
  refine (A.kl_upper n w).trans ?_
  have each (j : Fin A.k) :
      A.H (A.len n j) - (A.len n j : ℝ) * A.h ≤ (A.len n j : ℝ) * (ε / A.B) := by
    have h := hm _ (hn₀ n (by omega) j)
    dsimp only at h
    rw [mul_add] at h
    exact sub_le_iff_le_add'.mpr h
  have tot := sum_le_sum (s := univ) (fun j _ => each j)
  rw [← sum_mul, ← Nat.cast_sum] at tot
  refine tot.trans ((mul_le_mul_of_nonneg_right (hn₁ n (by omega)) d.le).trans ?_)
  rw [mul_comm, ← mul_assoc, div_mul_cancel₀ _ A.bpos.ne']

theorem discard_small :
    ArbitrarilySmall fun ε n => ∀ w, (A.words n w).table.discarded ≤ ε := by
  intro ε hε
  have pk : (0 : ℝ) < A.k := Nat.cast_pos.mpr A.positive
  obtain ⟨m, hm⟩ := A.oneBlock _ (div_pos hε pk)
  refine ⟨m, ?_⟩
  intro n hn w
  apply (A.words n w).union_bound.trans
  have tot := sum_le_sum (s := univ) (fun j _ => hm n hn w j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ pk.ne'] at tot
  exact tot

def comparison : BadTransfer.Data D where
  atTime n w := (A.words n w).table
  link := A.link
  X := A.X
  growth := A.growth
  δ := A.δ
  C := 4 * A.C
  pos := A.pos
  nn := mul_nonneg (by norm_num) A.nn
  rare := by
    obtain ⟨m, hm⟩ := A.moment
    refine ⟨m, ?_⟩
    intro n hn w
    dsimp only
    rw [mul_assoc]
    exact (A.words n w).rare_of_control (mul_nonneg A.nn (Real.exp_pos _).le)
      (hm n hn w)
  information := A.kl_small
  trim := A.discard_small

include A in
theorem bad : D.BadHistories := A.comparison.bad

end Data

#print axioms Words.supp
#print axioms Words.kl_formula
#print axioms Words.union_bound
#print axioms Words.rare_of_control
#print axioms increment
#print axioms Data.kl_upper
#print axioms Data.kl_small
#print axioms Data.discard_small
#print axioms Data.bad
end BlockTransfer
