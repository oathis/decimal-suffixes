import HeavyCells
import WordSmoothing

open CircleDigits CircleArrays CircleRefinement CircleJoinings MeasureTheory
open Finset PrefixTree Filter Real Smoothing
open scoped Topology
noncomputable section
namespace HeavyCells
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

/-! Integer smoothing at one number of copies propagates to every larger number.
Consequently every strictly smaller exponent has vanishing heavy-cell mass. -/

variable {a : ℕ} (ha : 2 ≤ a) {s v t : ℝ} {m k : ℕ}

theorem next_sum {n : ℕ} (P : WordLaw a n) (u : ℝ)
    (h : ∀ j, P.sumProb ha s v k j ≤ u) (j : ℕ) :
    P.sumProb ha s v (k+1) j ≤ u := by
  let p := (P.tree ha).trim (P.safe ha s v)
  have total : ∑ x, p x = 1 := (P.tree ha).trim_total _ (P.mass_pos ha)
  have nn : ∀ x, 0 ≤ p x := (P.tree ha).trim_nn _
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin (a^n))
  have plus (x : Fin (a^n)) (w : Fin k → Fin (a^n)) :
      (∑ i, (e (x,w) i).val) = x.val + ∑ i, (w i).val := by
    rw [Fin.sum_univ_succ]
    rfl
  have mul (x : Fin (a^n)) (w : Fin k → Fin (a^n)) :
      (∏ i, p (e (x,w) i)) = p x * ∏ i, p (w i) := by
    rw [Fin.prod_univ_succ]
    rfl
  change (∑ w : Fin (k+1) → Fin (a^n) with (∑ i, (w i).val) = j,
    ∏ i, p (w i)) ≤ u
  rw [sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine le_trans ?_ (show (∑ x, p x * u) ≤ u by rw [← sum_mul, total, one_mul])
  apply sum_le_sum
  intro x _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h (j - x.val)) (nn x))
  change _ ≤ p x * (∑ w : Fin k → Fin (a^n) with (∑ i, (w i).val) = j - x.val, ∏ i, p (w i))
  rw [sum_filter, mul_sum]
  apply sum_le_sum
  intro w _
  rw [plus, mul]
  split
  next hw =>
    rw [ite_eq_left (show (∑ i, (w i).val) = j - x.val by omega)]
  next =>
    apply mul_nonneg (nn x)
    split
    · exact prod_nonneg fun _ _ => nn _
    · exact le_rfl

variable (P : ∀ n, WordLaw a n)

theorem more_copies (h : Smooth ha P s v k) (hm : k ≤ m) :
    Smooth ha P s v m := by
  refine ⟨h.positive.trans_le hm, h.limit, ?_⟩
  filter_upwards [h.bound] with n hn
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ i _ ih => exact next_sum ha (P n) _ ih

def threshold (a : ℕ) (s : ℝ) (n : ℕ) := exp (-(s * ((n:ℝ)*log a)))

def atomMass (σ : Measure Point) (n : ℕ) (x : Point) :=
  σ.real {z | cell ha n z = cell ha n x}

def event (σ : Measure Point) (t : ℝ) (n : ℕ) :=
  {x | threshold a t n ≤ atomMass ha σ n x}

include ha in
theorem log_positive : 0 < log (a:ℝ) :=
  log_pos (by exact_mod_cast (show 1 < a by omega))

include ha in
theorem threshold_ratio (ht : t < s) :
    Tendsto (fun n => threshold a s n / threshold a t n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (s-t)*((n:ℝ)*log a)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (log_positive ha)).const_mul_atTop
      (sub_pos.mpr ht)
  have e := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  apply e.congr'
  apply Eventually.of_forall
  intro n
  change exp (-((s-t)*((n:ℝ)*log a))) = _
  simp only [threshold, ← exp_sub]
  congr 1
  ring

variable (ν : Measure Point) [IsProbabilityMeasure ν] (η : Measure Inputs)
  [IsProbabilityMeasure η] (prod : ProductLaw ν η)
  (hp : ∀ n x, (P n).p x = ν.real {z | cell ha n z = x})

include prod hp in
theorem vanish (h : Smooth ha P s v (m+1)) (ht : t < s) :
    Tendsto (fun n => (η.map (sumAt m)).real (event ha (η.map (sumAt m)) t n))
      atTop (𝓝 0) := by
  let K : ℝ := ↑(m+1 : ℕ)
  have r := ((tendsto_const_nhds (x := (1:ℝ))).sub h.limit).const_mul K
  have q := (threshold_ratio ha ht).const_mul (K^2)
  have lim := r.add q
  rw [sub_self, mul_zero, mul_zero, add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
  filter_upwards [h.untrimmed ha P] with n hn
  have e := bound ha ν η prod m n ((P n).tree ha) (hp n) ((P n).safe ha s v)
    (threshold a s n) (threshold a t n) (exp_pos _) (exp_pos _) hn
  rw [mul_div_assoc] at e
  exact e

section General
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem no_eventual (F : ℕ → Set Ω) (h : Tendsto (fun n => μ.real (F n)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ¬ ∀ᶠ n in atTop, x ∈ F n := by
  have hn : ∀ N : ℕ, ∀ᵐ x ∂μ, ¬ ∀ n ≥ N, x ∈ F n := by
    intro N
    rw [ae_iff]
    let S := {x | ¬ ¬ ∀ n ≥ N, x ∈ F n}
    change μ S = 0
    by_contra bad
    have pos : 0 < μ.real S := ENNReal.toReal_pos bad (measure_ne_top _ _)
    apply pos.not_ge
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (fun x hx => not_not.mp (show ¬ ¬ ∀ j ≥ N, x ∈ F j from hx) n hn))
  exact (ae_all_iff.mpr hn).mono fun _ hx hbad =>
    let ⟨N,hN⟩ := eventually_atTop.mp hbad
    hx N hN

end General

def information (σ : Measure Point) (x : Point) (n : ℕ) :=
  -log (atomMass ha σ n x) / ((n : ℝ)*log a)

section Information
variable (σ : Measure Point) [IsProbabilityMeasure σ]

theorem atom_pos : ∀ᵐ x ∂σ, ∀ n : ℕ, 0 < atomMass ha σ n x := by
  have h : ∀ n : ℕ, ∀ y : Word a n, ∀ᵐ x ∂σ,
      cell ha n x = y → 0 < σ.real {z | cell ha n z = y} := by
    intro n y
    by_cases hy : σ {z | cell ha n z = y} = 0
    · rw [ae_iff]
      exact measure_mono_null (fun x hx => by
        change cell ha n x = y
        by_contra e
        exact hx (fun he => (e he).elim)) hy
    · exact Eventually.of_forall fun _ _ => ENNReal.toReal_pos hy (measure_ne_top _ _)
  exact ae_all_iff.mpr (fun n => (ae_all_iff.mpr (h n)).mono fun x hx => hx _ rfl)

theorem information_floor (h : Tendsto (fun n => σ.real (event ha σ t n)) atTop (𝓝 0))
    (f : Point → ℝ) (lim : ∀ᵐ x ∂σ, Tendsto (information ha σ x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂σ, t ≤ f x := by
  filter_upwards [atom_pos ha σ, no_eventual σ _ h, lim] with x hx hn hl
  by_contra! bad
  apply hn
  filter_upwards [hl.eventually (gt_mem_nhds bad), eventually_gt_atTop 0] with n hlt hp
  have pos := mul_pos (Nat.cast_pos.mpr hp : (0:ℝ) < n) (log_positive ha)
  have l : -log (atomMass ha σ n x) < t * ((n:ℝ)*log a) := (div_lt_iff₀ pos).mp hlt
  exact (exp_le_exp.mpr (show -(t * ((n:ℝ)*log a)) ≤ log (atomMass ha σ n x) by linarith)).trans_eq
    (exp_log (hx n))

end Information

#print axioms next_sum
#print axioms more_copies
#print axioms vanish
#print axioms no_eventual
#print axioms information_floor
end HeavyCells
