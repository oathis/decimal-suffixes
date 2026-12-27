import SieveRadius
import LogCount

/-! # The root limsup and infinitude

For integer counts a nonzero term has nth root at least one, whereas
eventual vanishing gives limit zero. This interpretation does not
decide which alternative holds for decimal prime suffixes.
-/
open Filter Topology Finset
noncomputable section
namespace DecimalTransfer

theorem root_dichotomy (f : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => Real.log (1+(f n:ℝ))/(n:ℝ)) atTop (𝓝 0)) :
    let r := limsup (fun n : ℕ => (f n:ℝ)^((n:ℝ)⁻¹)) atTop
    r ≤ 1 ∧ ({n | 0 < f n}.Infinite → r = 1) ∧ ({n | 0 < f n}.Finite → r = 0) := by
  let u := fun n : ℕ => (f n:ℝ)^((n:ℝ)⁻¹)
  let v := fun n : ℕ => (1+(f n:ℝ))^((n:ℝ)⁻¹)
  have hv : Tendsto v atTop (𝓝 1) := by
    have he := h.rexp
    rw [Real.exp_zero] at he
    apply he.congr'
    refine Eventually.of_forall fun n => ?_
    rw [show v n = _ from Real.rpow_def_of_pos (by positivity : 0 < 1+(f n:ℝ)) ((n:ℝ)⁻¹)]
    exact congrArg Real.exp (div_eq_mul_inv _ _)
  have le : u ≤ᶠ[atTop] v := Eventually.of_forall fun n =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) (by positivity)
  have nn : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
  have upper : limsup u atTop ≤ 1 :=
    (limsup_le_limsup le nn.isCoboundedUnder_le hv.isBoundedUnder_le).trans_eq hv.limsup_eq
  refine ⟨upper,fun hi => le_antisymm upper ?_,fun hf => ?_⟩
  · apply le_limsup_of_frequently_le _ (hv.isBoundedUnder_le.mono_le le)
    apply frequently_atTop.mpr
    intro a
    obtain ⟨b,hb,hab⟩ := hi.exists_gt a
    exact ⟨b,hab.le,Real.one_le_rpow (Nat.one_le_cast.mpr hb) (by positivity)⟩
  · obtain ⟨a,ha⟩ := hf.bddAbove
    have hz : Tendsto u atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop a] with n hn
      have zero : f n = 0 := Nat.eq_zero_of_not_pos (fun hp => hn.not_ge (ha hp))
      have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le a).trans_lt hn)
      simp only [u, zero, Nat.cast_zero, Real.zero_rpow (inv_ne_zero pos.ne')]
    exact hz.limsup_eq

/-- Testing widths longer than the integer itself repeats the primality
test of the entire integer. Leading zeroes in proper suffixes are allowed. -/
def suffixPrimes : Set ℕ := {x | 0 < x ∧ ∀ j : ℕ, 1 ≤ j → Nat.Prime (x % 10^j)}

theorem width_iff (n : ℕ) : 0 < decimalCount n ↔
    ∃ x ∈ suffixPrimes, 10^(n-1) ≤ x ∧ x < 10^n := by
  classical
  unfold decimalCount
  rw [card_pos]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,lo,tests⟩ := mem_filter.mp hx
    have hi := mem_range.mp h
    have hp : 0 < x := (pow_pos (by decide : 0 < 10) _).trans_le lo
    have hn : 1 ≤ n := by
      cases n with
      | zero => simp only [pow_zero] at hi; omega
      | succ n => exact Nat.succ_pos _
    refine ⟨x,⟨hp,?_⟩,lo,hi⟩
    intro j hj
    rcases le_total j n with hle|hle
    · exact tests _ hj hle
    have htop := tests n hn le_rfl
    rw [Nat.mod_eq_of_lt hi] at htop
    rwa [Nat.mod_eq_of_lt (hi.trans_le (Nat.pow_le_pow_right (by decide) hle))]
  · rintro ⟨x,⟨_,tests⟩,lo,hi⟩
    exact ⟨x,mem_filter.mpr ⟨mem_range.mpr hi,lo,fun j hj _ => tests j hj⟩⟩

theorem infinite_iff : {n | 0 < decimalCount n}.Infinite ↔ suffixPrimes.Infinite := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n,hn,ha⟩ := h.exists_gt (a+1)
    obtain ⟨x,hx,lo,_⟩ := (width_iff n).mp hn
    exact ⟨x,hx,lt_trans (by omega : a < n-1)
      ((Nat.lt_pow_self (by decide : 1 < 10)).trans_le lo)⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x,hx,ha⟩ := h.exists_gt (10^a)
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
    refine ⟨Nat.log 10 x+1,(width_iff _).mpr ⟨x,hx,Nat.pow_log_le_self _ hx.1.ne',hi⟩,?_⟩
    exact lt_of_not_ge (fun hle =>
      ha.not_ge (hi.le.trans (Nat.pow_le_pow_right (by decide) hle)))

theorem decimal_root_dichotomy
    (h : Tendsto (fun n : ℕ => Real.log (1+(decimalCount n:ℝ))/(n:ℝ)) atTop (𝓝 0)) :
    let r := limsup (fun n : ℕ => (decimalCount n:ℝ)^((n:ℝ)⁻¹)) atTop
    r ≤ 1 ∧ (suffixPrimes.Infinite → r = 1) ∧ (suffixPrimes.Finite → r = 0) := by
  obtain ⟨u,hi,hf⟩ := root_dichotomy decimalCount h
  refine ⟨u,fun e => hi (infinite_iff.mpr e),fun e => hf ?_⟩
  exact Set.not_infinite.mp fun a => infinite_iff.mp a e

#print axioms root_dichotomy
#print axioms width_iff
#print axioms infinite_iff
#print axioms decimal_root_dichotomy
end DecimalTransfer
