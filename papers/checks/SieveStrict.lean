import SieveRadius
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A strict lower bound at each finite sieve

Digit 9 fixes the vertex 1. For any positive period of 10 modulo the
modulus, a run of that many zeros also returns to 1. The two choices of
first digit are counted separately even if their destinations coincide.
-/

open Finset
open scoped Matrix.Norms.Operator
namespace DecimalTransfer.Sieve
variable (G : Sieve)

theorem coprime_ten : Nat.Coprime 10 G.q := by
  have h : Nat.Coprime (10 * G.inv) G.q := by
    change Nat.gcd (10 * G.inv) G.q = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, G.inverse, Nat.gcd_one_left]
  exact (Nat.coprime_mul_iff_left.mp h).1

theorem exists_period : ∃ r : ℕ, 0 < r ∧ 10^r % G.q = 1 := by
  let f := fun n : ℕ => (⟨10^n % G.q, Nat.mod_lt _ (Nat.zero_lt_of_lt G.large)⟩ : Fin G.q)
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ordered : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨a,b,lt,same⟩ := ordered
  refine ⟨b-a, Nat.sub_pos_of_lt lt, ?_⟩
  have eq : 10^a * 10^(b-a) ≡ 10^a * 1 [MOD G.q] := by
    rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one]
    exact congrArg Fin.val same.symm
  exact Nat.mod_eq_of_modEq
    (Nat.ModEq.cancel_left_of_coprime (G.coprime_ten.symm.pow_right a) eq) G.large

private theorem zeros (n t : ℕ) : G.paths n 1 ≤ G.paths (n+t) (10^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hu : G.unit (10^(t+1)) = true := by
      rw [unit, beq_iff_eq]
      exact G.coprime_ten.pow_left _
    have e : G.next (10^(t+1)) 0 = 10^t % G.q := by
      rw [next, Nat.add_zero, pow_succ, mul_assoc, ← Nat.mul_mod_mod _ (10*G.inv),
        G.inverse, Nat.mul_one]
    rw [← Nat.add_assoc, paths, ite_eq_left hu, total_eq_sum]
    have step := single_le_sum (f := fun d => G.paths (n+t) (G.next (10^(t+1)) d))
      (fun d _ => Nat.zero_le _) (show 0 ∈ range 10 by decide)
    rw [e, paths_mod] at step
    exact ih.trans step

private theorem nines (n t : ℕ) : G.paths n 1 ≤ G.paths (n+t) 1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have hu : G.unit 1 = true := by simp [unit]
    rw [← Nat.add_assoc, paths, ite_eq_left hu]
    change _ ≤ total 9 (fun d => G.paths (n+t) (G.next 1 d)) + G.paths (n+t) (G.next 1 9)
    rw [show G.next 1 9 = 1 from G.inverse]
    exact ih.trans (Nat.le_add_left _ _)

theorem double_paths (n r : ℕ) (hr : 0 < r) (e : 10^r % G.q = 1) :
    2 * G.paths n 1 ≤ G.paths (n+r) 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hu : G.unit 1 = true := by simp [unit]
  have z : G.next 1 0 = 10^r % G.q := by
    rw [next, Nat.add_zero, ← e, Nat.mod_mul_mod, pow_succ, mul_assoc,
      ← Nat.mul_mod_mod _ (10*G.inv), G.inverse, Nat.mul_one]
  rw [Nat.add_succ, paths, ite_eq_left hu, two_mul]
  change _ ≤ total 9 (fun d => G.paths (n+r) (G.next 1 d)) + G.paths (n+r) (G.next 1 9)
  rw [show G.next 1 9 = 1 from G.inverse, total_eq_sum]
  have step := single_le_sum (f := fun d => G.paths (n+r) (G.next 1 d))
    (fun d _ => Nat.zero_le _) (show 0 ∈ range 9 by decide)
  rw [z, paths_mod] at step
  exact Nat.add_le_add ((G.zeros n r).trans step) (G.nines n r)

theorem loop_lower (n r : ℕ) (hr : 0 < r) (e : 10^r % G.q = 1) :
    2^n ≤ G.paths (n*r) 1 := by
  induction n with
  | zero => exact G.paths_one _
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ']
    exact (Nat.mul_le_mul_left _ ih).trans (G.double_paths _ r hr e)

theorem period_lower (r : ℕ) (hr : 0 < r) (e : 10^r % G.q = 1) :
    (2 : ℝ) ^ (1 / (r : ℝ)) ≤ G.growth := by
  have : NeZero G.q := ⟨(Nat.zero_lt_of_lt G.large).ne'⟩
  apply le_csInf G.bases_nonempty
  rintro b ⟨hb,n,hn,h⟩
  apply (pow_le_pow_iff_left₀ (by positivity) hb hr.ne').mp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), Real.rpow_one]
  apply (pow_le_pow_iff_left₀ (by norm_num) (pow_nonneg hb r) hn.ne').mp
  have row := (G.norm_pow_le_iff (n*r) (Nat.mul_pos hn hr) (norm_nonneg _)).mp le_rfl 1
  calc
    (2:ℝ)^n ≤ (G.paths (n*r) 1 : ℝ) := by exact_mod_cast G.loop_lower n r hr e
    _ ≤ ‖G.matrix ^ (n*r)‖ := row
    _ = ‖(G.matrix ^ n)^r‖ := by rw [pow_mul]
    _ ≤ ‖G.matrix ^ n‖ ^ r := norm_pow_le _ _
    _ ≤ (b^n)^r := pow_le_pow_left₀ (norm_nonneg _)
      ((G.norm_pow_le_iff n hn (pow_nonneg hb n)).mpr h) _
    _ = (b^r)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem one_lt_growth : 1 < G.growth := by
  obtain ⟨r,hr,e⟩ := G.exists_period
  exact (Real.one_lt_rpow (by norm_num) (by positivity)).trans_le (G.period_lower r hr e)

theorem one_lt_radius : 1 < (spectralRadius ℂ G.unitMatrix).toReal :=
  G.unit_spectralRadius_eq_growth.symm ▸ G.one_lt_growth

#print axioms period_lower
#print axioms one_lt_growth
#print axioms one_lt_radius
#print axioms exists_period
#print axioms loop_lower
end DecimalTransfer.Sieve
