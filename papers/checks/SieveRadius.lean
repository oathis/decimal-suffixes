import SieveMatrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectral radius of the decimal sieve

The operator norm on matrices for the supremum norm on vectors gives the
maximum absolute row sum. Its positive powers therefore recover exactly
the uniform finite block bounds in the definition of growth.
-/

noncomputable section
open Filter Topology Finset
open scoped Matrix.Norms.Operator NNReal
namespace DecimalTransfer.Sieve
variable (G : Sieve)

private theorem norm_pow_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (idx : ι → Fin G.q)
    (hon : ∀ x : Fin G.q, G.unit x.val = true → ∃ i, idx i = x)
    (hs : ∀ n, 0 < n → ∀ x, ∑ y, ‖(A ^ n) x y‖ = (G.paths n (idx x).val : ℝ))
    (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ‖A ^ n‖ ≤ r ↔ ∀ x : ℕ, (G.paths n x : ℝ) ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have row (x : ι) : ((∑ y, ‖(A ^ n) x y‖₊ : ℝ≥0) : ℝ) =
      (G.paths n (idx x).val : ℝ) := by
    simpa only [NNReal.coe_sum, coe_nnNorm] using hs n hn x
  constructor
  · intro h x
    let z : Fin G.q := ⟨x % G.q, Nat.mod_lt _ (Nat.zero_lt_of_lt G.large)⟩
    rw [← G.paths_mod n x]
    change (G.paths n z.val : ℝ) ≤ r
    by_cases hz : G.unit z.val = true
    · obtain ⟨i, hi⟩ := hon z hz
      rw [← hi, ← row]
      exact le_trans (NNReal.coe_le_coe.mpr (le_sup (f := fun i => ∑ y, ‖(A ^ n) i y‖₊)
        (mem_univ i))) h
    · rwa [G.paths_nonunit _ _ hz, Nat.cast_zero]
  · intro h
    change _ ≤ ((⟨r, hr⟩ : ℝ≥0) : ℝ)
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro x _
    apply NNReal.coe_le_coe.mp
    rw [row]
    exact h (idx x).val

theorem norm_pow_le_iff (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ‖G.matrix ^ n‖ ≤ r ↔ ∀ x : ℕ, (G.paths n x : ℝ) ≤ r :=
  G.norm_pow_bound G.matrix id (fun x _ => ⟨x,rfl⟩) G.row_sum n hn hr

theorem unit_norm_pow_le_iff (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    ‖G.unitMatrix ^ n‖ ≤ r ↔ ∀ x : ℕ, (G.paths n x : ℝ) ≤ r :=
  G.norm_pow_bound G.unitMatrix Subtype.val (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    G.unit_row_sum n hn hr

private theorem gelfand_of_norm {A : Type*} [NormedRing A] (K : A)
    (hb : ∀ n : ℕ, 0 < n → ∀ {r : ℝ}, 0 ≤ r →
      (‖K ^ n‖ ≤ r ↔ ∀ x : ℕ, (G.paths n x : ℝ) ≤ r)) :
    gelfandRadius K = G.growth := by
  apply le_antisymm
  · apply le_csInf G.bases_nonempty
    rintro r ⟨hr, n, hn, h⟩
    apply (pow_le_pow_iff_left₀ (gelfandRadius_nonneg _) hr hn.ne').mp
    exact (gelfandRadius_pow_le_norm_pow K hn.ne').trans
      ((hb n hn (pow_nonneg hr _)).mpr h)
  · apply ge_of_tendsto (tendsto_gelfandRadius K)
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply csInf_le G.bases_bounded
    refine ⟨Real.rpow_nonneg (norm_nonneg _) _, n, hn, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    exact (hb n hn (norm_nonneg _)).mp le_rfl

theorem gelfandRadius_eq_growth : gelfandRadius G.matrix = G.growth :=
  G.gelfand_of_norm G.matrix G.norm_pow_le_iff

theorem unit_gelfandRadius_eq_growth : gelfandRadius G.unitMatrix = G.growth :=
  G.gelfand_of_norm G.unitMatrix G.unit_norm_pow_le_iff

theorem spectralRadius_eq_growth : (spectralRadius ℂ G.matrix).toReal = G.growth := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    gelfandRadius_eq_growth]

theorem unit_spectralRadius_eq_growth :
    (spectralRadius ℂ G.unitMatrix).toReal = G.growth := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
    unit_gelfandRadius_eq_growth]

#print axioms spectralRadius_eq_growth
#print axioms unit_spectralRadius_eq_growth
#print axioms unit_gelfandRadius_eq_growth
#print axioms norm_pow_le_iff
#print axioms gelfandRadius_eq_growth
end DecimalTransfer.Sieve
