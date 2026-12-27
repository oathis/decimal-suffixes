import PathProjection
import SieveConclusion
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Real bounds for a nested family of sieves

The growth value below is an infimum defined solely by finite path counts.
No spectral radius identity is used or proved. The last theorem is
conditional on extraction of experiments for this particular family and
on the same five estimates as in SieveConclusion.
-/

open Filter Topology

namespace DecimalTransfer.Sieve

/-- A single positive block length must work for every starting state. -/
def bases (G : Sieve) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ t : ℕ, 0 < t ∧ ∀ x, (G.paths t x : ℝ) ≤ r^t}

noncomputable def growth (G : Sieve) : ℝ := sInf G.bases

theorem ten_mem_bases (G : Sieve) : (10 : ℝ) ∈ G.bases := by
  refine ⟨by exact Nat.cast_ofNat (n := 10) (R := ℝ) ▸ Nat.cast_nonneg 10, 1,
    Nat.zero_lt_one, ?_⟩
  intro x
  have h := (Nat.cast_le (α := ℝ)).mpr (G.paths_trivial 1 x)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem bases_nonempty (G : Sieve) : G.bases.Nonempty := ⟨10, G.ten_mem_bases⟩

theorem bases_bounded (G : Sieve) : BddBelow G.bases :=
  ⟨0, fun _ hr => hr.1⟩

theorem one_le_growth (G : Sieve) : 1 ≤ G.growth := by
  apply le_csInf G.bases_nonempty
  rintro r ⟨hr, t, ht, h⟩
  have lo : (1 : ℝ) ≤ (G.paths t 1 : ℝ) := by
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (G.paths_one t)
  exact le_of_not_gt (fun hlt => (pow_lt_one₀ hr hlt ht.ne').not_ge (lo.trans (h 1)))

theorem growth_le_ten (G : Sieve) : G.growth ≤ 10 :=
  csInf_le G.bases_bounded G.ten_mem_bases

theorem growth_project {G F : Sieve} (divides : G.q ∣ F.q) : F.growth ≤ G.growth := by
  apply le_csInf G.bases_nonempty
  rintro r ⟨hr, t, ht, h⟩
  apply csInf_le F.bases_bounded
  exact ⟨hr, t, ht, fun x => ((Nat.cast_le (α := ℝ)).mpr
    (paths_project divides t x)).trans (h x)⟩

/-- Convert a natural-number block certificate to a real upper bound. -/
theorem growth_of_block {G : Sieve} {a b t : ℕ} (hb : 0 < b)
    (cert : G.Block a b t) : G.growth ≤ (a : ℝ) / (b : ℝ) := by
  apply csInf_le G.bases_bounded
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), t, cert.1, ?_⟩
  intro x
  have h := (Nat.cast_le (α := ℝ)).mpr (G.block_all cert x)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hb) t)).mpr h

variable (G : ℕ → Sieve)

def FamilyTests : Prop :=
  ∀ b : ℕ, 0 < b → ∃ i t, (G i).Block (b+1) b t

/-- A certificate from one member controls the entire later tail. -/
theorem growth_tendsto (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q)
    (tests : FamilyTests G) : Tendsto (fun i => (G i).growth) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun i => ha.trans_le (G i).one_le_growth)
  · intro u hu
    have gap := sub_pos.mpr hu
    obtain ⟨b, hb⟩ := exists_nat_gt (1 / (u - 1))
    have bp : 0 < (b : ℝ) := (one_div_pos.mpr gap).trans hb
    have hbp : 0 < b := Nat.cast_pos.mp bp
    have close : (↑(b+1 : ℕ) : ℝ) / (b : ℝ) < u := by
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self bp.ne', add_comm]
      exact lt_sub_iff_add_lt.mp ((one_div_lt gap bp).mp hb)
    obtain ⟨i, t, cert⟩ := tests b hbp
    exact (eventually_ge_atTop i).mono fun j hj =>
      ((growth_project (nested i j hj)).trans (growth_of_block hbp cert)).trans_lt close

/-- Failure at every positive block length on this particular family,
which is weaker than failure over all possible moduli and inverses. -/
def FamilyBadBase (b : ℕ) : Prop :=
  ∀ i t : ℕ, 0 < t → ∃ x : ℕ, x < (G i).q ∧ (b+1)^t < (G i).paths t x * b^t

open SieveConclusion

/-- Extraction must work under the restricted failure premise. The five
estimates concern the very same experiments produced by this extraction. -/
structure FamilyInputs where
  arises : ℕ → Experiments ℝ → Prop
  extract : ∀ b, 0 < b → FamilyBadBase G b → ∃ D, arises b D
  supply : ∀ b D, arises b D → D.Supply
  frequency : ∀ b D, arises b D → D.Frequency
  bad : ∀ b D, arises b D → D.BadHistories
  repeated : ∀ b D, arises b D → D.Repetitions
  fresh : ∀ b D, arises b D → D.FirstVisits

theorem family_tests (H : FamilyInputs G) : FamilyTests G := by
  intro b hb
  apply Classical.byContradiction
  intro fail
  have bad : FamilyBadBase G b := by
    intro i t ht
    apply Classical.byContradiction
    intro noRow
    exact fail ⟨i, t, ht, fun x hx => Nat.le_of_not_gt (fun ex => noRow ⟨x, hx, ex⟩)⟩
  obtain ⟨D, hD⟩ := H.extract b hb bad
  exact D.incompatible (H.supply b D hD) (H.frequency b D hD) (H.bad b D hD)
    (H.repeated b D hD) (H.fresh b D hD)

theorem growth_from_experiments (nested : ∀ i j, i ≤ j → (G i).q ∣ (G j).q)
    (H : FamilyInputs G) : Tendsto (fun i => (G i).growth) atTop (𝓝 1) :=
  growth_tendsto G nested (family_tests G H)

#print axioms one_le_growth
#print axioms growth_le_ten
#print axioms growth_project
#print axioms growth_of_block
#print axioms growth_tendsto
#print axioms family_tests
#print axioms growth_from_experiments

end DecimalTransfer.Sieve
