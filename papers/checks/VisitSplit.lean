import VisitBounds
import Mathlib.Data.Nat.ModEq

/-!
# The residue event and the gated score on one common sample

The row for each modulus is a permutation of the residue classes. The
permutation converts a block residue to the label of the initial offset
that would hit zero. Its inverse image of the unvisited pool is the
history-dependent set used in Section 7. The final theorem identifies
the gated normalized score in terms of these sets.
-/
open Finset DecimalAudit DecimalVisits SieveConclusion
noncomputable section
namespace VisitBounds
variable (D : ℕ → ℕ) {p : ℕ} (hp : 0 < p) (w : ℕ)

def perm (r : Fin p) : Fin p := ⟨(block D 0 w + 10^w * r.val) % p, Nat.mod_lt _ hp⟩

theorem perm_inj (cop : Nat.Coprime p 10) : Function.Injective (perm D hp w) := by
  intro r s h
  apply Fin.ext
  have step : 10^w * r.val ≡ 10^w * s.val [MOD p] :=
    DecimalAudit.cancel_mod (x := block D 0 w) (congrArg Fin.val h)
  exact (Nat.ModEq.cancel_left_of_coprime (cop.pow_right w) step).eq_of_lt_of_lt r.isLt s.isLt

def candidates : Finset (Fin p) :=
  univ.filter (fun u => perm D hp w u ∈ pool (label D p hp) (w+1))

theorem candidates_card (cop : Nat.Coprime p 10) :
    (candidates D hp w).card = m (label D p hp) w := by
  have inj := perm_inj D hp w cop
  have im : (candidates D hp w).image (perm D hp w) = (pool (label D p hp) (w+1)).toFinset := by
    ext i
    rw [mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_filter.mp hu).2
    · intro hi
      obtain ⟨u, rfl⟩ := Finite.surjective_of_injective inj i
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  rw [← card_image_of_injective _ inj, im, List.toFinset_card_of_nodup (pool_nodup _ _)]
  rfl

def blockResidue (L : ℕ) : Fin p := ⟨block D w L % p, Nat.mod_lt _ hp⟩

theorem hits_pool (lag : ℕ) :
    blockResidue D hp w (lag+1) ∈ candidates D hp w ↔
      label D p hp (w+lag+1) ∈ pool (label D p hp) (w+1) := by
  have eq : perm D hp w (blockResidue D hp w (lag+1)) = label D p hp (w+lag+1) := by
    apply Fin.ext
    change (block D 0 w + 10^w * (block D w (lag+1) % p)) % p = block D 0 (w+lag+1) % p
    rw [Nat.add_assoc w, DecimalAudit.split, Nat.add_mod, Nat.mul_mod_mod,
      ← Nat.add_mod]
  rw [candidates, mem_filter, eq, and_iff_right (mem_univ _)]

/-- A term J_p / ρ_p, with ρ_p given by the density of the candidate set. -/
def score (R lag w p : ℕ) : ℝ :=
  if h : 0 < p then
    let T := candidates D h w
    if R ≤ T.card ∧ blockResidue D h w (lag+1) ∈ T then
      1 / ((T.card : ℝ) / p) else 0
  else 0

theorem split_score (cop : Nat.Coprime p 10) (R lag : ℕ) (pos : 0 < p) :
    fresh D R lag w p + old D R lag w p =
      if 0 < D (w+lag) then score D R lag w p else 0 := by
  let x := label D p pos
  have before : x (w+lag+1) ∈ pool x (w+lag+1) → x (w+lag+1) ∈ pool x (w+1) := by
    intro h
    exact (mem_pool_iff x _ _).mpr
      (fun u hu => (mem_pool_iff x _ _).mp h u (by omega))
  simp only [fresh, old, score, dite_eq_left pos, charge, allowed, decide_eq_true_eq,
    candidates_card D pos w cop, hits_pool, one_div_div, weight]
  unfold x at before
  split_ifs <;> simp_all

namespace Frame
variable {V : Window ℝ} (F : Frame V)

theorem gated_score (s : V.Sample) (i : ℕ) (hi : i ∈ range F.scale.n) :
    V.gate (F.slot i) s * (V.first (F.slot i) s + V.repeatPart (F.slot i) s) =
      (∑ p ∈ F.scale.ps, if 0 < F.digits s (F.scale.start+i+F.scale.lag)
        then score (F.digits s) F.scale.R F.scale.lag (F.scale.start+i) p
        else 0) / F.scale.ps.card := by
  rw [mul_add, F.new_score s i hi, F.old_score s i hi, ← add_div, ← sum_add_distrib]
  exact congrArg (fun z : ℝ => z / F.scale.ps.card)
    (sum_congr rfl (fun p hp' => split_score _ _ (F.scale.cop p hp') _ _ (F.scale.prime p hp').pos))

end Frame

#print axioms candidates_card
#print axioms hits_pool
#print axioms split_score
#print axioms Frame.gated_score
end VisitBounds
