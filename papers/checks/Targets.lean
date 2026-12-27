import ScoreHistory
import SampleModes
import FourierRoot

/-! # Fourier targets from active prime histories

For each active modulus, the target is exactly the permuted surviving
set expressed with integer representatives. The normalized Fourier
indicators therefore sum to the actual ungated score, even in the
empty-active-set case.
-/
open Finset VisitBounds SharedWindows FourierHit
noncomputable section
namespace Assembly
set_option maxHeartbeats 1300000

variable (s : Scale) (d : ℕ → ℕ) (w : ℕ)

private def index : Fin (active s d w).card ≃ ↥(active s d w) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

private theorem in_scale (j : Fin (active s d w).card) :
    (index s d w j).val ∈ s.ps := (mem_filter.mp (index s d w j).property).1

private theorem positive (j : Fin (active s d w).card) :
    0 < (index s d w j).val := (s.prime _ (in_scale s d w j)).pos

private def reps (j : Fin (active s d w).card) :=
  (candidates d (positive s d w j) w).map Fin.valEmbedding

private theorem size (j : Fin (active s d w).card) :
    s.R ≤ (reps s d w j).card := by
  have h := (mem_filter.mp (index s d w j).property).2
  rw [survivor_count _ _ (positive s d w j)] at h
  rw [reps,card_map,candidates_card _ _ _ (s.cop _ (in_scale s d w j))]
  exact h

def targets (j : Fin (active s d w).card) : Target :=
  Target.canonical _ (positive s d w j) (reps s d w j)
    (card_pos.mp (s.hR.trans_le (size s d w j))) (by
      intro t ht
      obtain ⟨i,_,rfl⟩ := mem_map.mp ht
      exact i.isLt)

theorem targets_valid : SampleModes.Valid (targets s d w) (s.X:ℝ) where
  large := Nat.one_le_cast.mpr s.hX.le
  prime j := s.prime _ (in_scale s d w j)
  bound j := by
    change ((index s d w j).val:ℝ) ≤ 2*s.X
    exact_mod_cast s.high _ (in_scale s d w j)
  inj := fun _ _ e => (index s d w).injective (Subtype.ext e)
  root _ := rfl

theorem targets_cop (j : Fin (active s d w).card) :
    (targets s d w j).q.Coprime 10 := s.cop _ (in_scale s d w j)

theorem targets_cap (j : Fin (active s d w).card) :
    (targets s d w j).b ≤ 2*(s.X:ℝ)/s.R := by
  unfold Target.b
  refine (div_le_div_of_nonneg_right ((targets_valid s d w).bound j)
    (Nat.cast_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr s.hR)
    (Nat.cast_le.mpr (size s d w j))

private theorem term_hit (u : ℕ) (j : Fin (active s d w).card) :
    term s d w u (index s d w j).val = (targets s d w j).hit u := by
  let p := (index s d w j).val
  have hp : 0 < p := positive s d w j
  have mem : u % p ∈ reps s d w j ↔
      (⟨u%p,Nat.mod_lt _ hp⟩ : Fin p) ∈ candidates d hp w := by
    rw [reps,mem_map]
    constructor
    · rintro ⟨x,hx,he⟩
      exact (show x = (⟨u%p,Nat.mod_lt _ hp⟩ : Fin p) from Fin.ext he) ▸ hx
    · exact fun h => ⟨_,h,rfl⟩
  have large : s.R ≤ (survivors d w p).card := (mem_filter.mp (index s d w j).property).2
  change term s d w u p =
    if decide (u % p ∈ reps s d w j) then (p:ℝ) / (reps s d w j).card else 0
  simp only [term,dite_eq_left hp,large,true_and,decide_eq_true_eq,mem]
  rw [reps,card_map]

theorem targets_total (u : ℕ) :
    total s d w u = ∑ j, (targets s d w j).hit u := by
  calc
    _ = ∑ p ∈ active s d w, term s d w u p := by
      apply Eq.symm
      apply sum_subset (filter_subset _ _)
      intro p hp h
      have lo : ¬ s.R ≤ (survivors d w p).card := fun ht => h (mem_filter.mpr ⟨hp,ht⟩)
      simp only [term, dite_eq_left (s.prime _ hp).pos, lo, false_and, ite_false]
    _ = ∑ p : ↥(active s d w), term s d w u p.val :=
      (sum_coe_sort _ (term s d w u)).symm
    _ = ∑ j, term s d w u (index s d w j).val :=
      ((index s d w).sum_comp (fun p => term s d w u p.val)).symm
    _ = _ := sum_congr rfl (fun j _ => term_hit s d w u j)

#print axioms targets
#print axioms targets_valid
#print axioms targets_cop
#print axioms targets_cap
#print axioms targets_total
end Assembly
