import FiniteSample
import DigitClopen
import VisitSplit

/-! The ungated score and the set of primes with many surviving offsets.
The threshold event decreases as the history grows. -/
open MeasureTheory Filter Finset DigitReversal ActualDigits
open SieveConclusion VisitBounds ChosenScales SharedWindows
open scoped Topology
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

open DecimalAudit DecimalVisits GapSupply

variable (s : Scale) (d : ℕ → ℕ) (w : ℕ)

def active : Finset ℕ := s.ps.filter (fun p => s.R ≤ (survivors d w p).card)

theorem active_card :
    (active s d w).card = heavy s.R (survivors d w) s.ps.toList := by
  unfold heavy active
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (Finset.nodup_toList _))]
  congr 1
  ext p
  simp

def abundant (c : ℝ) := decide (c * s.ps.card ≤ ((active s d w).card:ℝ))

theorem abundant_iff (c : ℝ) :
    abundant s d w c = true ↔ c * s.ps.card ≤ (heavy s.R (survivors d w) s.ps.toList : ℝ) := by
  rw [abundant, active_card, decide_eq_true_iff]

theorem nested {a b : ℕ} (h : a ≤ b) (c : ℝ) :
    abundant s d b c = true → abundant s d a c = true := by
  simp only [abundant,decide_eq_true_eq]
  intro y
  refine y.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨mem,large⟩ := mem_filter.mp hp
  have pos := (s.prime p mem).pos
  refine mem_filter.mpr ⟨mem,large.trans ?_⟩
  rw [survivor_count _ _ pos, survivor_count _ _ pos]
  exact m_antitone _ h

def term (u p : ℕ) : ℝ :=
  if hp : 0 < p then
    let C := candidates d hp w
    if s.R ≤ (survivors d w p).card ∧ (⟨u%p,Nat.mod_lt _ hp⟩ : Fin p) ∈ C then
      (p:ℝ) / C.card else 0
  else 0

def total (u : ℕ) := ∑ p ∈ s.ps, term s d w u p

theorem total_nn (u : ℕ) : 0 ≤ total s d w u := by
  apply sum_nonneg
  intro i _
  unfold term
  dsimp only
  split_ifs <;> positivity

theorem total_score :
    total s d w (block d w (s.lag+1)) = ∑ p ∈ s.ps, score d s.R s.lag w p := by
  apply sum_congr rfl
  intro p hp
  have pos := (s.prime p hp).pos
  simp only [term,score,dite_eq_left pos,blockResidue,
    survivor_count d w pos,candidates_card d pos w (s.cop p hp),one_div_div]

variable {d w} {e : ℕ → ℕ}

theorem active_eq (h : ∀ i < w, d i = e i) : active s d w = active s e w := by
  unfold active
  simp_rw [PathSource.agree h]

theorem candidate_eq (h : ∀ i < w, d i = e i) {p : ℕ} (hp : 0 < p) :
    candidates d hp w = candidates e hp w := by
  have blk (j : ℕ) (hj : j ≤ w) : block d 0 j = block e 0 j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [block,block,ih (by omega),Nat.zero_add,h j (by omega)]
  have pe : perm d hp w = perm e hp w := by
    funext r
    simp only [perm,blk w le_rfl]
  have po : pool (label d p hp) (w+1) = pool (label e p hp) (w+1) := by
    suffices ∀ n ≤ w+1, pool (label d p hp) n = pool (label e p hp) n from this _ le_rfl
    intro n hn
    induction n with
    | zero => rfl
    | succ j ih =>
      rw [pool,pool,ih (by omega)]
      have l : label d p hp j = label e p hp j :=
        Fin.ext (congrArg (· % p) (blk j (by omega)))
      rw [l]
  simp only [candidates,pe,po]

theorem total_eq (h : ∀ i < w, d i = e i) (u : ℕ) : total s d w u = total s e w u := by
  apply sum_congr rfl
  intro p hp
  have pos := (s.prime p hp).pos
  simp only [term,dite_eq_left pos,PathSource.agree h, candidate_eq h pos]

#print axioms active_card
#print axioms nested
#print axioms total_nn
#print axioms total_score
#print axioms candidate_eq
#print axioms total_eq
end Assembly
