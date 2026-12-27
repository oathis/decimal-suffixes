import ScaleInputs
import VisitConstruction
import DigitFrequency

/-!
# One finite experiment at each selected width

This file ties the distinct estimates to the same lengths, decimal sample
and sequence of prime sets. It does not construct a stationary process.
The flanking law is supplied by finite probability tables, and the
nonzero-digit frequency uses only centered two-point stationarity and
one Cesàro limit, not independence at different times.
-/
noncomputable section
open SieveConclusion VisitBounds VisitBounds.Dyadic ChosenScales FiniteEntropy
open GapEntropy GapSupply DecimalAudit

namespace SharedWindows

/-- Counts in the gap argument use the very same erased lists as in the
visit calculation. Residues of excluded prefixes have the opposite sign
from the offsets themselves. Only cardinalities enter here. -/
def survivors (d : ℕ → ℕ) (w : ℕ) (p : ℕ) : Finset ℕ :=
  if hp : 0 < p then
    ((DecimalVisits.pool (label d p hp) (w+1)).toFinset.map Fin.valEmbedding)
  else ∅

theorem survivor_count (d : ℕ → ℕ) (w : ℕ) {p : ℕ} (hp : 0 < p) :
    (survivors d w p).card = DecimalVisits.m (label d p hp) w := by
  rw [survivors, dite_eq_left hp, Finset.card_map,
    List.toFinset_card_of_nodup (DecimalVisits.pool_nodup _ _)]
  rfl

theorem survivor_le (d : ℕ → ℕ) (w : ℕ) {p : ℕ} (hp : 0 < p) :
    (survivors d w p).card ≤ p := by
  rw [survivors, dite_eq_left hp, Finset.card_map]
  exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin p))

variable {V : Window ℝ}
def choices (F : Frame V) (w : ℕ) (x : V.Sample) := survivors (F.digits x) w
def width (F : Frame V) := Nat.log 10 F.scale.ps.toList.prod

theorem cutoff (F : Frame V) : 10^width F ≤ F.scale.ps.toList.prod := by
  have pos : 0 < F.scale.ps.toList.prod :=
    List.prod_pos (fun d hd => (F.scale.prime d (Finset.mem_toList.mp hd)).pos)
  exact Nat.pow_log_le_self _ pos.ne'

/-- Word tables on the two sides of a missing word. The left and right
log-count marginals specify stationarity for the two observables used. -/
structure Flanks (P : Process) (F : Frame V) (w : ℕ) where
  whole : Row
  flanks : Row
  single : Row
  joint : UnitMass whole
  witness : Witness whole flanks F.scale.ps.toList (width F)
  left : Projection flanks single
  right : Projection flanks single
  pair : Function.Injective (fun j => (left.f j, right.f j))
  block : -score whole = P.H (2*w+width F)
  marginal : -score single = P.H w
  stationaryL : (∑ j, v flanks j * value (witness.L j) F.scale.ps.toList) =
    V.P.E (fun x => value (choices F w x) F.scale.ps.toList)
  stationaryR : (∑ j, v flanks j * value (witness.R j) F.scale.ps.toList) =
    V.P.E (fun x => value (choices F w x) F.scale.ps.toList)
  event : ∀ x, V.A x = true ↔ P.params.c * F.scale.ps.card ≤
    (heavy F.scale.R (choices F w x) F.scale.ps.toList : ℝ)

variable {P : Process} {F : Frame V} {w : ℕ}

def Flanks.scale (L : Flanks P F w)
    (hR : F.scale.R = ⌊Real.exp (4*P.params.c*Real.log F.scale.X)⌋₊)
    (large : 4*Real.log 10 ≤ F.scale.ps.card * Real.log F.scale.X)
    (info : 2*P.H w - P.H (2*w) ≤
      4*P.params.c * (F.scale.ps.card * Real.log F.scale.X)) :
    GapSupply.Scale V P.params.c where
  X := F.scale.X
  xlarge := by exact_mod_cast (show 2 ≤ F.scale.X from F.scale.hX)
  ps := F.scale.ps.toList
  sep := prime_sep _ (Finset.nodup_toList _) (fun p hp =>
    F.scale.prime p (Finset.mem_toList.mp hp))
  n := width F
  cut := cutoff F
  floor_upper := Nat.lt_pow_succ_log_self (by decide) _
  primes_ge d hd := Nat.cast_le.mpr (F.scale.low d (Finset.mem_toList.mp hd))
  large := by rwa [Finset.length_toList]
  W := w
  H := P.H
  inc := P.increments
  info := by rwa [Finset.length_toList]
  whole := L.whole
  flanks := L.flanks
  single := L.single
  joint := L.joint
  witness := L.witness
  left := L.left
  right := L.right
  pair := L.pair
  block := L.block
  marginal := L.marginal
  m := choices F w
  stationaryL := L.stationaryL
  stationaryR := L.stationaryR
  bounded := by
    intro x d hd
    have mem := Finset.mem_toList.mp hd
    have b := (survivor_le (F.digits x) w (F.scale.prime d mem).pos).trans
      (F.scale.high d mem)
    unfold choices
    exact_mod_cast b
  detect := by
    intro x h
    apply (L.event x).mpr
    rwa [Finset.length_toList, ← hR] at h

/-- These equalities give the exact model used at times W/2 through W.
The slot-to-time map and digit sample also govern both visit charges. -/
structure Windows (P : Process) (f : ℕ → ℕ) where
  window : ℕ → Window ℝ
  k : ℕ
  frame : ∀ i, Frame (window i)
  x : ∀ i, (frame i).scale.X = X P.params.C (f i)
  primes : ∀ i, (frame i).scale.ps = marked P.A (X P.params.C (f i))
  start : ∀ i, (frame i).scale.start = 2^(f i) / 2
  slots : ∀ i, (frame i).scale.n = 2^(f i)/2 + 1
  length : ∀ i, (frame i).scale.lag+1 = blockLength k (frame i).scale.X
  threshold : ∀ i, (frame i).scale.R = Dyadic.threshold P.params.C (4*P.params.c) (f i)
  digit : ∀ i j, j < (frame i).scale.n → ∀ x,
    (window i).nonzero ((frame i).slot j) x = true ↔
    0 < (frame i).digits x ((frame i).scale.start+j+(frame i).scale.lag)
  sides : ∀ i, Flanks P (frame i) (2^(f i))
  g : ℕ → ℝ
  stationary : ∀ i t, t < (frame i).scale.n → ∀ j < t,
    let U := window i
    U.P.E (fun x => (U.gate ((frame i).slot j) x - P.params.d) *
      (U.gate ((frame i).slot t) x - P.params.d)) = g (t-1-j)
  cesaro : Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, g j) / (n : ℝ))
    Filter.atTop (nhds 0)

namespace Windows
variable {f : ℕ → ℕ} (W : Windows P f)

def experiment : Experiments ℝ := ⟨P.params, W.window⟩

def visit (s : P.Suitable f) : Arrangement W.experiment where
  f := f
  strict := s.strict
  late := s.late
  k := W.k
  frames := W.frame
  x := W.x
  slots := W.slots
  length := W.length
  threshold := W.threshold
  dense := by
    intro i
    rw [W.x, W.primes]
    exact s.dense i

def frequency (s : P.Suitable f) : DigitFrequency.Data W.experiment where
  bounded := P.dLe
  length i := (W.frame i).scale.n
  diverges := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [Filter.eventually_ge_atTop (2*m)] with i hi
    rw [W.slots]
    have late := s.late i
    have pow := Nat.lt_two_pow_self (n := f i)
    omega
  time i := (W.frame i).slot
  average := by
    intro i x
    change _ * (W.window i).T.E (fun j => (W.window i).gate j x) = _
    rw [(W.frame i).average, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (W.frame i).scale.hn.ne')]
    rfl
  g := W.g
  stationary := W.stationary
  cesaro := W.cesaro

theorem supply (s : P.Suitable f) : W.experiment.Supply := by
  apply GapSupply.Data.supply
  apply Filter.eventually_atTop.mp
  filter_upwards [P.ready s] with i h
  obtain ⟨large, info⟩ := h
  refine ⟨(W.sides i).scale ?_ ?_ ?_⟩
  · rw [W.threshold, W.x]
    rfl
  · rw [W.primes, W.x]
    exact large
  · rw [W.primes, W.x]
    exact info

theorem impossible (s : P.Suitable f) (bad : W.experiment.BadHistories) : False :=
  W.experiment.incompatible (W.supply s) (W.frequency s).frequency bad
    (W.visit s).repeated (W.visit s).first

#print axioms survivor_count
#print axioms cutoff
#print axioms Flanks.scale
#print axioms visit
#print axioms frequency
#print axioms supply
#print axioms impossible
end Windows
end SharedWindows
