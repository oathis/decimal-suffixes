import GapWords
import PositiveTable

/-! # Joint, flank, and single-block distributions on their positive supports

Only the whole-word representatives require admissibility. The flank
representatives need not match the omitted digits. Both log-count
expectations reduce to the same one-block integral by stationarity.
-/
open MeasureTheory DigitReversal Finset Filter ActualDigits
open DecimalSmoothing (ten)
open FiniteEntropy SharedWindows GapEntropy PositiveTable
noncomputable section
namespace GapDigits
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

theorem onto {p q : Row} (P : Projection p q) (pos : ∀ j, 0 < v q j) :
    Function.Surjective P.f := by
  intro j
  by_contra h
  have e : univ.filter (fun i => P.f i = j) = ∅ :=
    eq_empty_of_forall_notMem (fun i hi => h ⟨i,(mem_filter.mp hi).2⟩)
  have hp := P.push j
  rw [e, sum_empty] at hp
  exact (pos j).ne hp

variable {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
  (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10)

theorem cost_integral {w : ℕ} {q : Row} (B : Table κ (U T D w)) (ps : List ℕ)
    (P : Projection q B.probs) (c : Idx q → ℝ) (x : Idx q → Θ)
    (lab : ∀ j, U T D w (x j) = B.label (P.f j))
    (cost : ∀ j, c j = value (survivors (path T D (x j)) w) ps) :
    (∑ j, v q j * c j) = ∫ θ, value (survivors (path T D θ) w) ps ∂κ := by
  obtain ⟨r,hr⟩ := cost_factor T D w ps
  have he : (fun θ => value (survivors (path T D θ) w) ps) = fun θ => r (U T D w θ) :=
    funext hr
  rw [he, ← B.expect r, ← P.integrate (fun i => r (B.label i))]
  apply sum_congr rfl
  intro j _
  rw [cost, hr, lab]

variable (hD : Measurable D) (he : Ergodic T κ)
  (M : Marking) (adm : Admissible κ T D M)

/-- All finite distributions and projections needed in the entropy
argument, without any window experiment or scale parameters. -/
structure Tables (w n : ℕ) (ps : List ℕ) where
  whole : Table κ (U T D (2*w+n))
  flanks : Table κ (pairWord T D w n)
  single : Table κ (U T D w)
  code : Data whole.probs flanks.probs ps w n
  L : Projection flanks.probs single.probs
  R : Projection flanks.probs single.probs
  pair : Function.Injective (fun j => (L.f j, R.f j))
  statL : (∑ j, v flanks.probs j * value (code.mkWitness.L j) ps) =
    ∫ θ, value (survivors (path T D θ) w) ps ∂κ
  statR : (∑ j, v flanks.probs j * value (code.mkWitness.R j) ps) =
    ∫ θ, value (survivors (path T D θ) w) ps ∂κ

include hD he adm in
theorem tables_exist (w n : ℕ) (ps : List ℕ) (marked : ∀ d ∈ ps, M.A d = true) :
    Nonempty (Tables κ T D w n ps) := by
  let A := PositiveTable.enumerate κ (U_measurable T D ten hD (2*w+n))
  let B := PositiveTable.enumerate κ (pair_meas T D hD w n)
  let C := PositiveTable.enumerate κ (U_measurable T D ten hD w)
  obtain ⟨d,hd⟩ := pair_factor T D w n
  obtain ⟨π,hπ⟩ := A.projects B d (Eventually.of_forall hd)
  obtain ⟨L,hL⟩ := B.projects C Prod.fst (Eventually.of_forall (fun _ => rfl))
  obtain ⟨R,hR⟩ := B.projects_shift C Prod.snd (he.toMeasurePreserving.iterate (w+n))
    (Eventually.of_forall (fun _ => rfl))
  choose a ha using A.witness adm
  choose b hb using B.witness (Eventually.of_forall (fun _ => True.intro))
  have ha' (i) : U T D (2*w+n) (a i) = A.label i := (ha i).1
  have hb' (j) : pairWord T D w n (b j) = B.label j := (hb j).1
  have eq (i) : pairWord T D w n (a i) = pairWord T D w n (b (π.f i)) := by
    rw [hb', hπ, hd, ha']
  have inj : Function.Injective (fun i => U T D (2*w+n) (a i)) := by
    intro i j e
    exact A.injective ((ha' i).symm.trans (e.trans (ha' j)))
  have ok (i) (p) (hp : p ∈ ps) : (survivors (path T D (a i)) (2*w+n) p).Nonempty := by
    unfold path
    simpa only [Nat.zero_add] using (ha i).2 0 (2*w+n) p (marked p hp)
  let K := ofPath T D π (onto π B.pos) a b (fun p hp => M.prime p (marked p hp)) eq inj ok
  refine ⟨⟨A,B,C,K,L,R,?_,?_,?_⟩⟩
  · intro j k e
    have l : L.f j = L.f k := congrArg Prod.fst e
    have r : R.f j = R.f k := congrArg Prod.snd e
    apply B.injective
    exact Prod.ext (by rw [← hL, ← hL, l]) (by rw [← hR, ← hR, r])
  · refine cost_integral κ T D C ps L _ b ?_ K.costL
    intro j
    rw [hL, ← hb']
    rfl
  · refine cost_integral κ T D C ps R _ (fun j => (T^[w+n]) (b j)) ?_ ?_
    · intro j
      rw [hR, ← hb']
      rfl
    · intro j
      rw [K.costR, ← path_after]
      rfl

#print axioms cost_integral
#print axioms tables_exist
end GapDigits
