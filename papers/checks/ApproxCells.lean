import CircleProjection
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real

/-!
# Prediction from initial digits

Compact subsets of the finitely many fibers are separated at all
sufficiently fine scales. The classifier can be arbitrary on cells
missing every compact core. The measure may have atoms at any endpoint.
-/

open MeasureTheory CircleDigits CircleRefinement Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Generator
variable {a b : ℕ}

private theorem regular (ν : Measure Point) [IsProbabilityMeasure ν] :
    Measure.InnerRegularCompactLTTop ν := by
  have hs : IsLocallyClosed Point :=
    (isClosed_Ici (a := (0 : ℝ))).isLocallyClosed.inter
      (isOpen_Iio (a := (1 : ℝ))).isLocallyClosed
  have : LocallyCompactSpace Point := hs.locallyCompactSpace
  have : SigmaCompactSpace Point := sigmaCompactSpace_of_locallyCompact_secondCountable
  infer_instance

private theorem cell_close (ha : 2 ≤ a) {m : ℕ} {x y : Point}
    (e : cell ha m x = cell ha m y) : dist x y < 1 / (a : ℝ)^m := by
  have p : 0 < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := congrArg Fin.val e
  rw [cell_floor,cell_floor,Nat.cast_pow] at h
  have xy := Nat.lt_floor_add_one ((a : ℝ)^m * x.val)
  have yx := Nat.lt_floor_add_one ((a : ℝ)^m * y.val)
  rw [h] at xy
  rw [← h] at yx
  rw [Subtype.dist_eq, Real.dist_eq, lt_div_iff₀ (pow_pos p _), mul_comm, ← abs_of_pos
    (pow_pos p m), ← abs_mul, abs_lt]
  constructor
  · linarith [Nat.floor_le (mul_nonneg (pow_pos p m).le x.property.1)]
  · linarith [Nat.floor_le (mul_nonneg (pow_pos p m).le y.property.1)]

private theorem separate (ha : 2 ≤ a) {K L : Set Point} (hk : IsCompact K)
    (hl : IsCompact L) (dis : Disjoint K L) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ L, cell ha m x ≠ cell ha m y := by
  by_cases e : (K ×ˢ L).Nonempty
  · obtain ⟨z,hz,minimal⟩ := (hk.prod hl).exists_isMinOn e
      (continuous_fst.dist continuous_snd).continuousOn
    have p : 0 < dist z.1 z.2 := dist_pos.mpr (fun eq =>
      Set.disjoint_left.mp dis hz.1 (eq.symm ▸ hz.2))
    have large : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt large).eventually
      (eventually_ge_atTop (1 / dist z.1 z.2))] with m hm
    intro x hx y hy eq
    have lower : dist z.1 z.2 ≤ dist x y := minimal (show (x,y) ∈ K ×ˢ L from ⟨hx,hy⟩)
    have upper : 1 / (a : ℝ)^m ≤ dist z.1 z.2 := by
      rw [div_le_iff₀ (pow_pos (zero_lt_one.trans large) _), mul_comm]
      exact (div_le_iff₀ p).mp hm
    exact lower.not_gt ((cell_close ha eq).trans_le upper)
  · exact Eventually.of_forall (fun _ x hx y hy => (e ⟨(x,y),hx,hy⟩).elim)

/-- All sufficiently fine digit partitions suffice. -/
theorem predict_eventually (ha : 2 ≤ a) (hb : 0 < b)
    (ν : Measure Point) [IsProbabilityMeasure ν]
    (g : Point → Fin b) (hg : Measurable g) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ d : Fin (a^m) → Fin b,
      ν.real {x | g x ≠ d (cell ha m x)} ≤ ε := by
  classical
  have : Measure.InnerRegularCompactLTTop ν := regular ν
  have pb : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have sm : 0 < ε / b := div_pos he pb
  let E (i : Fin b) := {x : Point | g x = i}
  have core (i : Fin b) :
      ∃ K ⊆ E i, IsCompact K ∧ ν (E i \ K) < ENNReal.ofReal (ε / b) :=
    ((measurableSet_singleton i).preimage hg).exists_isCompact_sdiff_lt
      (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr sm).ne'
  choose K sub comp loss using core
  have sep : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin b, ∀ x ∈ K i, ∀ y ∈ K j,
      cell ha m x = cell ha m y → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases same : i = j
    · exact Eventually.of_forall (fun _ _ _ _ _ _ => same)
    have dis : Disjoint (K i) (K j) := Set.disjoint_left.mpr (fun x hx hy =>
      same ((show g x = i from sub i hx).symm.trans (sub j hy)))
    filter_upwards [separate ha (comp i) (comp j) dis] with m hm
    exact fun x hx y hy eq => (hm x hx y hy eq).elim
  filter_upwards [sep] with m hm
  let hits (z : Fin (a^m)) (i : Fin b) := ∃ x ∈ K i, cell ha m x = z
  let d : Fin (a^m) → Fin b := fun z =>
    if h : ∃ i, hits z i then h.choose else ⟨0,hb⟩
  have correct (x : Point) (hx : x ∈ K (g x)) : g x = d (cell ha m x) := by
    have h : ∃ i, hits (cell ha m x) i := ⟨g x,x,hx,rfl⟩
    rw [show d (cell ha m x) = h.choose from dite_eq_left h]
    obtain ⟨y,hy,eq⟩ := h.choose_spec
    exact hm _ _ x hx y hy eq.symm
  refine ⟨d,?_⟩
  calc
    _ ≤ ν.real (⋃ i, E i \ K i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      exact Set.mem_iUnion.mpr ⟨g x,rfl,fun k => hx (correct x k)⟩
    _ ≤ ∑ i, ν.real (E i \ K i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin b, ε / b := sum_le_sum (fun i _ =>
      (ENNReal.toReal_lt_of_lt_ofReal (loss i)).le)
    _ = ε := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ pb.ne']

theorem predict (ha : 2 ≤ a) (hb : 0 < b) (ν : Measure Point) [IsProbabilityMeasure ν]
    (g : Point → Fin b) (hg : Measurable g) (ε : ℝ) (he : 0 < ε) :
    ∃ m : ℕ, ∃ d : Fin (a^m) → Fin b, ν.real {x | g x ≠ d (cell ha m x)} ≤ ε :=
  (predict_eventually ha hb ν g hg ε he).exists

#print axioms predict_eventually
#print axioms predict
end Generator
