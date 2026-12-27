import ShiftSpace

/-! # Quantitative bounds at the selected decimal scales

The information-transfer rate is the infimum of the positive-length
block entropy rates. The lower constant used to choose the scales need
not equal that infimum. The factor 16 in the prime count arises from
eventually bounding the dyadic index by four times the log of the scale.
-/
open Filter Real ActualDigits ChosenScales VisitBounds VisitBounds.Dyadic
open MeasureTheory DigitReversal
open DecimalSmoothing (ten)
noncomputable section
namespace ScaleFacts
set_option maxHeartbeats 1200000

theorem small {Θ : Type} [MeasurableSpace Θ] (κ : Measure Θ) [IsProbabilityMeasure κ]
    (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10) (hD : Measurable D) (he : Ergodic T κ)
    (hp : PositiveRate ten κ T D hD) (M : Marking) :
    (process κ T D hD he hp M).params.c ≤ 1/32 :=
  min_le_left _ _

variable (P : Process)

theorem rate : ∃ h : ℝ, (∀ n : ℕ, (n:ℝ)*h ≤ P.H n) ∧
    ∀ ε : ℝ, 0 < ε → SieveConclusion.Eventually fun i => P.H i ≤ (i:ℝ)*(h+ε) := by
  have hn (n : ℕ) : 0 ≤ P.H n := by
    refine le_trans ?_ (P.floor n)
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) P.params.cPos.le) (Real.log_nonneg (by norm_num)))
  let h := CylinderSpace.rate P.H
  have hc : ComponentLimit.OrderLimit (RealBlocks.arith.rate P.H) h :=
    RealBlocks.converge hn (fun i n _ _ => subadd P.zero P.dec i n)
  refine ⟨h,?_,?_⟩
  · intro n
    cases n with
    | zero => simp [P.zero]
    | succ n =>
      have l := (CylinderSpace.lower_rate hn).mp (le_refl h) n
      rw [mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mp l
  · intro ε hε
    obtain ⟨N,hN⟩ := hc.2 (h+ε) (lt_add_of_pos_right h hε)
    refine ⟨N+1,?_⟩
    intro i hi
    have h' : P.H i / (i:ℝ) < h+ε := hN i (by omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i))).mp h').le

variable {f : ℕ → ℕ} (hf : Large P f)
    (pr : ∀ p, P.A p = true → Nat.Prime p ∧ Nat.Coprime p 10) (k : ℕ)

theorem top : Tendsto (fun i => ((scale P hf pr k i).X : ℝ)) atTop atTop :=
  (X_top P.params.CPos).comp hf.strict.tendsto_atTop

theorem growth (M : ℝ) :
    SieveConclusion.Eventually fun i => M ≤ ((scale P hf pr k i).X : ℝ) :=
  eventually_atTop.mp ((top P hf pr k).eventually (eventually_ge_atTop M))

theorem index_bound :
    ∀ᶠ i in atTop, (f i : ℝ) ≤ 4 * Real.log (scale P hf pr k i).X := by
  have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div, Real.log_inv] at half
  have low : (1:ℝ)/4 < Real.log 2 := by linarith only [half]
  filter_upwards [hf.strict.tendsto_atTop.eventually
    ((lograte P.params.CPos).eventually_const_lt low)] with i hi
  have pos : 0 < (f i : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hf.late i))
  have h := (lt_div_iff₀ pos).mp hi
  change (f i : ℝ) ≤ 4 * Real.log (X P.params.C (f i))
  linarith only [h]

theorem short {k : ℕ} (hk : 0 < k) : ∃ B : ℝ, 0 < B ∧
    SieveConclusion.Eventually fun i =>
      ((scale P hf pr k i).lag : ℝ) + 1 ≤ B * Real.log (scale P hf pr k i).X := by
  refine ⟨48*k,by positivity,eventually_atTop.mp ?_⟩
  filter_upwards [index_bound P hf pr k, hf.strict.tendsto_atTop.eventually
    (length_le P.params.CPos k)] with i hi hl
  have h : (scale P hf pr k i).lag + 1 ≤ 12*k*f i := by rw [lag_length P hf pr hk]; exact hl
  calc
    _ ≤ 12*(k:ℝ)*f i := by exact_mod_cast h
    _ ≤ 12*(k:ℝ)*(4 * Real.log (scale P hf pr k i).X) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem dense : SieveConclusion.Eventually fun i =>
    ((scale P hf pr k i).X : ℝ) ≤
      16 * (scale P hf pr k i).ps.card * (Real.log (scale P hf pr k i).X)^2 := by
  apply eventually_atTop.mp
  filter_upwards [index_bound P hf pr k] with i hi
  let s := scale P hf pr k i
  have h : s.X ≤ (f i)^2 * s.ps.card := hf.dense i
  calc
    (s.X:ℝ) ≤ (f i : ℝ)^2 * s.ps.card := by exact_mod_cast h
    _ ≤ (4 * Real.log s.X)^2 * s.ps.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (Nat.cast_nonneg _)
    _ = 16 * s.ps.card * (Real.log s.X)^2 := by ring

theorem cutoff (i : ℕ) :
    Real.exp (4*P.params.c*Real.log (scale P hf pr k i).X) ≤ 2*((scale P hf pr k i).R:ℝ) := by
  let s := scale P hf pr k i
  have h : Real.exp (4*P.params.c*Real.log s.X) < (s.R:ℝ) + 1 := Nat.lt_floor_add_one _
  have hR : 1 ≤ (s.R:ℝ) := Nat.one_le_cast.mpr s.hR
  change Real.exp (4*P.params.c*Real.log s.X) ≤ 2*(s.R:ℝ)
  linarith only [h,hR]

#print axioms small
#print axioms rate
#print axioms growth
#print axioms short
#print axioms dense
#print axioms cutoff
end ScaleFacts
