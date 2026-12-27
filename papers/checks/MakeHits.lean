import Targets
import SampleValues

/-! # Building the Fourier and sampling data for each abundant history -/
open VisitBounds DecimalSmoothing FourierProduct
noncomputable section
namespace Assembly
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

def make_hits (k m : ℕ) (s : Scale) (c : ℝ) (hc : 0 < c) (d : ℕ → ℕ)
    (hi : abundant s d m c = true)
    (dense : (s.X:ℝ) ≤ 16 * s.ps.card * (Real.log s.X)^2)
    (cut : Real.exp (4*c*Real.log s.X) ≤ 2*(s.R:ℝ))
    (W : BlockTransfer.Words (4*k)) (h : Fin W.histories) (U : Fin W.count → ℕ)
    (z : ∀ i, W.history i = h → W.z i = total s d m (U i) / (active s d m).card)
    (L : DecimalSmoothing.Source) (v : ℝ)
    (product : FourierBlocks.Product W h U k (block L v (ell s.X 2)) (block L v (ell s.X 4))) :
    DecimalSmoothing.Hits L v W h s.X (4*c) (c/16) k := by
  rw [abundant, decide_eq_true_iff] at hi
  have pos : 0 < ((active s d m).card : ℝ) :=
    (mul_pos hc (Nat.cast_pos.mpr s.hN)).trans_le hi
  have hr : 0 < (s.R:ℝ) := Nat.cast_pos.mpr s.hR
  refine {
    m := (active s d m).card
    positive := Nat.cast_pos.mp pos
    U := U
    target := targets s d m
    cop := targets_cop s d m
    R := 2*(s.X:ℝ)/s.R
    cap := targets_cap s d m
    score := ?_
    density := ?_
    cutoff := ?_
    product := product
    large := (targets_valid s d m).large
    first := (targets_valid s d m).first product (targets_cop s d m)
    second := (targets_valid s d m).second product (targets_cop s d m) }
  · intro i e _
    rw [z i e, mul_div_cancel₀ _ pos.ne', targets_total]
  · calc
      (c/16)*s.X ≤ (c/16)*(16*s.ps.card*(Real.log s.X)^2) :=
        mul_le_mul_of_nonneg_left dense (by positivity)
      _ = c*s.ps.card*(Real.log s.X)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · calc
      _ ≤ (2*(s.X:ℝ)/s.R)*(2*s.R) := mul_le_mul_of_nonneg_left cut (by positivity)
      _ = 4*(s.X:ℝ) := by
        rw [mul_left_comm _ (2:ℝ),div_mul_cancel₀ _ hr.ne']
        ring

#print axioms make_hits
end Assembly
