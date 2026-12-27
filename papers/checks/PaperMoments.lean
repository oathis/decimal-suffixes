import PairMoments

/-!
# Uniform second-moment budget at the scales in the paper

Use δ > 0 with 4δ ≤ β and 8δ ≤ 1. The constants may be absorbed by a
common threshold on log X. We use exp((log X)/2) for the square root.
The density lower bound, inverse-density cutoff and Fourier sums are
supplied separately. We do not assume a bound on their combination.
-/
noncomputable section
namespace PaperMoments
open SieveConclusion BlockTransfer Finset

/-- The three scaled errors are compared separately. -/
theorem scaled {M R A F B : ℝ} (hm : 0 ≤ M) (b : 1 ≤ B) (bm : B ≤ M)
    (hr : R * B ≤ M) (ha : A * B ≤ M) (hf : F * B ≤ M^2) (an : 0 ≤ A) :
    (M * (R+1) + (R+4*M) * A + F) * B ≤ M^2 * 8 := by
  have rle : R ≤ M := le_of_mul_le_mul_right
    (hr.trans (le_mul_of_one_le_right hm b)) (zero_lt_one.trans_le b)
  have t₁ := mul_le_mul_of_nonneg_left (add_le_add hr bm) hm
  have t₂ := mul_le_mul_of_nonneg_right (add_le_add_left rle (4*M))
    (mul_nonneg an (zero_le_one.trans b))
  have t₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 5*M from mul_nonneg (by norm_num) hm)
  linarith only [t₁, t₂, t₃, hf]

def threshold (c K δ : ℝ) :=
  max 1 (max ((max 4 K) / δ) (27 / (c * δ^3)))

theorem log_square {L c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (hL : 0 ≤ L)
    (big : 27 / (c * δ^3) ≤ L) : L^2 ≤ c * Real.exp (δ * L) := by
  have p := mul_nonneg hd.le hL
  have t : δ*L/3 ≤ Real.exp (δ*L/3) := by linarith [Real.add_one_le_exp (δ*L/3)]
  have u := pow_le_pow_left₀ (show 0 ≤ δ*L/3 by linarith) t 3
  rw [← Real.exp_natCast_mul, show (↑(3 : ℕ) : ℝ) * (δ * L / 3) = δ * L by norm_num; ring] at u
  have v := (div_le_iff₀ (mul_pos hc (pow_pos hd 3))).mp big
  linarith only [mul_le_mul_of_nonneg_left u hc.le,
    mul_le_mul_of_nonneg_left v (sq_nonneg L)]

theorem at_scale {X M R A F β c K δ C : ℝ}
    (hx : 0 < X) (hm : 0 < M) (hn : 0 ≤ R) (an : 0 ≤ A)
    (hc : 0 < c) (hd : 0 < δ) (s : 4*δ ≤ β) (t : 8*δ ≤ 1)
    (room : 8 ≤ C) (big : threshold c K δ ≤ Real.log X)
    (density : c * X ≤ M * (Real.log X)^2)
    (cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X)
    (single : A ≤ K * Real.exp (Real.log X / 2)) (double : F ≤ K * X) :
    M * (R + 1) + (R + 4*M) * A + F ≤ M^2 * (C * Real.exp (-(δ * Real.log X))) := by
  let L := Real.log X
  let B := Real.exp (δ*L)
  have bp : 0 < B := Real.exp_pos _
  have hL : 0 ≤ L := zero_le_one.trans ((le_max_left _ _).trans big)
  have th := (le_max_right _ _).trans big
  have dL : max 4 K ≤ L * δ := (div_le_iff₀ hd).mp ((le_max_left _ _).trans th)
  have absorb : max 4 K ≤ B := by
    unfold B
    linarith only [dL, Real.add_one_le_exp (δ*L)]
  have b4 : 4 ≤ B := (le_max_left _ _).trans absorb
  have b1 : 1 ≤ B := by linarith only [b4]
  have kb : K ≤ B := (le_max_right _ _).trans absorb
  have half : B^3 * Real.exp (L/2) ≤ X := by
    unfold B
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    apply le_trans _ (le_of_eq (Real.exp_log hx))
    apply Real.exp_le_exp.mpr
    change ↑(3 : ℕ) * (δ*L) + L/2 ≤ L
    norm_num
    linarith only [mul_le_mul_of_nonneg_right t hL, hL]
  have b4x : B^4 ≤ X := by
    unfold B
    rw [← Real.exp_natCast_mul]
    apply le_trans _ (le_of_eq (Real.exp_log hx))
    apply Real.exp_le_exp.mpr
    change ↑(4 : ℕ) * (δ*L) ≤ L
    norm_num
    linarith only [mul_le_mul_of_nonneg_right t hL, hL]
  have b2x : B^2 ≤ X := (pow_le_pow_right₀ b1 (show 2 ≤ 4 by decide)).trans b4x
  have xb : X ≤ M * B := by
    have ls := log_square hc hd hL ((le_max_right _ _).trans th)
    change L^2 ≤ c * B at ls
    apply le_of_mul_le_mul_left _ hc
    change c*X ≤ M * L^2 at density
    exact density.trans ((mul_le_mul_of_nonneg_left ls hm.le).trans (le_of_eq (by ring)))
  have bm : B ≤ M := by
    apply le_of_mul_le_mul_right _ bp
    rw [← sq]
    exact b2x.trans xb
  have inv : 4 * B^2 ≤ Real.exp (β * L) := by
    calc
      _ ≤ B * B^2 := mul_le_mul_of_nonneg_right b4 (sq_nonneg _)
      _ = B^3 := by ring
      _ ≤ B^4 := pow_le_pow_right₀ b1 (by decide)
      _ ≤ _ := by
        unfold B
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        norm_num
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right s hL
  have hr : R * B ≤ M := by
    apply le_of_mul_le_mul_right _ bp
    change R * Real.exp (β * L) ≤ 4 * X at cutoff
    linarith only [mul_le_mul_of_nonneg_left inv hn, cutoff, xb]
  have ha : A * B ≤ M := by
    apply le_of_mul_le_mul_right _ bp
    have a : A ≤ B * Real.exp (L/2) :=
      single.trans (mul_le_mul_of_nonneg_right kb (Real.exp_pos _).le)
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg B), half, xb]
  have hf : F * B ≤ M^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos bp 2)
    have f := double.trans (mul_le_mul_of_nonneg_right kb hx.le)
    linarith only [mul_le_mul_of_nonneg_right f (pow_pos bp 3).le,
      mul_le_mul_of_nonneg_right b4x hx.le, pow_le_pow_left₀ hx.le xb 2]
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (scaled hm.le b1 bm hr ha hf an).trans
    (mul_le_mul_of_nonneg_left room (sq_nonneg _))

variable {k : ℕ} {W : Words k} {h : Fin W.histories}
open PairMoments (E mass hit)

/-- R bounds reciprocal densities. F counts ordered pairs. The hypotheses
on their growth use the scale X and constants independent of the history. -/
structure Hits (W : Words k) (h : Fin W.histories) (X β c K : ℝ) where
  m : ℕ
  positive : 0 < m
  J : Fin m → Fin W.count → Bool
  b : Fin m → ℝ
  R : ℝ
  bp : ∀ j, 0 ≤ b j
  cap : ∀ j, b j ≤ R
  score : ∀ i, W.history i = h → W.retained i = true →
    (m : ℝ) * W.z i = ∑ j, hit (J j) (b j) i
  A : Fin m → ℝ
  F : Fin m → Fin m → ℝ
  ann : ∀ j, 0 ≤ A j
  fnn : ∀ j l, 0 ≤ F j l
  single : ∀ j, |E W h (hit (J j) (b j)) - mass W h| ≤ mass W h * A j
  pair : ∀ j l, j ≠ l →
    E W h (fun i => hit (J j) (b j) i * hit (J l) (b l) i) ≤
      mass W h * (1 + A j + A l + F j l)
  density : c * X ≤ (m : ℝ) * (Real.log X)^2
  cutoff : R * Real.exp (β * Real.log X) ≤ 4 * X
  singles : ∑ j, A j ≤ K * Real.exp (Real.log X / 2)
  pairs : ∑ j, ∑ l, F j l ≤ K * X

def Hits.evidence {X β c K δ C : ℝ} (V : Hits W h X β c K)
    (hx : 0 < X) (hc : 0 < c) (hd : 0 < δ) (s : 4*δ ≤ β) (t : 8*δ ≤ 1)
    (room : 8 ≤ C) (big : threshold c K δ ≤ Real.log X) :
    PairMoments.Evidence W h (C * Real.exp (-(δ * Real.log X))) where
  m := V.m
  positive := V.positive
  J := V.J
  b := V.b
  R := V.R
  bp := V.bp
  cap := V.cap
  score := V.score
  A := V.A
  F := V.F
  ann := V.ann
  fnn := V.fnn
  single := V.single
  pair := V.pair
  budget := by
    let j : Fin V.m := ⟨0, V.positive⟩
    exact at_scale hx (Nat.cast_pos.mpr V.positive) ((V.bp j).trans (V.cap j))
      (sum_nonneg fun i _ => V.ann i) hc hd s t room big V.density V.cutoff V.singles V.pairs

variable {D : Experiments ℝ}

/-- Common scales and constants are fixed before the uniform estimates.
The c here absorbs the density lower-bound constant and is independent
of the separate event threshold called c in the paper. -/
structure Data (D : Experiments ℝ) extends BlockTransfer.Source D where
  c : ℝ
  K : ℝ
  β : ℝ
  cp : 0 < c
  small : 4 * δ ≤ β
  small' : 8 * δ ≤ 1
  room : 8 ≤ C
  hits : Eventually fun n => ∀ w h, (words n w).high h = true →
    Nonempty (Hits (words n w) h (X n) β c K)

namespace Data

def moments (A : Data D) : PairMoments.Data D where
  toSource := A.toSource
  hits := by
    obtain ⟨n₀, hn₀⟩ := A.hits
    obtain ⟨n₁, hn₁⟩ := A.growth (Real.exp (threshold A.c A.K A.δ))
    refine ⟨n₀+n₁, ?_⟩
    intro n hn w h high
    obtain ⟨V⟩ := hn₀ n (by omega) w h high
    have le := hn₁ n (by omega)
    have hx : 0 < A.X n := (Real.exp_pos _).trans_le le
    have big : threshold A.c A.K A.δ ≤ Real.log (A.X n) := by
      rw [← Real.log_exp (threshold A.c A.K A.δ)]
      exact Real.log_le_log (Real.exp_pos _) le
    exact ⟨V.evidence hx A.cp A.pos A.small A.small' A.room big⟩

theorem bad (A : Data D) : D.BadHistories := A.moments.bad

end Data

#print axioms scaled
#print axioms log_square
#print axioms at_scale
#print axioms Hits.evidence
#print axioms Data.bad
end PaperMoments
