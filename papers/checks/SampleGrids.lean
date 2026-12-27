import SampleModes

/-! Pack the prime and two-prime frequencies into finite grids without
duplicates. The order on target indices breaks the pair symmetry. -/
open Finset FourierHit FourierBlocks
noncomputable section
namespace SampleModes

theorem product_freq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (a b x : ℕ) :
    (root (p*q) ^ x) ^ numerator p q a b =
      (root p ^ x) ^ a * (root q ^ x) ^ b := by
  have pq := Nat.mul_pos hp hq
  have cycle : (root (p*q) ^ x) ^ (p*q) = 1 := by
    rw [← pow_mul]
    exact (root_order pq _).mpr (dvd_mul_left _ _)
  have e (n : ℕ) : (root (p*q) ^ x) ^ (n % (p*q)) = (root (p*q) ^ x) ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n (p*q), pow_add, pow_mul, cycle, one_pow, mul_one]
  rw [numerator, e, pow_add,
      root_freq pq hp (show a*q*p = a*(p*q) by ring),
      root_freq pq hq (show b*p*q = b*(p*q) by ring)]

variable {m : ℕ} {T : Fin m → Target} {X : ℝ}
abbrev One (T : Fin m → Target) := Σ j, ↥(T j).modes
abbrev Pairs (m : ℕ) := {s : Fin m × Fin m // s.1 < s.2}
abbrev Two (T : Fin m → Target) :=
  Σ s : Pairs m, (↥(T s.val.1).modes × ↥(T s.val.2).modes)

namespace Valid
variable (h : Valid T X)

include h in
theorem distinct {i j : Fin m} (lt : i < j) : Nat.Coprime (T i).q (T j).q :=
  (h.prime i).coprime_iff_not_dvd.mpr (fun hd =>
    lt.ne (h.inj ((Nat.prime_dvd_prime_iff_eq (h.prime i) (h.prime j)).mp hd)))

include h in
theorem identify (s t : Pairs m)
    (e : (T s.val.1).q * (T s.val.2).q = (T t.val.1).q * (T t.val.2).q) : s = t := by
  have d : (T s.val.1).q ∣ (T t.val.1).q * (T t.val.2).q :=
    e ▸ dvd_mul_right _ _
  apply Subtype.ext
  rcases (h.prime s.val.1).dvd_mul.mp d with a|a
  · have l := (Nat.prime_dvd_prime_iff_eq (h.prime _) (h.prime _)).mp a
    rw [l] at e
    exact Prod.ext (h.inj l) (h.inj (Nat.mul_left_cancel (T t.val.1).positive e))
  · have l := (Nat.prime_dvd_prime_iff_eq (h.prime _) (h.prime _)).mp a
    rw [l, mul_comm (T t.val.1).q] at e
    have r := Nat.mul_left_cancel (T t.val.2).positive e
    have hs := s.property
    rw [h.inj l, h.inj r] at hs
    exact (not_lt_of_ge t.property.le hs).elim

noncomputable def singleGrid : RationalGrid.Samples (One T) ⌊2*X⌋₊ where
  pos := Nat.le_floor (by rw [Nat.cast_one]; linarith [h.large] : ((1:ℕ):ℝ) ≤ 2*X)
  u i := i.2.val
  p i := (T i.1).q
  below i := mode_lt i.2
  bound i := Nat.le_floor (h.bound i.1)
  cop i := mode_coprime (h.prime _) i.2
  distinct := by
    rintro ⟨j,a⟩ ⟨l,b⟩ e
    have same : j = l := h.inj (congrArg Prod.snd e)
    subst l
    exact congrArg (Sigma.mk j) (Subtype.ext (congrArg Prod.fst e))

noncomputable def pairGrid : RationalGrid.Samples (Two T) ⌊4*X^2⌋₊ where
  pos := Nat.le_floor (by rw [Nat.cast_one]; nlinarith [h.large] : ((1:ℕ):ℝ) ≤ 4*X^2)
  u i := numerator (T i.1.val.1).q (T i.1.val.2).q i.2.1.val i.2.2.val
  p i := (T i.1.val.1).q * (T i.1.val.2).q
  below i := Nat.mod_lt _ (Nat.mul_pos (T _).positive (T _).positive)
  bound i := by
    apply Nat.le_floor
    rw [Nat.cast_mul,show 4*X^2 = (2*X)*(2*X) by ring]
    exact mul_le_mul (h.bound _) (h.bound _) (Nat.cast_nonneg _) (by linarith [h.large])
  cop i := reduce (h.distinct i.1.property) (mode_coprime (h.prime _) i.2.1)
    (mode_coprime (h.prime _) i.2.2)
  distinct := by
    rintro ⟨s,x⟩ ⟨t,y⟩ e
    have same : s = t := h.identify s t (congrArg Prod.snd e)
    subst t
    exact congrArg (Sigma.mk s) (same_modes (h.distinct s.property) x y (congrArg Prod.fst e))

#print axioms product_freq
#print axioms singleGrid
#print axioms pairGrid
end Valid
end SampleModes
