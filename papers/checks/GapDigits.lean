import ShiftSpace

/-!
# The two flanks of a missing decimal block

SharedWindows.survivors uses the positive prefix label z of the excluded
initial offset −z. A surviving label reaches the actual offset x at time
t when z + 10^t x is congruent to the prefix at t. The left flank is
transported to its terminal boundary. On the right flank the offset at
its initial boundary is just the additive inverse of the survivor label.
The missing block is read least significant digit first.
-/

noncomputable section
open SharedWindows DecimalAudit DecimalVisits VisitBounds Finset
namespace GapDigits

def after (D : ℕ → ℕ) (t j : ℕ) := D (t+j)

theorem block_after (D : ℕ → ℕ) (t w : ℕ) :
    block (after D t) 0 w = block D t w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [block, block, ih, Nat.zero_add, after]

theorem block_eq {D E : ℕ → ℕ} {w : ℕ} (same : ∀ i, i < w → D i = E i) :
    block D 0 w = block E 0 w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [block, block, Nat.zero_add, same w (Nat.lt_succ_self _)]
    rw [ih (fun i hi => same i (by omega))]

theorem mem {D : ℕ → ℕ} {w p z : ℕ} (hp : 0 < p) :
    z ∈ survivors D w p ↔ z < p ∧ ∀ i ≤ w, z ≠ block D 0 i % p := by
  rw [survivors, dite_eq_left hp, mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.isLt,fun i hi h => ?_⟩
    exact (mem_pool_iff _ _ _).mp (List.mem_toFinset.mp hx) i (by omega) (Fin.ext h)
  · rintro ⟨hz, h⟩
    refine ⟨⟨z,hz⟩,List.mem_toFinset.mpr ((mem_pool_iff _ _ _).mpr ?_),rfl⟩
    intro i hi e
    exact h i (by omega) (congrArg Fin.val e)

theorem survivors_eq {D E : ℕ → ℕ} {w : ℕ} (same : ∀ i, i < w → D i = E i) :
    survivors D w = survivors E w := by
  funext p
  by_cases hp : 0 < p
  · ext z
    rw [mem hp, mem hp]
    have eq (i : ℕ) (hi : i ≤ w) : block D 0 i = block E 0 i :=
      block_eq fun j hj => same j (hj.trans_le hi)
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
      by rw [eq i hi]
  · simp [survivors, hp]

private def inv (p : ℕ) : ℕ :=
  if h : 1 < p ∧ Nat.Coprime p 10 then
    (Nat.exists_mul_mod_eq_one_of_coprime h.2.symm h.1).choose else 0

private theorem inv_spec {p : ℕ} (hp : Nat.Prime p) (cop : Nat.Coprime p 10) :
    10 * inv p ≡ 1 [MOD p] := by
  have h := hp.one_lt
  rw [inv, dite_eq_left (And.intro h cop)]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt h]
  exact (Nat.exists_mul_mod_eq_one_of_coprime cop.symm h).choose_spec.2

def neg (p z : ℕ) := (p-z) % p

theorem add_neg {p z : ℕ} (hz : z < p) : z + neg p z ≡ 0 [MOD p] := by
  have e := (Nat.mod_modEq (p-z) p).add_left z
  rw [Nat.add_sub_of_le hz.le] at e
  exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))

theorem neg_neg {p z : ℕ} (hz : z < p) : neg p (neg p z) = z := by
  have hn : neg p z < p := Nat.mod_lt _ (Nat.zero_le z |>.trans_lt hz)
  have he := add_neg hz
  rw [Nat.add_comm] at he
  exact (Nat.ModEq.add_left_cancel' _ ((add_neg hn).trans he.symm)).eq_of_lt_of_lt
    (Nat.mod_lt _ (by omega)) hz

def state (D : ℕ → ℕ) (t p z : ℕ) :=
  ((inv p)^t * (neg p z + block D 0 t)) % p

theorem state_spec (D : ℕ → ℕ) (t : ℕ) {p z : ℕ}
    (hp : Nat.Prime p) (cop : Nat.Coprime p 10) (hz : z < p) :
    z + 10^t * state D t p z ≡ block D 0 t [MOD p] := by
  have hi := (inv_spec hp cop).pow t
  rw [mul_pow, one_pow] at hi
  unfold state
  calc
    _ ≡ z + 10^t * (inv p ^ t * (neg p z + block D 0 t)) [MOD p] :=
      ((Nat.mod_modEq _ p).mul_left _).add_left _
    _ ≡ z + 1 * (neg p z + block D 0 t) [MOD p] := by
      rw [← mul_assoc]
      exact (hi.mul_right _).add_left _
    _ ≡ block D 0 t [MOD p] := by
      rw [one_mul, ← add_assoc]
      simpa only [zero_add] using (add_neg hz).add_right (block D 0 t)

def left (D : ℕ → ℕ) (w p : ℕ) :=
  (survivors D w p).image (state D w p)

def right (D : ℕ → ℕ) (w n p : ℕ) :=
  (survivors (after D (w+n)) w p).image (neg p)

theorem left_card (D : ℕ → ℕ) (w : ℕ) {p : ℕ}
    (hp : Nat.Prime p) (cop : Nat.Coprime p 10) :
    (left D w p).card = (survivors D w p).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  have h := ((mem hp.pos).mp hx).1
  have k := ((mem hp.pos).mp hy).1
  have l := state_spec D w hp cop h
  rw [e] at l
  exact (Nat.ModEq.add_right_cancel' _ (l.trans (state_spec D w hp cop k).symm)).eq_of_lt_of_lt h k

theorem right_card (D : ℕ → ℕ) (w n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (right D w n p).card = (survivors (after D (w+n)) w p).card := by
  apply card_image_of_injOn
  intro x hx y hy e
  rw [← neg_neg ((mem hp.pos).mp hx).1, e, neg_neg ((mem hp.pos).mp hy).1]

theorem left_eq {D E : ℕ → ℕ} {w : ℕ} (same : ∀ i, i < w → D i = E i) :
    left D w = left E w := by
  funext p
  have he : state D w p = state E w p := by
    funext z
    rw [state, state, block_eq same]
  rw [left, left, he, survivors_eq same]

theorem right_eq {D E : ℕ → ℕ} {w n : ℕ}
    (same : ∀ i, i < w → D (w+n+i) = E (w+n+i)) :
    right D w n = right E w n := by
  funext p
  have s : survivors (after D (w+n)) w = survivors (after E (w+n)) w := survivors_eq same
  rw [right, right, s]


theorem forward_mem (D : ℕ → ℕ) (t w : ℕ) {p z : ℕ}
    (hp : Nat.Prime p) (cop : Nat.Coprime p 10)
    (ok : z ∈ survivors D (t+w) p) :
    neg p (state D t p z) ∈ survivors (after D t) w p := by
  obtain ⟨hz,novisit⟩ := (mem hp.pos).mp ok
  have hb : state D t p z < p := Nat.mod_lt _ hp.pos
  refine (mem hp.pos).mpr ⟨Nat.mod_lt _ hp.pos,?_⟩
  intro i hi e
  rw [block_after] at e
  have bad : state D t p z + block D t i ≡ 0 [MOD p] := by
    have h : neg p (state D t p z) ≡ block D t i [MOD p] := by
      unfold Nat.ModEq
      rw [e,Nat.mod_mod]
    exact (h.symm.add_left _).trans (add_neg hb)
  have hit : block D 0 (t+i) ≡ z [MOD p] := by
    rw [DecimalAudit.split]
    apply ((state_spec D t hp cop hz).symm.add_right (10^t * block D t i)).trans
    rw [add_assoc, ← mul_add]
    simpa only [mul_zero,add_zero] using (bad.mul_left (10^t)).add_left z
  have hh : block D 0 (t+i) % p = z % p := hit
  rw [Nat.mod_eq_of_lt hz] at hh
  exact novisit (t+i) (by omega) hh.symm

theorem state_link (D : ℕ → ℕ) (w n : ℕ) {p z : ℕ}
    (hp : Nat.Prime p) (cop : Nat.Coprime p 10) (hz : z < p) :
    state D w p z + block D w n ≡ 10^n * state D (w+n) p z [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right w)
  apply Nat.ModEq.add_left_cancel' z
  rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_add]
  calc
    _ ≡ block D 0 w + 10^w * block D w n [MOD p] :=
      (state_spec D w hp cop hz).add_right _
    _ ≡ _ [MOD p] := by
      rw [← DecimalAudit.split]
      exact (state_spec D (w+n) hp cop hz).symm

theorem witness (D : ℕ → ℕ) (w n : ℕ) {p : ℕ} (hp : Nat.Prime p)
    (cop : Nat.Coprime p 10) (ok : (survivors D (2*w+n) p).Nonempty) :
    ∃ a ∈ left D w p, ∃ b ∈ right D w n p, (a + block D w n)%p = (10^n*b)%p := by
  obtain ⟨z,hz⟩ := ok
  obtain ⟨lt,h⟩ := (mem hp.pos).mp hz
  have hr : z ∈ survivors D (w+n+w) p := by rw [show w+n+w=2*w+n by omega]; exact hz
  have hl : z ∈ survivors D w p := (mem hp.pos).mpr ⟨lt,fun i hi => h i (by omega)⟩
  have hb : state D (w+n) p z < p := Nat.mod_lt _ hp.pos
  exact ⟨state D w p z, mem_image.mpr ⟨z,hl,rfl⟩, state D (w+n) p z,
    mem_image.mpr ⟨_, forward_mem D (w+n) w hp cop hr, neg_neg hb⟩,
    state_link D w n hp cop lt⟩

theorem value_left (D : ℕ → ℕ) (w : ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p ∧ Nat.Coprime p 10) :
    GapEntropy.value (left D w) ps = GapEntropy.value (survivors D w) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,hc⟩ := pr p (by simp)
    rw [GapEntropy.value, GapEntropy.value, left_card D w hp hc,
      ih (fun x hx => pr x (List.mem_cons_of_mem _ hx))]

theorem value_right (D : ℕ → ℕ) (w n : ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p ∧ Nat.Coprime p 10) :
    GapEntropy.value (right D w n) ps =
      GapEntropy.value (survivors (after D (w+n)) w) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := (pr p (by simp)).1
    rw [GapEntropy.value, GapEntropy.value, right_card D w n hp,
      ih (fun x hx => pr x (List.mem_cons_of_mem _ hx))]

#print axioms left_card
#print axioms right_card
#print axioms left_eq
#print axioms right_eq
#print axioms witness
#print axioms value_left
#print axioms value_right
end GapDigits
