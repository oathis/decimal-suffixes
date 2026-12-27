import Greedy
import ProductBound

namespace Block

/-- The U consecutive integers h+1 through h+U, with h in 1..Q in Phi. -/
def hits (Q U h : Nat) : Nat :=
  ((Finset.range U).filter (fun d => Nat.Coprime (h+(d+1)) Q)).card

/-- The maximum over shift parameters 1..N. -/
def best (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N+1 => max (best f N) (f (N+1))

def Phi (Q U : Nat) : Nat := best (hits Q U) Q

private theorem le_best (f : Nat → Nat) (N h : Nat) (hlo : 1 ≤ h) (hhi : h ≤ N) :
    f h ≤ best f N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [best]
    by_cases he : h = n+1
    · exact he ▸ Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem start_le (Q U a : Nat) (hq : 0 < Q) :
    ((Finset.range U).filter (fun d => Nat.Coprime (a+d) Q)).card ≤ Phi Q U := by
  let t := a+Q+Q-2
  refine Nat.le_trans ?_ (le_best (hits Q U) Q (t%Q+1) (by omega) (Nat.mod_lt _ hq))
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hd, hc⟩ := Finset.mem_filter.mp hd
  refine Finset.mem_filter.mpr ⟨hd, ?_⟩
  have he : (t%Q+1+(d+1))%Q = (a+d)%Q := by
    rw [show t%Q+1+(d+1) = t%Q+(d+2) by omega, Nat.mod_add_mod,
        show t+(d+2) = a+d+Q+Q by unfold t; omega, Nat.add_mod_right, Nat.add_mod_right]
  change Nat.gcd _ _ = 1 at hc ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, he, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

/-- A worst-case test on the endpoint alone cannot give a base at most six. -/
theorem endpoint_barrier (Q m : Nat) (hQ : Nat.Coprime Q 10) (hm : 1 ≤ m) :
    6^m+1 ≤ Phi Q (10^m) := by
  have hq : 0 < Q := by
    by_contra hn
    rw [show Q = 0 by omega, Nat.coprime_zero_left] at hQ
    omega
  rcases Nat.eq_or_lt_of_le hm with he | hgt
  · subst m
    obtain ⟨a, ha⟩ := shift_ten Q hQ
    exact Nat.le_trans ha (start_le Q 10 a hq)
  · obtain ⟨s, hcov, hs, hav⟩ := product_bound m hgt
    have hcover : ∀ p : Nat, Nat.Prime p → p ∣ Q → p ≤ 6^m+1 → p ∈ s := by
      intro p hp hd hl
      apply hcov p hp _ hl
      apply Nat.dvd_one.mp
      have hdg := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left p 10) hd) (Nat.gcd_dvd_right p 10)
      rw [hQ.gcd_eq_one] at hdg
      exact hdg
    obtain ⟨a, ha⟩ := shift_many (10^m) Q (6^m+1) hQ (Nat.succ_pos _) s hcover hs
      (by rw [Nat.add_sub_cancel]; exact hav)
    exact Nat.le_trans ha (start_le Q (10^m) a hq)

#print axioms endpoint_barrier
end Block
