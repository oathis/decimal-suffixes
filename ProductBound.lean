import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Block

open Finset

private def ps (n : Nat) : Finset Nat :=
  (range n).filter fun p => Nat.Prime p ∧ Nat.Coprime p 10

private def num (s : Finset Nat) := ∏ p ∈ s, (p-1)
private def den (s : Finset Nat) := ∏ p ∈ s, p

private def seg (n : Nat) := (ps (n+30)).filter (n ≤ ·)

private theorem ps_mem (n p : Nat) :
    p ∈ ps n ↔ p < n ∧ Nat.Prime p ∧ Nat.Coprime p 10 := by
  simp only [ps, mem_filter, mem_range]

private theorem seg_mem (n p : Nat) :
    p ∈ seg n ↔ (p < n+30 ∧ Nat.Prime p ∧ Nat.Coprime p 10) ∧ n ≤ p := by
  simp only [seg, mem_filter, ps_mem]

private theorem splitSeg (n : Nat) :
    den (ps (n+30)) = den (ps n) * den (seg n) ∧
    num (ps (n+30)) = num (ps n) * num (seg n) := by
  have hu : ps (n+30) = ps n ∪ seg n := by
    ext p
    simp only [mem_union, ps_mem, seg_mem]
    grind
  have hd : Disjoint (ps n) (seg n) := by
    apply disjoint_left.mpr
    intro p h hp
    exact Nat.not_le_of_lt ((ps_mem n p).mp h).1 ((seg_mem n p).mp hp).2
  rw [hu]
  exact ⟨prod_union hd, prod_union hd⟩

/-- No more than eight primes in any 30 successive integers above 30. -/
private theorem segCard (n : Nat) (hn : 30 < n) : (seg n).card ≤ 8 := by
  let U := (range 30).filter fun p => Nat.Coprime p 30
  have hU : U.card = 8 := by decide +kernel
  rw [← hU]
  apply card_le_card_of_injOn (fun p => p % 30)
  · intro p hp
    obtain ⟨⟨_, hpr, _⟩, hlo⟩ := (seg_mem n p).mp hp
    have co : Nat.Coprime p 30 := hpr.coprime_iff_not_dvd.mpr fun hd =>
      Nat.not_le_of_lt (Nat.lt_of_lt_of_le hn hlo) (Nat.le_of_dvd (by decide) hd)
    change p % 30 ∈ U
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (p % 30) 30 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact co
  · intro p hp r hr he
    obtain ⟨⟨hu, _⟩, hl⟩ := (seg_mem n p).mp hp
    obtain ⟨⟨hu', _⟩, hl'⟩ := (seg_mem n r).mp hr
    change p % 30 = r % 30 at he
    omega

private theorem den_pos (s : Finset Nat) (h : ∀ p ∈ s, 0 < p) : 0 < den s := by
  induction s using Finset.induction_on with
  | empty => simp [den]
  | @insert a s ha ih =>
    have hi := ih (fun p hp => h p (mem_insert_of_mem hp))
    unfold den
    rw [prod_insert ha]
    exact Nat.mul_pos (h a (mem_insert_self _ _)) hi

private theorem basic (n p : Nat) (hn : 0 < n) (hp : n ≤ p) :
    (n-1) * p ≤ n * (p-1) := by
  have hp' : 0 < p := Nat.lt_of_lt_of_le hn hp
  apply Nat.le_of_add_le_add_left (a := n)
  calc
    n + (n-1)*p ≤ p + (n-1)*p := Nat.add_le_add_right hp _
    _ = (n-1+1)*p := by rw [Nat.add_comm, Nat.succ_mul]
    _ = n*p := by rw [Nat.sub_add_cancel hn]
    _ = n + n*(p-1) := by
      rw [Nat.add_comm n, ← Nat.mul_succ, ← Nat.add_one, Nat.sub_add_cancel hp']

private theorem many (n : Nat) (hn : 0 < n) (s : Finset Nat) (k : Nat)
    (hl : ∀ p ∈ s, n ≤ p) (hc : s.card ≤ k) :
    (n-1)^k * den s ≤ n^k * num s := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [den, num] using Nat.pow_le_pow_left (Nat.sub_le n 1) k
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hc
    cases k with
    | zero => omega
    | succ k =>
      have h₁ := basic n a hn (hl a (mem_insert_self _ _))
      have h₂ := ih k (fun p hp => hl p (mem_insert_of_mem hp)) (by omega)
      unfold den num at *
      rw [prod_insert ha, prod_insert ha, Nat.pow_succ, Nat.pow_succ]
      exact (calc
        _ = ((n-1)*a) * ((n-1)^k * ∏ p ∈ s, p) := by ac_rfl
        _ ≤ (n*(a-1)) * (n^k * ∏ p ∈ s, (p-1)) := Nat.mul_le_mul h₁ h₂
        _ = _ := by ac_rfl)

/-- Bernoulli's inequality after clearing the denominators. -/
private theorem bern (n k : Nat) (hk : k ≤ n) :
    (n-k) * n^k ≤ n * (n-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : (n-(k+1))*n ≤ (n-k)*(n-1) := by
      rw [← Nat.sub_sub n k 1]
      exact basic (n-k) n (by omega) (Nat.sub_le _ _)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = ((n-(k+1))*n) * n^k := by ac_rfl
      _ ≤ ((n-k)*(n-1))*n^k := Nat.mul_le_mul_right _ ht
      _ = (n-1)*((n-k)*n^k) := by ac_rfl
      _ ≤ (n-1)*(n*(n-1)^k) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [Nat.mul_left_comm, Nat.mul_comm (n-1)]

/-- Taking fifteenth powers keeps the exponent 8/30 integral. -/
private theorem seg_bound (n : Nat) (hn : 30 < n) :
    (n-30)^4 * den (seg n)^15 ≤ n^4 * num (seg n)^15 := by
  have hp : 0 < n := by omega
  have hb := Nat.pow_le_pow_left (bern n 30 (by omega)) 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hb
  have hh := many n hp (seg n) 8 (fun p h => ((seg_mem n p).mp h).2) (segCard n hn)
  have hw := Nat.pow_le_pow_left hh 15
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hw
  apply Nat.le_of_mul_le_mul_left (c := n^120) _ (Nat.pow_pos hp)
  calc
    _ = ((n-30)^4 * n^120) * den (seg n)^15 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ (n^4 * (n-1)^120) * den (seg n)^15 := Nat.mul_le_mul_right _ hb
    _ = n^4 * ((n-1)^120 * den (seg n)^15) := Nat.mul_assoc _ _ _
    _ ≤ n^4 * (n^120 * num (seg n)^15) := Nat.mul_le_mul_left _ hw
    _ = _ := Nat.mul_left_comm _ _ _

/-- The correction factor involving the interval endpoint telescopes. -/
private theorem walk (a b n : Nat) (hn : 30 < n)
    (h : a * den (ps n)^15 < (n-30)^4 * (b * num (ps n)^15)) (k : Nat) :
    a * den (ps (n+30*k))^15 < (n+30*k-30)^4 * (b * num (ps (n+30*k))^15) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    let t := n + 30*k
    have ht : 30 < t := by unfold t; omega
    have hp : 0 < den (seg t) := den_pos _ fun p hp =>
      Nat.lt_of_lt_of_le (by omega : 0 < t) ((seg_mem t p).mp hp).2
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_sub_cancel]
    rw [(splitSeg t).1, (splitSeg t).2, Nat.mul_pow, Nat.mul_pow]
    calc
      _ = (a * den (ps t)^15) * den (seg t)^15 := by rw [Nat.mul_assoc]
      _ < ((t-30)^4 * (b * num (ps t)^15)) * den (seg t)^15 :=
        Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos hp)
      _ = (b * num (ps t)^15) * ((t-30)^4 * den (seg t)^15) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (b * num (ps t)^15) * (t^4 * num (seg t)^15) :=
        Nat.mul_le_mul_left _ (seg_bound t ht)
      _ = _ := by unfold t; rw [Nat.mul_left_comm, Nat.mul_assoc]

private theorem scale_bound (K : Nat) (hk : 216 ≤ K) :
    (K*6+2-30)^4 * 6^15 ≤ (K+2-30)^4 * 10^15 := by
  have h : 188 * (K*6+2-30) ≤ 1268 * (K+2-30) := by omega
  have h' := Nat.pow_le_pow_left h 4
  rw [Nat.mul_pow, Nat.mul_pow] at h'
  have c : (1268:Nat)^4 * 6^15 ≤ 188^4 * 10^15 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left (c := 188^4) _ (by decide)
  calc
    _ = (188^4 * (K*6+2-30)^4) * 6^15 := (Nat.mul_assoc _ _ _).symm
    _ ≤ (1268^4 * (K+2-30)^4) * 6^15 := Nat.mul_le_mul_right _ h'
    _ = (K+2-30)^4 * (1268^4 * 6^15) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (K+2-30)^4 * (188^4 * 10^15) := Nat.mul_le_mul_left _ c
    _ = _ := Nat.mul_left_comm _ _ _

private theorem stretch (K X : Nat) (hk : 216 ≤ K) (hd : 6 ∣ K)
    (h : K * den (ps (K+2)) < X * num (ps (K+2))) :
    K*6 * den (ps (K*6+2)) < X*10 * num (ps (K*6+2)) := by
  have hi : ((K+2-30)^4 * K^15) * den (ps (K+2))^15 <
      (K+2-30)^4 * (X^15 * num (ps (K+2))^15) := by
    rw [Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide))
      (Nat.pow_pos (by omega))
  have hw := walk _ _ (K+2) (by omega) hi (K/6)
  rw [show K+2+30*(K/6) = K*6+2 by omega, Nat.mul_assoc,
      ← Nat.mul_pow, ← Nat.mul_pow] at hw
  have H : (K*6 * den (ps (K*6+2)))^15 < (X*10 * num (ps (K*6+2)))^15 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (K+2-30)^4)
    rw [Nat.mul_right_comm K 6, Nat.mul_right_comm X 10, Nat.mul_pow _ 6,
      Nat.mul_pow _ 10, ← Nat.mul_assoc]
    calc
      _ < ((K*6+2-30)^4 * (X * num (ps (K*6+2)))^15) * 6^15 :=
        Nat.mul_lt_mul_of_pos_right hw (by decide)
      _ = ((K*6+2-30)^4 * 6^15) * (X * num (ps (K*6+2)))^15 :=
        Nat.mul_right_comm _ _ _
      _ ≤ ((K+2-30)^4 * 10^15) * (X * num (ps (K*6+2)))^15 :=
        Nat.mul_le_mul_right _ (scale_bound K hk)
      _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm ((10:Nat)^15)]
  exact Nat.lt_of_not_le fun hn => Nat.not_le_of_lt H (Nat.pow_le_pow_left hn 15)

set_option maxRecDepth 4096 in
private theorem from_three (m : Nat) (hm : 3 ≤ m) :
    6^m * den (ps (6^m+2)) < 10^m * num (ps (6^m+2)) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have hk : 216 ≤ 6^m := Nat.pow_le_pow_right (by decide : 0 < 6) hm
    have hd : 6 ∣ 6^m := by
      cases m with
      | zero => omega
      | succ k => exact ⟨6^k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.pow_succ, Nat.pow_succ]
    exact stretch (6^m) (10^m) hk hd ih

/-- An averaging lower bound using all the primes at most 6^m+1 coprime to ten. -/
theorem product_bound (m : Nat) (hm : 2 ≤ m) :
    ∃ s : Finset Nat,
      (∀ p : Nat, Nat.Prime p → Nat.Coprime p 10 → p ≤ 6^m+1 → p ∈ s) ∧
      (∀ p ∈ s, Nat.Prime p) ∧
      6^m * (∏ p ∈ s, p) < 10^m * (∏ p ∈ s, (p-1)) := by
  refine ⟨ps (6^m+2), ?_, ?_, ?_⟩
  · intro p hp hc hle
    exact (ps_mem _ _).mpr ⟨by omega, hp, hc⟩
  · intro p hp
    exact ((ps_mem _ _).mp hp).2.1
  · rcases Nat.eq_or_lt_of_le hm with he | hgt
    · subst m
      change 6^2 * den (ps 38) < 10^2 * num (ps 38)
      decide +kernel
    · exact from_three m hgt

end Block
