import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Block

open Finset

/-- Among the p shifts of step M, at most one discards any given offset. -/
private theorem bad_unique {p M h d t u : Nat}
    (hp : Nat.Prime p) (hn : ¬ p ∣ M)
    (ht : t < p) (hu : u < p)
    (hdt : p ∣ h + M*t + d) (hdu : p ∣ h + M*u + d) : t = u := by
  have aux {a b : Nat} (ha : a < p)
      (hda : p ∣ h + M*a + d) (hdb : p ∣ h + M*b + d) : a ≤ b := by
    have hdiff := Nat.dvd_sub hda hdb
    rw [Nat.add_sub_add_right, Nat.add_sub_add_left, ← Nat.mul_sub] at hdiff
    have hdiv := (hp.dvd_mul.mp hdiff).resolve_left hn
    have hz := Nat.eq_zero_of_dvd_of_lt hdiv (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)
    omega
  exact Nat.le_antisymm (aux ht hdt hdu) (aux hu hdu hdt)

private theorem sum_lower (f : Nat → Nat) (n b : Nat)
    (h : ∀ i, i < n → b ≤ f i) : n * b ≤ ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_succ]
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self _))

private theorem greedy_step (p M h : Nat) (A : Finset Nat)
    (hp : Nat.Prime p) (hn : ¬ p ∣ M) :
    ∃ t : Nat, (A.filter (fun d => p ∣ h + M*t + d)).card ≤ A.card / p := by
  let bad : Nat → Finset Nat := fun t => A.filter (fun d => p ∣ h + M*t + d)
  have disj : (↑(range p) : Set Nat).PairwiseDisjoint bad := by
    intro t ht u hu hne
    apply disjoint_left.mpr
    intro d hdt hdu
    exact hne (bad_unique hp hn (mem_range.mp ht) (mem_range.mp hu)
      (mem_filter.mp hdt).2 (mem_filter.mp hdu).2)
  have hsum : (∑ t ∈ range p, (bad t).card) ≤ A.card := by
    rw [← card_biUnion disj]
    apply card_le_card
    intro d hd
    obtain ⟨t, _, hdt⟩ := mem_biUnion.mp hd
    exact (mem_filter.mp hdt).1
  by_contra hex
  have hlow := sum_lower (fun t => (bad t).card) p (A.card / p + 1)
    (fun t _ => Nat.lt_of_not_ge (fun hf => hex ⟨t, hf⟩))
  have hle := Nat.le_trans hlow hsum
  rw [Nat.mul_succ] at hle
  have hdiv := Nat.div_add_mod A.card p
  have hmod := Nat.mod_lt A.card hp.pos
  omega

private def Avoid (s A : Finset Nat) (h : Nat) : Prop :=
  ∀ p ∈ s, ∀ d ∈ A, ¬ p ∣ h + d

private theorem fresh (s : Finset Nat) (p : Nat) (hp : Nat.Prime p) (hn : p ∉ s)
    (hs : ∀ r ∈ s, Nat.Prime r) : ¬ p ∣ ∏ r ∈ s, r := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact hp.not_dvd_one
  | @insert r s hr ih =>
    rw [prod_insert hr]
    apply hp.not_dvd_mul
    · intro hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (hs r (mem_insert_self _ _))).mp hd
      exact hn (mem_insert.mpr (.inl he))
    · exact ih (fun h => hn (mem_insert_of_mem h))
        (fun a ha => hs a (mem_insert_of_mem ha))

/-- Shift by a multiple of every current prime, preserving previous exclusions. -/
private theorem sift (s A : Finset Nat) (p h : Nat)
    (hp : Nat.Prime p) (hn : p ∉ s) (hs : ∀ r ∈ s, Nat.Prime r)
    (ha : Avoid s A h) :
    ∃ h' : Nat, ∃ B ⊆ A, Avoid (insert p s) B h' ∧
      (p-1)*A.card ≤ p*B.card := by
  let M := ∏ r ∈ s, r
  obtain ⟨t, ht⟩ := greedy_step p M h A hp (fresh s p hp hn hs)
  let B := A.filter (fun d => ¬ p ∣ h + M*t + d)
  refine ⟨h + M*t, B, filter_subset _ _, ?_, ?_⟩
  · intro r hr d hd
    rcases mem_insert.mp hr with he | hr
    · subst r
      exact (mem_filter.mp hd).2
    · have hdM : r ∣ M := by
        unfold M
        rw [← insert_erase hr, prod_insert (notMem_erase _ _)]
        exact Nat.dvd_mul_right _ _
      have hdT := Nat.dvd_trans hdM (Nat.dvd_mul_right M t)
      rw [Nat.add_right_comm, Nat.dvd_add_left hdT]
      exact ha r hr d (mem_filter.mp hd).1
  · have hsize : (A.filter (fun d => p ∣ h + M*t + d)).card + B.card = A.card :=
      card_filter_add_card_filter_not _
    have hh := Nat.mul_le_mul_left p ht
    have hh' := Nat.le_trans hh (Nat.mul_div_le _ _)
    have hm := congrArg (p * ·) hsize
    rw [Nat.mul_add] at hm
    rw [Nat.sub_mul, Nat.one_mul]
    omega


private theorem initial (U : Nat) (s : Finset Nat) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ h : Nat, ∃ A ⊆ range U, Avoid s A h ∧
      U * (∏ p ∈ s, (p-1)) ≤ A.card * (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, range U, fun _ hx => hx, ?_, ?_⟩
    · simp [Avoid]
    · simp
  | @insert p s hn ih =>
    have hs' : ∀ r ∈ s, Nat.Prime r :=
      fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨h, A, hA, ha, hcard⟩ := ih hs'
    obtain ⟨h', B, hB, hb, hsize⟩ := sift s A p h
      (hs p (mem_insert_self _ _)) hn hs' ha
    refine ⟨h', B, fun _ hx => hA (hB hx), hb, ?_⟩
    rw [prod_insert hn, prod_insert hn]
    calc
      _ = (p-1) * (U * (∏ r ∈ s, (r-1))) := by ac_rfl
      _ ≤ (p-1) * (A.card * (∏ r ∈ s, r)) := Nat.mul_le_mul_left _ hcard
      _ = ((p-1) * A.card) * (∏ r ∈ s, r) := by rw [Nat.mul_assoc]
      _ ≤ (p * B.card) * (∏ r ∈ s, r) := Nat.mul_le_mul_right _ hsize
      _ = _ := by ac_rfl

/-- A prime greater than L cannot lower the number of survivors below L. -/
private theorem large_steps (U L : Nat) (s A : Finset Nat) (h : Nat)
    (hs : ∀ r ∈ s, Nat.Prime r) (hA : A ⊆ range U)
    (ha : Avoid s A h) (hcard : L ≤ A.card)
    (T : Finset Nat) (hT : ∀ p ∈ T, Nat.Prime p ∧ p ∉ s ∧ L < p) :
    ∃ h' : Nat, ∃ B ⊆ range U, Avoid (s ∪ T) B h' ∧ L ≤ B.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact ⟨h, A, hA, ha, hcard⟩
  | @insert p T hn ih =>
    have hT' : ∀ r ∈ T, Nat.Prime r ∧ r ∉ s ∧ L < r :=
      fun r hr => hT r (mem_insert_of_mem hr)
    obtain ⟨hp, hns, hpl⟩ := hT p (mem_insert_self _ _)
    obtain ⟨u, D, hD, hd, hdc⟩ := ih hT'
    have hn' : p ∉ s ∪ T := fun hp' => (mem_union.mp hp').elim hns hn
    have hs' : ∀ r ∈ s ∪ T, Nat.Prime r :=
      fun r hr => (mem_union.mp hr).elim (hs r) (fun ht => (hT' r ht).1)
    obtain ⟨v, B, hB, hb, hbc⟩ := sift (s ∪ T) D p u hp hn' hs' hd
    refine ⟨v, B, fun _ hx => hD (hB hx), ?_, ?_⟩
    · intro r hr
      apply hb r
      simp only [mem_insert, mem_union] at hr ⊢
      exact hr.elim (fun h₁ => .inr (.inl h₁))
        (fun h₂ => h₂.elim Or.inl (fun h₃ => .inr (.inr h₃)))
    · have h0 := Nat.le_trans (Nat.mul_le_mul_left (p-1) hdc) hbc
      rw [Nat.sub_mul, Nat.one_mul] at h0
      have h1 : p * L < p * (B.card + 1) := by rw [Nat.mul_succ]; omega
      have h2 := Nat.lt_of_mul_lt_mul_left h1
      omega

private theorem finish (U Q L : Nat) (hQ : Nat.Coprime Q 10)
    (s : Finset Nat)
    (hcover : ∀ p : Nat, Nat.Prime p → p ∣ Q → p ≤ L → p ∈ s)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (h : Nat) (A : Finset Nat) (hA : A ⊆ range U) (ha : Avoid s A h)
    (hcard : L ≤ A.card) :
    ∃ h : Nat, L ≤ ((range U).filter (fun d => Nat.Coprime (h+d) Q)).card := by
  have hpos : 0 < Q := by
    by_contra hn
    have hz : Q = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hQ
    omega
  let T := (range (Q+1)).filter (fun p => Nat.Prime p ∧ p ∣ Q ∧ p ∉ s)
  have hT : ∀ p ∈ T, Nat.Prime p ∧ p ∉ s ∧ L < p := by
    intro p hp
    obtain ⟨_, hprim, hd, hn⟩ := mem_filter.mp hp
    exact ⟨hprim, hn, Nat.lt_of_not_ge (fun hle => hn (hcover p hprim hd hle))⟩
  obtain ⟨u, B, hB, hb, hbc⟩ := large_steps U L s A h hs hA ha hcard T hT
  refine ⟨u, Nat.le_trans hbc (card_le_card ?_)⟩
  intro d hd
  refine mem_filter.mpr ⟨hB hd, Nat.coprime_of_dvd ?_⟩
  intro p hp hpd hq
  have hr : p ∈ s ∪ T := by
    by_cases hps : p ∈ s
    · exact mem_union.mpr (.inl hps)
    · have hlt := Nat.lt_succ_of_le (Nat.le_of_dvd hpos hq)
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr hlt, hp, hq, hps⟩))
  exact hb p hr d hd hpd

theorem shift_many (U Q L : Nat) (hQ : Nat.Coprime Q 10) (hL : 1 ≤ L)
    (s : Finset Nat)
    (hcover : ∀ p : Nat, Nat.Prime p → p ∣ Q → p ≤ L → p ∈ s)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (havg : (L-1) * (∏ p ∈ s, p) < U * (∏ p ∈ s, (p-1))) :
    ∃ h : Nat, L ≤ ((Finset.range U).filter (fun d => Nat.Coprime (h+d) Q)).card := by
  obtain ⟨h, A, hA, ha, hc⟩ := initial U s hs
  have hlt := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le havg hc)
  exact finish U Q L hQ s hcover hs h A hA ha (by omega)


/-- Seven offsets in [16,25] avoid both 3 and 7. Larger prime factors
    can be treated without reducing their number. -/
theorem shift_ten (Q : Nat) (hQ : Nat.Coprime Q 10) :
    ∃ h : Nat, 7 ≤ ((Finset.range 10).filter (fun d => Nat.Coprime (h+d) Q)).card := by
  let s : Finset Nat := {3, 7}
  let A : Finset Nat := {0, 1, 3, 4, 6, 7, 9}
  have hcover : ∀ p : Nat, Nat.Prime p → p ∣ Q → p ≤ 7 → p ∈ s := by
    have small : ∀ p : Fin 8, Nat.Prime p.val → ¬ p.val ∣ 10 → p.val ∈ s := by
      unfold s
      decide +kernel
    intro p hp hd hle
    have hn : ¬ p ∣ 10 := fun h10 => hp.not_dvd_one (by
      have hg := Nat.dvd_gcd hd h10
      rw [hQ.gcd_eq_one] at hg
      exact hg)
    exact small ⟨p, by omega⟩ hp hn
  have hs : ∀ p ∈ s, Nat.Prime p := by unfold s; decide +kernel
  have hA : A ⊆ range 10 := by unfold A; decide +kernel
  have ha : Avoid s A 16 := by unfold Avoid s A; decide +kernel
  have hc : 7 ≤ A.card := by unfold A; decide +kernel
  exact finish 10 Q 7 hQ s hcover hs 16 A hA ha hc

end Block

