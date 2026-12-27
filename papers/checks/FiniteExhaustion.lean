import StationarySource

/-! The modulus of a finite nonempty set of marked primes is the product
of its elements. The inverse of 10 is chosen separately at each modulus. -/

noncomputable section
open DecimalTransfer ActualDigits EntropyScales Filter Finset
namespace PathSource
variable (M : Marking)

theorem modulus_valid (S : Finset ℕ) (ne : S.Nonempty)
    (ok : ∀ p ∈ S, M.A p = true) :
    1 < ∏ p ∈ S, p ∧ Nat.Coprime (∏ p ∈ S, p) 10 := by
  have pos : 0 < ∏ p ∈ S, p := prod_pos (fun p hp => (M.prime p (ok p hp)).1.pos)
  obtain ⟨p,hp⟩ := ne
  exact ⟨(M.prime p (ok p hp)).1.one_lt.trans_le (Nat.le_of_dvd pos
    (dvd_prod_of_mem (fun t => t) hp)),
    Nat.coprime_prod_left_iff.mpr (fun q hq => (M.prime q (ok q hq)).2)⟩

def sieveOfSet (S : Finset ℕ) (ne : S.Nonempty)
    (ok : ∀ p ∈ S, M.A p = true) : Sieve :=
  let h := modulus_valid M S ne ok
  let ex := Nat.exists_mul_mod_eq_one_of_coprime h.2.symm h.1
  ⟨∏ p ∈ S, p, ex.choose, h.1, ex.choose_spec.2⟩

theorem nested_products (G : ℕ → Sieve) (S : ℕ → Finset ℕ) (inc : Monotone S)
    (prod : ∀ i, (G i).q = ∏ p ∈ S i, p) :
    ∀ i j, i ≤ j → (G i).q ∣ (G j).q := by
  intro i j hij
  rw [prod,prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (inc hij)

theorem covers_products (G : ℕ → Sieve) (S : ℕ → Finset ℕ) (inc : Monotone S)
    (prod : ∀ i, (G i).q = ∏ p ∈ S i, p)
    (exhaust : ∀ p, M.A p = true → ∃ i, p ∈ S i) : Covers M G := by
  intro p hp
  obtain ⟨i,hi⟩ := exhaust p hp
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [prod]
  exact dvd_prod_of_mem (fun t => t) (inc hj hi)

#print axioms sieveOfSet
#print axioms nested_products
#print axioms covers_products
end PathSource
