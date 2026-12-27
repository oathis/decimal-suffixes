import GapWitness

/-! # Reading the two flanks and the missing block from the integer word -/
noncomputable section
open MeasureTheory DigitReversal Finset
open DecimalSmoothing (ten)
open FiniteEntropy SharedWindows DecimalAudit GapEntropy
namespace GapDigits

/-- Factor through a finite observation without assuming that every
possible label occurs. Unused arguments receive arbitrary values. -/
theorem factor {Θ I J : Type} [Nonempty J] (f : Θ → I) (g : Θ → J)
    (h : ∀ x y, f x = f y → g x = g y) : ∃ d : I → J, ∀ x, g x = d (f x) := by
  classical
  refine ⟨fun i => if hi : ∃ x, f x = i then g hi.choose else Classical.arbitrary J, ?_⟩
  intro x
  have hx : ∃ y, f y = f x := ⟨x,rfl⟩
  simp only [dite_eq_left hx]
  exact h _ _ hx.choose_spec.symm

variable {Θ : Type} [MeasurableSpace Θ] (T : Θ ≃ᵐ Θ) (D : Θ → Fin 10)

def path (θ : Θ) (j : ℕ) := (D ((T^[j]) θ)).val

theorem path_after (θ : Θ) (t : ℕ) :
    after (path T D θ) t = path T D ((T^[t]) θ) := by
  funext j
  rw [after, path, path, add_comm t j, Function.iterate_add_apply]

theorem path_eq (w : ℕ) (θ ω : Θ) :
    U T D w θ = U T D w ω ↔ ∀ j < w, path T D θ j = path T D ω j := by
  rw [U_eq_iff T D ten w θ ω]
  exact forall_congr' fun j => forall_congr' fun _ => Fin.ext_iff

theorem block_U (θ : Θ) (w n : ℕ) :
    block (path T D θ) w n = (U T D n ((T^[w]) θ)).val := by
  rw [U_val, ← block_after, path_after]
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block, sum_range_succ, ih, Nat.zero_add, path, mul_comm (10^n)]

def pairWord (w n : ℕ) (θ : Θ) :=
  (U T D w θ, U T D w ((T^[w+n]) θ))

theorem pair_meas (hD : Measurable D) (w n : ℕ) :
    Measurable (pairWord T D w n) :=
  (U_measurable T D ten hD w).prodMk
    ((U_measurable T D ten hD w).comp (T.measurable.iterate (w+n)))

theorem pair_eq (w n : ℕ) (θ ω : Θ) :
    pairWord T D w n θ = pairWord T D w n ω ↔
      (∀ j < w, path T D θ j = path T D ω j) ∧
      ∀ j < w, path T D θ (w+n+j) = path T D ω (w+n+j) := by
  rw [pairWord, pairWord, Prod.mk.injEq, path_eq, path_eq,
    ← path_after, ← path_after]
  rfl

theorem pair_factor (w n : ℕ) : ∃ d : Fin (10^(2*w+n)) → Fin (10^w) × Fin (10^w),
    ∀ θ, pairWord T D w n θ = d (U T D (2*w+n) θ) := by
  apply factor
  intro θ ω eq
  have h := (path_eq T D _ θ ω).mp eq
  exact (pair_eq T D w n θ ω).mpr ⟨fun j hj => h j (by omega), fun j hj => h _ (by omega)⟩

theorem recover (w n : ℕ) (θ ω : Θ)
    (side : pairWord T D w n θ = pairWord T D w n ω)
    (gap : block (path T D θ) w n = block (path T D ω) w n) :
    U T D (2*w+n) θ = U T D (2*w+n) ω := by
  obtain ⟨l,r⟩ := (pair_eq T D _ _ _ _).mp side
  rw [block_U, block_U, ← Fin.ext_iff, path_eq, ← path_after, ← path_after] at gap
  apply (path_eq T D _ _ _).mpr
  intro i hi
  by_cases hiw : i < w
  · exact l i hiw
  by_cases hin : i < w+n
  · have hh := gap (i-w) (by omega)
    unfold after at hh
    rwa [Nat.add_sub_of_le (by omega : w ≤ i)] at hh
  have hh := r (i-(w+n)) (by omega)
  rwa [Nat.add_sub_of_le (by omega : w+n ≤ i)] at hh

theorem cost_factor (w : ℕ) (ps : List ℕ) : ∃ c : Fin (10^w) → ℝ, ∀ θ,
    value (survivors (path T D θ) w) ps = c (U T D w θ) := by
  apply factor
  intro θ ω eq
  rw [survivors_eq ((path_eq T D _ θ ω).mp eq)]

variable {p q : Row} {ps : List ℕ} {w n : ℕ}

def ofPath (π : Projection p q) (cover : Function.Surjective π.f)
    (A : Idx p → Θ) (B : Idx q → Θ)
    (pr : ∀ d ∈ ps, Nat.Prime d ∧ Nat.Coprime d 10)
    (agrees : ∀ i, pairWord T D w n (A i) = pairWord T D w n (B (π.f i)))
    (inj : Function.Injective (fun i => U T D (2*w+n) (A i)))
    (valid : ∀ i, ∀ d ∈ ps, (survivors (path T D (A i)) (2*w+n) d).Nonempty) :
    Data p q ps w n where
  forget := π
  digits i := path T D (A i)
  flank j := path T D (B j)
  pr := pr
  bound _ _ := Fin.isLt _
  cover := cover
  sameL i := ((pair_eq T D _ _ _ _).mp (agrees i)).1
  sameR i := ((pair_eq T D _ _ _ _).mp (agrees i)).2
  ok := valid
  label := by
    intro i j h
    have hπ : π.f i = π.f j := congrArg Prod.fst h
    apply inj
    apply recover T D w n (A i) (A j) _ (congrArg Prod.snd h)
    rw [agrees i, agrees j, hπ]

#print axioms pair_factor
#print axioms recover
#print axioms ofPath
end GapDigits
