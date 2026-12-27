import GapDigits

/-! # Gap witnesses for finite projections retaining only the two flanks -/
noncomputable section
open FiniteEntropy SharedWindows DecimalAudit GapEntropy
namespace GapDigits

/-- `digits` supplies a representative of each full word. The representatives
`flank` agree with it away from the gap, but may differ inside the gap. -/
structure Data (p q : Row) (ps : List ℕ) (w n : ℕ) where
  forget : Projection p q
  digits : Idx p → ℕ → ℕ
  flank : Idx q → ℕ → ℕ
  pr : ∀ d ∈ ps, Nat.Prime d ∧ Nat.Coprime d 10
  bound : ∀ i t, digits i t < 10
  cover : Function.Surjective forget.f
  sameL : ∀ i j, j < w → digits i j = flank (forget.f i) j
  sameR : ∀ i j, j < w → digits i (w+n+j) = flank (forget.f i) (w+n+j)
  ok : ∀ i, ∀ d ∈ ps, (survivors (digits i) (2*w+n) d).Nonempty
  label : Function.Injective (fun i => (forget.f i, block (digits i) w n))

namespace Data
variable {p q : Row} {ps : List ℕ} {w n : ℕ} (A : Data p q ps w n)

theorem offsets (i : Idx p) (d : ℕ) :
    ∃ z : ℕ × ℕ, d ∈ ps →
      (z.1 ∈ left (A.flank (A.forget.f i)) w d ∧
       z.2 ∈ right (A.flank (A.forget.f i)) w n d) ∧
      (z.1 + block (A.digits i) w n) % d = (10^n * z.2) % d := by
  by_cases h : d ∈ ps
  · obtain ⟨hp,hc⟩ := A.pr d h
    obtain ⟨a,ha,b,hb,e⟩ := witness (A.digits i) w n hp hc (A.ok i d h)
    rw [left_eq (A.sameL i)] at ha
    rw [right_eq (w := w) (n := n) (A.sameR i)] at hb
    exact ⟨(a,b),fun _ => ⟨⟨ha,hb⟩,e⟩⟩
  · exact ⟨(0,0),fun hd => (h hd).elim⟩

def mkWitness : Witness p q ps n where
  forget := A.forget
  gap i := block (A.digits i) w n
  short i := block_bound _ (A.bound i) _ _
  label := A.label
  L j := left (A.flank j) w
  R j := right (A.flank j) w n
  possible j d hd := by
    obtain ⟨i,rfl⟩ := A.cover j
    have h := ((A.offsets i d).choose_spec hd).1
    exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
  a i d := (A.offsets i d).choose.1
  b i d := (A.offsets i d).choose.2
  available i d hd := ((A.offsets i d).choose_spec hd).1
  link i d hd := ((A.offsets i d).choose_spec hd).2

theorem costL (j : Idx q) :
    value (A.mkWitness.L j) ps = value (survivors (A.flank j) w) ps :=
  value_left _ _ _ A.pr

theorem costR (j : Idx q) :
    value (A.mkWitness.R j) ps = value (survivors (after (A.flank j) (w+n)) w) ps :=
  value_right _ _ _ _ A.pr

#print axioms mkWitness
#print axioms costL
#print axioms costR
end Data
end GapDigits
