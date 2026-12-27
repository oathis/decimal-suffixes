import Defs

/- Decimal suffix sieve. The executable checker has no foreign functions or input data.
   It uses natural numbers throughout. -/
namespace LTP

abbrev Row := Array Nat

@[inline] def entry (v : Row) (x : Nat) : Nat := v[x]?.getD 0

/-- Keep the kernel from unfolding a 22-million-cell array in symbolic proofs.
    The dimension equality is part of the type and is checked by the kernel. -/
opaque width : {n : Nat // n = q} := ⟨q, rfl⟩

def tabulate (f : Nat → Nat) : Row :=
  Array.ofFn (n := width.val) fun i => f i.val

def seed : Row := tabulate fun x => if unit x then 1 else 0

@[inline] def pull (v : Row) (x d : Nat) : Nat :=
  entry v (next x d)

/-- The expansion as ten summands avoids a closure and iterator in the inner loop. -/
@[inline] def update (v : Row) (x : Nat) : Nat :=
  if entry seed x == 1 then
    0 + pull v x 0 + pull v x 1 + pull v x 2 + pull v x 3 + pull v x 4 +
      pull v x 5 + pull v x 6 + pull v x 7 + pull v x 8 + pull v x 9
  else 0

def advance (v : Row) : Row := tabulate (update v)

def bounded (v : Row) (k : Nat) : Bool :=
  let limit := 2 * 45397^k / 10000^k
  v.all fun y => decide (y ≤ limit)

/-- Returns the latest row and the conjunction of checks so far. -/
def runRows : Nat → Row × Bool
  | 0 => (seed, bounded seed 0)
  | k+1 =>
    let t := runRows k
    let w := advance t.1
    (w, t.2 && bounded w (k+1))

def compareRows (v : Row) : Bool :=
  (Array.ofFn (n := width.val) (fun i =>
    decide (update v i.val * 10000 ≤ entry v i.val * 45397 ∧
            entry v i.val * 45395 ≤ update v i.val * 10000))).all id

/-- Predicate compiled from the same definitions used by the soundness theorem. -/
def runCheck (k : Nat) : Bool :=
  let t := runRows k
  t.2 && compareRows t.1

def F (k x : Nat) : Nat := entry (runRows k).1 x
end LTP
