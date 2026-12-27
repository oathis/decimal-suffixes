import Std

namespace LTP

def q : Nat := 22309287
def inv : Nat := 15616501

def next (x d : Nat) : Nat := ((x + d) * inv) % q
def norm (m s : Nat) : Nat := (s * inv ^ m) % q

def unit (x : Nat) : Bool := Nat.gcd x q == 1

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def isPrime (s : Nat) : Bool :=
  decide (2 ≤ s) && (List.range s).all (fun d => d == 1 || !(decide (d ∣ s)))

def good : Nat → Nat → Bool
  | 0, _ => true
  | m+1, s => good m (s % 10^m) && isPrime s

def P (n : Nat) : Nat :=
  total (10^n) (fun x => if 10^(n-1) ≤ x ∧ good n x = true then 1 else 0)

def C (k m s : Nat) : Nat :=
  total (10^k) (fun z => if good (m+k) (s+10^m*z) then 1 else 0)

def W (s : Nat) : Nat := if 23 < s then 2 else 6
end LTP
