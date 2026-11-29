import Mathlib

/-!
# A018187: restricted Perrin pseudoprimes and the matrix test

Source: https://oeis.org/A018187
Credit: Dana Jacobsen (comment in A018187, Aug 03 2016)

Conjecture (reported in A018187): Some sources have conjectured the restricted Perrin
pseudoprimes can be derived from the unrestricted Perrin pseudoprimes by checking if
Mod(M, n) == Mod(M, n)^n, where M = [0,1,0; 0,0,1; 1,1,0].

Conventions:
* A(k) is the Perrin sequence A001608: A(0) = 3, A(1) = 0, A(2) = 2, A(k+3) = A(k+1) + A(k).
  Its values at negative indices come from running the recurrence backwards,
  A(-k-3) = A(-k) - A(-k-2), with A(0) = 3, A(-1) = -1, A(-2) = 1; `perrinNeg k` is A(-k).
* An (unrestricted) Perrin pseudoprime is a composite n (1 < n, n not prime) with A(n) = 0
  (mod n). As described in A018187, the restricted Perrin pseudoprimes listed there are those
  that also satisfy A(-n) = -1 (mod n) (conditions (4) and (5) of Adams and Shanks).
* Mod(M, n)^n == Mod(M, n) means that every entry of M^n - M (integer matrix power) is divisible
  by n.
* The conjecture is read as: a composite n with A(n) = 0 (mod n) satisfies A(-n) = -1 (mod n)
  exactly when Mod(M, n)^n == Mod(M, n).
-/

namespace OMA.S_oeis_a018187

/-- The Perrin sequence A001608. -/
def perrin : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | k + 3 => perrin (k + 1) + perrin k

/-- The Perrin sequence at negative indices: `perrinNeg k = A(-k)`. -/
def perrinNeg : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => perrinNeg k - perrinNeg (k + 2)

/-- The matrix `M = [0,1,0; 0,0,1; 1,1,0]`. -/
def M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

/-- `n` is an (unrestricted) Perrin pseudoprime: composite with `A(n) = 0 (mod n)`. -/
def IsPerrinPsp (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ (n : ℤ) ∣ perrin n

/-- `n` is a restricted Perrin pseudoprime (A018187): also `A(-n) = -1 (mod n)`. -/
def IsRestricted (n : ℕ) : Prop := IsPerrinPsp n ∧ (n : ℤ) ∣ perrinNeg n + 1

/-- The matrix test `Mod(M, n)^n == Mod(M, n)`. -/
def MatTest (n : ℕ) : Prop := ∀ i j, (n : ℤ) ∣ (M ^ n) i j - M i j

/-- The conjecture: the restricted Perrin pseudoprimes are exactly the Perrin pseudoprimes that
pass the matrix test. -/
theorem main : ∀ n : ℕ, IsRestricted n ↔ IsPerrinPsp n ∧ MatTest n := by
  sorry

end OMA.S_oeis_a018187
