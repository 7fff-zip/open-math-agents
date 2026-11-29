import Mathlib

/-!
# OEIS A256366: primes arising in A256189 as gcd(A(n-2), A(n)), n > 3

Source: https://oeis.org/A256366
Credit: @max-otc

Claim (conjecture): the sequence contains all primes, and the first appearances of the primes are in natural order.
Conventions: A256189 has offset 1 (A(n) = n for n ≤ 3, then the smallest unused number m with gcd(A(n-2), m) prime and gcd(A(n-1), m) = 1). A256366 has offset 2 and a(k) = gcd(A(k), A(k+2)) for k ≥ 2 (k = n-2 with n > 3).
The claim is stated as: every prime occurs, and for primes p < q, any occurrence of q at index k is preceded by an occurrence of p at an index j with 2 ≤ j < k.
-/

namespace OMA.S_oeis_a256366

/-- One step of building A256189: the list holds earlier terms, most recent first. -/
noncomputable def step (l : List ℕ) : List ℕ :=
  match l with
  | x :: y :: rest =>
    if l.length < 3 then (l.length + 1) :: l
    else sInf {m : ℕ | m ∉ l ∧ (Nat.gcd y m).Prime ∧ Nat.gcd x m = 1} :: x :: y :: rest
  | _ => (l.length + 1) :: l

/-- The first n terms of A256189, most recent first. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | k + 1 => step (L k)

/-- A256189 with offset 1. -/
noncomputable def A (n : ℕ) : ℕ := (L n).headI

/-- A256366 with offset 2: a(k) = gcd(A(k), A(k+2)). -/
noncomputable def a (k : ℕ) : ℕ := Nat.gcd (A k) (A (k + 2))

theorem main :
    (∀ p : ℕ, p.Prime → ∃ k ≥ 2, a k = p) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q →
      ∀ k ≥ 2, a k = q → ∃ j, 2 ≤ j ∧ j < k ∧ a j = p) := by
  sorry

end OMA.S_oeis_a256366
