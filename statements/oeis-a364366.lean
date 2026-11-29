import Mathlib

/-!
# OEIS A364366

Name: An irregular triangle read by rows, the 3rd row-symmetric Fibonaccian triangle:
T(n,k) is the Whitney number of level k of the (3,n)-th symmetric Fibonaccian lattice
(0 <= n, 0 <= k <= 2*n).
Offset: 0,6

Comment (Robert G. Donnelly, Molly W. Dunkum, Mária Lišková, and Austin Nance, Jul 22 2023):
For integers m and n (m >= 2, n > 0), let L be the set of n-tuples S = (S(1), ..., S(n)) with
each S(j) in {(j-1)*m+1, ..., j*m} and such that S has no consecutive integers. Now allow n=0;
in this case, regard L to be a singleton set.
In terms of Fibonaccian strings, an element S = (S(1), ..., S(n)) in L is ballot-admissible iff
for any integer q between 1 and n (inclusive) and any integer r between 1 and m-1 (inclusive),
the following integer quantity is nonnegative:
  Sum_{k=n+1-q..n} ([n+1-k is odd]*([r+(k-1)*m = S(k)] - [r+(k-1)*m+1 = S(k)])
                  + [n+1-k is even]*([k*m-r = S(k)] - [k*m-r+1 = S(k)])),
where '[]' denotes the Iverson bracket.
Conjecture: when m = 3, the sizes of the sets of ballot-admissible tableaux (equivalently,
ballot-admissible (3, n) Fibonaccian strings) agree with OEIS A004148
(1, 1, 1, 2, 4, 8, 17, 37, 82, 185, 423, 978, ...).

OEIS A004148: Generalized Catalan numbers:
a(0) = 1, a(n+1) = a(n) + Sum_{k=1..n-1} a(k)*a(n-1-k).
-/

namespace OMA.S_oeis_a364366

open scoped Classical

/-- A `(3, n)` Fibonaccian string `S : Fin n → ℕ` (0-indexed: `S j ∈ {3j+1, 3j+2, 3j+3}`
with no consecutive integers `S(j+1) = S(j) + 1`). -/
def IsFibonaccian3 {n : ℕ} (S : Fin n → ℕ) : Prop :=
  (∀ j : Fin n, 3 * j.val + 1 ≤ S j ∧ S j ≤ 3 * j.val + 3) ∧
  (∀ j : Fin n, ∀ h : j.val + 1 < n, S ⟨j.val + 1, h⟩ ≠ S j + 1)

/-- Ballot-admissibility of a `(3, n)` Fibonaccian string `S` (using 0-indexed `j = k - 1`,
so `k ∈ {n + 1 - q .. n}` corresponds to `j ∈ Finset.Ico (n - q) n` and `n + 1 - k = n - j`). -/
def IsBallotAdmissible3 {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsFibonaccian3 S ∧
  ∀ q : ℕ, 1 ≤ q → q ≤ n →
    ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
      (0 : ℤ) ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => n - q ≤ j.val),
        if (n - j.val) % 2 = 1 then
          ((if r + 3 * j.val = S j then (1 : ℤ) else 0) -
           (if r + 3 * j.val + 1 = S j then (1 : ℤ) else 0))
        else
          ((if 3 * (j.val + 1) - r = S j then (1 : ℤ) else 0) -
           (if 3 * (j.val + 1) - r + 1 = S j then (1 : ℤ) else 0))

/-- Number of ballot-admissible `(3, n)` Fibonaccian strings. -/
noncomputable def ballotCount3 (n : ℕ) : ℕ :=
  Nat.card {S : Fin n → ℕ // IsBallotAdmissible3 S}

/-- OEIS A004148 (generalized Catalan / peakless Motzkin numbers):
`a(0) = 1`, `a(n + 1) = a(n) + ∑_{k = 1}^{n - 1} a(k) * a(n - 1 - k)`. -/
def a004148 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    a004148 n + ∑ k ∈ Finset.Icc 1 (n - 1),
      if _ : k ≤ n - 1 then a004148 k * a004148 (n - 1 - k) else 0
termination_by n => n
decreasing_by
  all_goals omega

/-- Conjecture from OEIS A364366 (Donnelly, Dunkum, Lišková, and Nance, 2023):
for every `n : ℕ`, the number of ballot-admissible `(3, n)` Fibonaccian strings equals
`A004148(n)`. -/
theorem main : ∀ n : ℕ, ballotCount3 n = a004148 n := by
  sorry

end OMA.S_oeis_a364366
