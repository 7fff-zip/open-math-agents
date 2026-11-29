import Mathlib

/-!
# A072768: The RASTxx transformation of the sequence A072643.

Source: https://oeis.org/A072768

Conjecture (from the comment section of the entry, Antti Karttunen, Jun 12 2002):
Differs from A071673 first time at the position n=37, where A072768(37) = 4, while
A071673(37) = 5. RASTxx(A072768) differs from A071673 first time at the position n=704,
which leads to conjecture that the repeated applications of RASTxx starting from A072643
converge towards A071673, the fixed point of RASTxx transformation.

Formalization notes.
* All sequences have offset 0 and natural-number terms.
* Antidiagonal coordinates. A002262 (triangle T(n,k) = k, 0 <= k <= n, read by rows) and
  A025581 (triangle T(n,k) = n - k, 0 <= k <= n, read by rows). For an index m, the row is
  r(m) = the unique r with r(r+1)/2 <= m < (r+1)(r+2)/2, computed as
  (isqrt(8m+1) - 1)/2; then A002262(m) = m - r(r+1)/2 and A025581(m) = r - A002262(m).
  The pair (A025581(m), A002262(m)) sweeps the first quadrant by antidiagonals.
* RASTxx is the transformation used in the entry (see its Scheme program, which computes
  A072768 = RASTxx(A072643)): RASTxx(f)(0) = 0 and, for n >= 1,
  RASTxx(f)(n) = 1 + f(A025581(n-1)) + f(A002262(n-1)), i.e. after a(0) = 0 one reads the
  table T(x,y) = f(x) + f(y) + 1 by antidiagonals. This is the function `rastxx`.
* A014486: the totally balanced numbers in increasing order (binary expansion, read from the
  most significant bit, has as many 0s as 1s and no prefix has more 0s than 1s; 0, whose
  expansion is empty, is the first term). `A014486 n` is its n-th term (offset 0), via
  `Nat.nth`. A072643(n) is half of the binary width (number of binary digits) of A014486(n);
  data 0, 1, 2, 2, 3, 3, 3, 3, 3, 4, ...
* A071673: a(0) = 0, a(n) = 1 + a(A025581(n-1)) + a(A002262(n-1)) (its formula section; the
  arguments are at most n - 1, so this is a well-founded recursion).
* The conjecture is stated as: A071673 is a fixed point of RASTxx, and the iterates
  RASTxx^m(A072643) converge to A071673 pointwise, i.e. for every position n the n-th term
  of RASTxx^m(A072643) equals A071673(n) for all sufficiently large m (convergence of
  integer sequences in the product of discrete topologies).
-/

namespace OMA.S_oeis_a072768

/-- The row r of index m in the triangle read by rows: r(r+1)/2 <= m < (r+1)(r+2)/2. -/
def triRow (m : ℕ) : ℕ := (Nat.sqrt (8 * m + 1) - 1) / 2

/-- A002262: triangle T(n,k) = k, 0 <= k <= n, read by rows. -/
def A002262 (m : ℕ) : ℕ := m - triRow m * (triRow m + 1) / 2

/-- A025581: triangle T(n,k) = n - k, 0 <= k <= n, read by rows. -/
def A025581 (m : ℕ) : ℕ := triRow m - A002262 m

/-- The RASTxx transformation: a(0) = 0, then the table f(x) + f(y) + 1 read by
antidiagonals. -/
def rastxx (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + f (A025581 n) + f (A002262 n)

/-- Totally balanced binary expansion (the defining property of the terms of A014486). -/
def IsTotallyBalanced (m : ℕ) : Prop :=
  ((Nat.digits 2 m).reverse.count 0 = (Nat.digits 2 m).reverse.count 1) ∧
    ∀ k : ℕ, ((Nat.digits 2 m).reverse.take k).count 0 ≤
      ((Nat.digits 2 m).reverse.take k).count 1

/-- A014486(n): the n-th totally balanced number (offset 0). -/
noncomputable def A014486 (n : ℕ) : ℕ := Nat.nth IsTotallyBalanced n

/-- A072643(n): half of the binary width of A014486(n). -/
noncomputable def A072643 (n : ℕ) : ℕ := (Nat.digits 2 (A014486 n)).length / 2

/-- A071673: a(0) = 0, a(n) = 1 + a(A025581(n-1)) + a(A002262(n-1)). -/
def A071673 : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + A071673 (A025581 n) + A071673 (A002262 n)
decreasing_by
  all_goals
    have h1 : Nat.sqrt (8 * n + 1) ≤ 2 * n + 1 := by
      calc Nat.sqrt (8 * n + 1) ≤ Nat.sqrt ((2 * n + 1) * (2 * n + 1)) :=
            Nat.sqrt_le_sqrt (by nlinarith [Nat.le_mul_self n])
        _ = 2 * n + 1 := Nat.sqrt_eq (2 * n + 1)
    simp only [A025581, A002262, triRow]
    omega

/-- The repeated applications of RASTxx starting from A072643 converge towards A071673, the
fixed point of RASTxx. -/
theorem main : rastxx A071673 = A071673 ∧
    ∀ n : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (rastxx^[m] A072643) n = A071673 n := by
  sorry

end OMA.S_oeis_a072768
