import Mathlib

/-!
# A249120: an alternating-sum identity for the sum of all divisors of all k <= n

Source: https://oeis.org/A249120

A249120 (offset 1): Triangle read by rows: T(n,k), n>=1, k>=1, in which column k lists the
numbers of A210843 multiplied by A000330(k), and the first element of column k is in row
A000217(k). Rows begin 1; 4; 13, 5; 35, 20; 86, 65; 194, 175, 14; ...

Conjecture (as listed): gives an identity for the sum of all divisors of all positive integers
<= n. Alternating sum of row n equals A024916(n), i.e.,
Sum_{k=1..A003056(n)} (-1)^(k-1)*T(n,k) = A024916(n).

Formalization notes.
* A000716(m) is the number of partitions of m into parts of 3 kinds, the coefficient of x^m in
  Product_{k>=1} 1/(1-x^k)^3. Here 1/(1-x^k) is the power series Sum_{j>=0} x^(k*j)
  (`geomSeries k`), and only the factors with k <= m can change the coefficient of x^m, so
  A000716(m) is the coefficient of x^m in the finite product over 1 <= k <= m.
* A210843 (offset 1) is the sequence of partial sums of A000716 (as stated in that entry and in
  its program): A210843(i) = Sum_{j=0..i-1} A000716(j), giving 1, 4, 13, 35, 86, 194, ...
* A000330(k) = k(k+1)(2k+1)/6 and A000217(k) = k(k+1)/2. Column k starts in row A000217(k), so
  for A000217(k) <= n the entry is T(n,k) = A000330(k) * A210843(n - A000217(k) + 1).
* A003056(n), the length of row n, is the largest k with k(k+1)/2 <= n.
* A024916(n) = Sum_{m=1..n} sigma(m), with sigma = `ArithmeticFunction.sigma 1`.
* The identity is stated in ℤ for every n >= 1.
-/

namespace OMA.S_oeis_a249120

/-- The power series 1/(1-x^k) = Sum_{j>=0} x^(k*j) over ℤ (for k >= 1). -/
noncomputable def geomSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => if k ∣ i then 1 else 0

/-- A000716(m): the coefficient of x^m in Product_{k=1..m} 1/(1-x^k)^3, the number of
partitions of m into parts of 3 kinds. -/
noncomputable def a000716 (m : ℕ) : ℤ :=
  PowerSeries.coeff m (∏ k ∈ Finset.Icc 1 m, geomSeries k ^ 3)

/-- A210843 (offset 1): partial sums of A000716. -/
noncomputable def a210843 (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, a000716 j

/-- A000330: square pyramidal numbers k(k+1)(2k+1)/6. -/
def a000330 (k : ℕ) : ℕ := k * (k + 1) * (2 * k + 1) / 6

/-- A000217: triangular numbers k(k+1)/2. -/
def a000217 (k : ℕ) : ℕ := k * (k + 1) / 2

/-- A003056(n): the largest k with k(k+1)/2 <= n (the length of row n). -/
def a003056 (n : ℕ) : ℕ := Nat.findGreatest (fun k => a000217 k ≤ n) n

/-- T(n,k) = A000330(k) * A210843(n - A000217(k) + 1), used for 1 <= k <= A003056(n). -/
noncomputable def T (n k : ℕ) : ℤ := (a000330 k : ℤ) * a210843 (n - a000217 k + 1)

/-- A024916(n) = Sum_{m=1..n} sigma(m). -/
def a024916 (n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 m

/-- The conjecture: the alternating sum of row n equals A024916(n), for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.Icc 1 (a003056 n), (-1 : ℤ) ^ (k - 1) * T n k = (a024916 n : ℤ) := by
  sorry

end OMA.S_oeis_a249120
