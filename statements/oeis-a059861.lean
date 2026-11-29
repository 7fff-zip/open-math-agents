import Mathlib

/-!
# A059861: a(n) = Product_{i=2..n} (prime(i) - 2)

Source: https://oeis.org/A059861

Name (from the entry): a(n) = Product_{i=2..n} (prime(i) - 2).

Claim (from the comments of the entry):
Also a(n) is the exact number of d=2 and also d=4 differences in dRRS[modulus=n-th
primorial]; see A049296 (dRRS[m]=set of first differences of reduced residue system
modulo m).
The example section of the entry adds: For n=1, 2, ..., 5 in the periods of length
{1, 2, 8, 48, 480, ...} [see A005867] the number of d=2 and also d=4 differences is
{1, 1, 3, 15, 135, ..}.

Formalization notes.
* Offset 1: n >= 1. prime(i) is the i-th prime with prime(1) = 2, i.e.
  `Nat.nth Nat.Prime (i - 1)`. The n-th primorial is prime(1) * ... * prime(n), so the
  first primorial is 2. For n = 1 the product defining a(1) is empty, a(1) = 1.
* The reduced residue system modulo m, viewed as the set of all integers coprime to m, is
  periodic with period m, so its sequence of first differences is periodic with one period
  consisting of phi(m) differences, one for each residue r in [0, m) coprime to m: the
  difference from r to the next integer coprime to m. `gapCount m d` counts the residues
  r in [0, m) such that r and r + d are coprime to m and no integer strictly between them
  is, i.e. the number of differences equal to d in one period of dRRS[m].
* The claim is, for every n >= 2, that both the number of differences 2 and the number of
  differences 4 in one period of dRRS[n-th primorial] equal a(n).
* Why n >= 2 and not the offset n >= 1: for n = 1 the modulus is 2, the integers coprime
  to 2 are the odd numbers and every difference in dRRS[2] equals 2, so there is no
  difference 4, while a(1) = 1. The value 1 given for d = 4 and n = 1 in the example is
  therefore an error in the entry (the d = 2 count is 1 = a(1)). The intended claim, that
  the twin (d = 2) and cousin (d = 4) gap counts both equal Product_{i=2..n} (prime(i) - 2),
  starts at n = 2, the first primorial divisible by 3.
-/

namespace OMA.S_oeis_a059861

/-- prime(i), the i-th prime, 1-indexed: prime(1) = 2. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- a(n) = Product_{i=2..n} (prime(i) - 2). -/
noncomputable def a (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 2 n, (prime i - 2)

/-- The n-th primorial prime(1) * prime(2) * ... * prime(n). -/
noncomputable def primorialN (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 n, prime i

/-- Number of differences equal to d in one period of the first differences of the
reduced residue system modulo m. -/
def gapCount (m d : ℕ) : ℕ :=
  ((Finset.range m).filter (fun r => Nat.Coprime r m ∧ Nat.Coprime (r + d) m ∧
    ∀ e ∈ Finset.Ioo 0 d, ¬ Nat.Coprime (r + e) m)).card

theorem main : ∀ n : ℕ, 2 ≤ n →
    gapCount (primorialN n) 2 = a n ∧ gapCount (primorialN n) 4 = a n := by
  sorry

end OMA.S_oeis_a059861
