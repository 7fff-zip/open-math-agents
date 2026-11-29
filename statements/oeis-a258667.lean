import Mathlib

/-!
# OEIS A258667: the menage problem with a known mathematician, seat 9 clockwise

Source: https://oeis.org/A258667 (OEIS Foundation, CC BY-SA 4.0).
Credit: @xor2k

Entry A258667, offset 1: a total of n married couples, including a mathematician M and his wife,
are seated at the 2n chairs around a circular table, with no man seated next to his wife. After the
ladies are seated at every other chair, M is the first man allowed to choose one of the remaining
chairs; a(n) is the number of ways of seating the other men, with no man seated next to his wife,
if M chooses the chair that is 9 seats clockwise from his wife's chair.
Data: 0,0,0,0,0,20,116,791,6205,55004,543596,5922929,70518903,910711188,12678337924,189252400363,3015217931281,51067619058668,916176426367084,17355904144230373,346195850528456683,7252654441430368404,159210363452786908116,3654550890657000160319

The conjecture of the entry, as the site states the problem:
Therefore, it is natural to conjecture that
  a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)),
where (n)_k = n*(n-1)*...*(n-k+1) is the falling factorial.

Formalization notes:
* Review flag: the sequence is defined by the entry's own FORMULA section (Shevelev and Moses,
  arXiv:1101.5321 and Integers 16 (2016) A72), not by the seating count of the name:
  a(n)=0 for n <= 5; otherwise a(n) = Sum_{k=0..n-1} (-1)^k*(n-k-1)! Sum_{j=max(k-n+5, 0)..min(k,4)} binomial(8-j, j)*binomial(2*n-k+j-10, k-j).
  This is the same reading as Google DeepMind's AlphaProof Nexus formalization of this entry, which
  the OEIS cites as the proof of the conjecture, and as the merged sister statement A258666 (seat 7).
* Natural-number subtraction is used for max(...,0) in the lower summation limit and for the
  top argument of the second binomial; for n >= 6 every top argument in the summation range is
  nonnegative, so this agrees with the formula. With this definition a(n) for n = 1, ..., 24
  reproduces all 24 listed terms of DATA (compared with DATA: identical, exact integer arithmetic).
* `a n ~ asym n` is `Asymptotics.IsEquivalent Filter.atTop`, the usual meaning of ~.
* (n-1)_k is `Nat.descFactorial (n - 1) k`. It vanishes for k >= n, where the terms of the
  asymptotic series are undefined, so the series is read as its terms k = 1, ..., n - 1, those with a
  nonzero falling factorial. Real division by 0 in n!/(n-2) only affects n = 2.
-/

namespace OMA.S_oeis_a258667

/-- A258667(n), by the formula of the entry. -/
def a (n : ℕ) : ℤ :=
  if n ≤ 5 then 0 else
  ∑ k ∈ Finset.range n, (-1) ^ k * ((n - k - 1).factorial : ℤ) *
      ∑ j ∈ Finset.Icc (k + 5 - n) (min k 4),
        ((Nat.choose (8 - j) j : ℤ) * (Nat.choose (2 * n + j - (k + 10)) (k - j) : ℤ))

/-- The conjectured asymptotic expression e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
noncomputable def asym (n : ℕ) : ℝ :=
  Real.exp (-2) * ((n.factorial : ℝ) / ((n : ℝ) - 2)) *
    (1 + ∑ k ∈ Finset.Icc 1 (n - 1),
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((n - 1).descFactorial k : ℝ)))

/-- The conjecture of OEIS A258667: a(n) ~ e^(-2)*n!/(n-2)*(1 + Sum_(k>=1) (-1)^k/(k!(n-1)_k)). -/
theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) asym := by
  sorry

end OMA.S_oeis_a258667
