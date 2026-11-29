import Mathlib

/-!
# OEIS A235922: least base k > 1 in which the n-th palindrome, read in decimal, is a palindrome

Source: https://oeis.org/A235922
Credit: Sudharsan Rajendiran

A235922(n) is the minimal `k > 1` such that the base-`k` representation of the `n`-th palindrome
in A002113, read in decimal, is also a palindrome (offset 1). Vladimir Shevelev (Jan 2014)
conjectured that the limit of the average `(a(1) + ... + a(n))/n` exists and equals 10.

Conventions: A002113 lists the decimal palindromes `0, 1, 2, ..., 9, 11, 22, ...`, so its `n`-th
term is `Nat.nth IsPal (n - 1)` where `IsPal m` means the decimal digit list of `m` equals its
reverse (`0` has the empty digit list, a palindrome). The base-`k` representation of `m` read in
decimal is `Nat.ofDigits 10 (Nat.digits k m)`. Base 10 always works, so the infimum is attained.
-/

namespace OMA.S_oeis_a235922

/-- `m` is a decimal palindrome. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The base-`k` digits of `m`, reread as a decimal numeral. -/
def reread (k m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits k m)

/-- A235922(n): the least `k ≥ 2` such that `reread k` of the `n`-th palindrome is a palindrome. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ IsPal (reread k (Nat.nth IsPal (n - 1)))}

theorem main :
    Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / (n : ℝ)) Filter.atTop
      (nhds 10) := by
  sorry

end OMA.S_oeis_a235922
