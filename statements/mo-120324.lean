import Mathlib

/-!
# MO 120324: a q-series identity related to mock modular forms

Source: https://mathoverflow.net/questions/120324
Credit: Sudharsan Rajendiran

Define `f(q,z,y) = Σ_{n ≥ 0, m, l} c(n,m,l) q^n z^m y^l`, where `c(n,m,l) = (-1)^(s+l)` if
`4n - m^2 + l^2 = 2s(s+1)` for some integer `s`, and `c(n,m,l) = 0` otherwise; moreover
`c(n,m,l) = 0` unless `4n - m^2 - l^2 ≥ 0`. The asker conjectures
`f(q,1,-1) = Σ_{k ≥ 0} (-1)^k (2k+1) q^(k(k+1)/2)`.

Conventions: since `s` and `-1-s` give the same value of `2s(s+1)` but opposite signs, we take
the representative `s ≥ 0` (this is the reading that matches the conjectured identity numerically).
The condition `m^2 + l^2 ≤ 4n` makes every coefficient of `q^n` a finite sum (over
`|m|, |l| ≤ 2n`), and then `2s(s+1) ≤ 8n` forces `s ≤ 4n + 1`. The identity is stated
coefficientwise in `q`: the coefficient of `q^n` of `f(q,1,-1)` is `Σ_{m,l} c(n,m,l) (-1)^l`.
-/

namespace OMA.S_mo_120324

/-- The coefficient `c(n,m,l)`, with the sign representative `s ≥ 0`. -/
def c (n : ℕ) (m l : ℤ) : ℤ :=
  if m ^ 2 + l ^ 2 ≤ 4 * (n : ℤ) then
    ∑ s ∈ Finset.range (4 * n + 2),
      if 4 * (n : ℤ) - m ^ 2 + l ^ 2 = 2 * (s : ℤ) * ((s : ℤ) + 1) then
        (-1 : ℤ) ^ (s + l.natAbs) else 0
  else 0

/-- The coefficient of `q^n` in `f(q,1,-1)`. -/
noncomputable def fCoeff (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n), ∑ l ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n),
    c n m l * (-1 : ℤ) ^ l.natAbs

theorem main :
    ∀ n : ℕ, fCoeff n =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 = n then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0 := by
  sorry

end OMA.S_mo_120324
