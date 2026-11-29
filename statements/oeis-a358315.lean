import Mathlib

/-!
# OEIS A358315: Primes p ≡ 1 (mod 3) with a solution of (x+1)^p - x^p ≡ 1 (mod p^2), p ∤ x^2+x+1

Source: https://oeis.org/A358315
Credit: Sudharsan Rajendiran

A358315 lists the primes `p ≡ 1 (mod 3)` such that some `1 ≤ x ≤ p - 2` satisfies
`(x+1)^p - x^p ≡ 1 (mod p^2)` and `p ∤ x^2 + x + 1`. A068209 lists the primes `p ≡ 2 (mod 3)` such
that some `x` other than `0, -1 (mod p)`, i.e. some `1 ≤ x ≤ p - 2`, satisfies
`(x+1)^p - x^p ≡ 1 (mod p^2)`. Jianing Song conjectured (Nov 2022) that the density of A358315 among
the primes `≡ 1 (mod 3)` is the same as that of A068209 among the primes `≡ 2 (mod 3)`.

Conventions: we read the conjecture as saying that both relative densities exist and are equal:
there is `d` such that both ratios `#{p ≤ N in the sequence} / #{primes p ≤ N in the residue class}`
tend to `d`. The congruences are taken in `ℤ`.
-/

namespace OMA.S_oeis_a358315

/-- `p` is a term of A358315. -/
def InA358315 (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 1 ∧ ∃ x ∈ Finset.Icc 1 (p - 2),
    ((p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1) ∧ ¬ (p : ℤ) ∣ (x : ℤ) ^ 2 + x + 1

/-- `p` is a term of A068209. -/
def InA068209 (p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 2 ∧ ∃ x ∈ Finset.Icc 1 (p - 2),
    (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1

open Classical in
/-- The proportion of the primes `p ≤ N` with `p % 3 = r` that satisfy `S`. -/
noncomputable def ratio (S : ℕ → Prop) (r N : ℕ) : ℝ :=
  (((Finset.range (N + 1)).filter (fun p => S p)).card : ℝ) /
    ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 3 = r)).card

theorem main :
    ∃ d : ℝ, Filter.Tendsto (ratio InA358315 1) Filter.atTop (nhds d) ∧
      Filter.Tendsto (ratio InA068209 2) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a358315
