import Mathlib

/-!
# MathOverflow 461354: large prime divisors of polynomial values in a residue class

Source: https://mathoverflow.net/questions/461354
Credit: Sudharsan Rajendiran

Let `f ∈ ℤ[X]` be irreducible of degree `d ≥ 2`, `q` a positive integer and `qℤ + r` a residue class
containing infinitely many primes `p` modulo which `f` has `d` roots. The question (2024) asks
whether for each `ε > 0` and each sufficiently large `N` there are a prime `p ≡ r (mod q)` with
`N ≤ p < (1 + ε)N` and an integer `0 ≤ n < εp` with `p ∣ f(n)`. We state the affirmative answer.

Conventions: `f : Polynomial ℤ` with `Irreducible f` and `2 ≤ f.natDegree = d`; `q > 0`, `r : ℕ`;
`f` has `d` roots modulo `p` means exactly `d` residues `x ∈ [0, p)` satisfy `p ∣ f(x)`; the
infinitely many primes hypothesis is `Set.Infinite`; `ε` is real.
-/

namespace OMA.S_mo_461354

/-- The number of roots of `f` modulo `p`: residues `x ∈ [0, p)` with `p ∣ f(x)`. -/
noncomputable def numRoots (f : Polynomial ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card

theorem main :
    ∀ (f : Polynomial ℤ) (q r : ℕ), Irreducible f → 2 ≤ f.natDegree → 0 < q →
    {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧ numRoots f p = f.natDegree}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD q] ∧ N ≤ p ∧ (p : ℝ) < (1 + ε) * N ∧
        ∃ n : ℕ, (n : ℝ) < ε * p ∧ (p : ℤ) ∣ f.eval (n : ℤ) := by
  sorry

end OMA.S_mo_461354
