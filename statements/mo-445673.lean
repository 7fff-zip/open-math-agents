import Mathlib

/-!
# MathOverflow 445673: Irreducibility of polynomials associated to binomial coefficients

Source: https://mathoverflow.net/questions/445673
Credit: Sudharsan Rajendiran

For `n ≥ 2` let `M_n` be the `(n+1) × (n+1)` matrix with entries `C(l, k)` (`0 ≤ l, k ≤ n`),
`U_n = M_n + M_nᵀ`, and `f_n` the characteristic polynomial of `U_n`. Question 1 asks whether for all
`n` either `f_n` or `f_n / x` is irreducible over `ℚ` (verified by the asker for `n ≤ 50`; `f_n` is
reducible only for `n ∈ {2, 3, 6, 7, 14, 15}`). Question 2 asks whether the Galois group of `f_n`
(respectively `f_n / x`) is the full symmetric group when that polynomial is irreducible. We state the
affirmative answers to both, for all `n ≥ 2`, as a conjunction.

Conventions: `f_n / x` is `f_n /ₘ X` together with `X ∣ f_n`; for an irreducible polynomial over `ℚ`
of degree `d` the Galois group embeds in `S_d`, so being the full symmetric group is stated as
`Nat.card (Gal g) = d!`.
-/

namespace OMA.S_mo_445673

/-- `U_n = M_n + M_nᵀ` with `M_n = (C(l, k))_{0 ≤ l, k ≤ n}`, over `ℚ`. -/
def U (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun l k => ((Nat.choose l k : ℚ) + (Nat.choose k l : ℚ))

/-- `f_n`: the characteristic polynomial of `U_n`. -/
noncomputable def f (n : ℕ) : Polynomial ℚ :=
  (U n).charpoly

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (Irreducible (f n) ∨ (Polynomial.X ∣ f n ∧ Irreducible (f n /ₘ Polynomial.X))) ∧
      (Irreducible (f n) → Nat.card (f n).Gal = (f n).natDegree.factorial) ∧
      (Polynomial.X ∣ f n → Irreducible (f n /ₘ Polynomial.X) →
        Nat.card (f n /ₘ Polynomial.X).Gal = (f n /ₘ Polynomial.X).natDegree.factorial) := by
  sorry

end OMA.S_mo_445673
