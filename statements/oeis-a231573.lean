import Mathlib

/-!
# OEIS A231573: composite n with lambda(n) dividing 6n-6

Source: https://oeis.org/A231573
Credit: Sudharsan Rajendiran

A231573 lists the composite numbers `n` such that `λ(n)` divides `6n - 6`, where `λ` is the
Carmichael lambda function (A002322). It contains the Carmichael numbers (A002997). The entry
(José María Grau Ribas, Nov 2013) conjectures that the relative asymptotic density of the Carmichael
numbers in this sequence exists, is positive and smaller than 1. We state: there is `d` with
`0 < d < 1` such that `#{n ≤ x : n Carmichael} / #{n ≤ x : n in A231573}` tends to `d` as `x → ∞`.

Conventions: `λ(n)` is `Monoid.exponent (ZMod n)ˣ` (the exponent of the unit group mod `n`); a
composite number is `n > 1` that is not prime; a Carmichael number is a composite `n` with
`a ^ (n - 1) ≡ 1 (mod n)` for every `a` coprime to `n` (the definition in A002997).
-/

namespace OMA.S_oeis_a231573

/-- The Carmichael lambda function `λ(n)` (A002322), as the exponent of `(ZMod n)ˣ`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ := Monoid.exponent (ZMod n)ˣ

/-- Membership in A231573: `n` is composite and `λ(n)` divides `6n - 6`. -/
def InSeq (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ carmichaelLambda n ∣ 6 * n - 6

/-- Carmichael numbers (A002997): composite `n` with `a ^ (n - 1) ≡ 1 (mod n)` for all `a`
coprime to `n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

/-- The number of terms of A231573 that are at most `x`. -/
noncomputable def countSeq (x : ℕ) : ℕ := Set.ncard {n : ℕ | n ≤ x ∧ InSeq n}

/-- The number of Carmichael numbers that are at most `x`. -/
noncomputable def countCarm (x : ℕ) : ℕ := Set.ncard {n : ℕ | n ≤ x ∧ IsCarmichael n}

theorem main :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      Filter.Tendsto (fun x : ℕ => (countCarm x : ℝ) / (countSeq x : ℝ)) Filter.atTop
        (nhds d) := by
  sorry

end OMA.S_oeis_a231573
