import Mathlib

/-!
# OEIS A231570: composite n with lambda(n) dividing 3n - 3

Source: https://oeis.org/A231570
Credit: Sudharsan Rajendiran

A231570 lists the composite numbers `n` such that `λ(n)` divides `3n - 3`, where `λ` is the
Carmichael function (A002322). Every Carmichael number belongs to the sequence. The entry
conjectures that the relative asymptotic density of the Carmichael numbers in this sequence exists,
is positive and is smaller than `1`. We state: there is `d` with `0 < d < 1` such that
`#{n ≤ x : n Carmichael} / #{n ≤ x : n in A231570}` tends to `d` as `x → ∞`.

Conventions: `λ(n)` is the exponent of the unit group `(ZMod n)ˣ` (equal to the Carmichael function
for `n ≥ 1`); composite means `1 < n` and `n` not prime; a Carmichael number is a composite `n`
with `b^(n-1) ≡ 1 (mod n)` for every `b` coprime to `n`.
-/

namespace OMA.S_oeis_a231570

/-- The Carmichael function `λ(n)`, as the exponent of the unit group of `ZMod n`. -/
noncomputable def lam (n : ℕ) : ℕ :=
  Monoid.exponent (ZMod n)ˣ

/-- Membership in A231570: `n` is composite and `λ(n)` divides `3n - 3`. -/
def InSeq (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ lam n ∣ 3 * n - 3

/-- Carmichael numbers (A002997): composite `n` with `b^(n-1) ≡ 1 (mod n)` for all `b`
coprime to `n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ b : ℕ, Nat.Coprime b n → b ^ (n - 1) ≡ 1 [MOD n]

theorem main :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
      Filter.Tendsto
        (fun x : ℕ => (Set.ncard {n : ℕ | n ≤ x ∧ IsCarmichael n} : ℝ) /
          (Set.ncard {n : ℕ | n ≤ x ∧ InSeq n} : ℝ))
        Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a231570
