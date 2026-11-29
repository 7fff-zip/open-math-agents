import Mathlib

/-!
# Residue obstruction to 3^a − 2^b = n

Source: https://mathoverflow.net/questions/130316
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks, in particular, about runs of consecutive integers with one
representation. We formalize a residue obstruction for the given order of
subtraction and positive exponents. In particular, even integers and multiples
of three have no representations, so two consecutive integers cannot both have one.
-/

namespace OMA.S_mo_130316

theorem main : ∀ a b n : ℕ, 0 < a → 0 < b → 3^a = 2^b + n →
    n % 2 = 1 ∧ n % 3 ≠ 0 := by
  sorry

end OMA.S_mo_130316