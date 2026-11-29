import Mathlib

/-!
# Reciprocal sums over residue classes mod 5 in F_p, small primes
For an odd prime `p`, the question asks for which `p` the two sums in `F_p`
`∑_{j ≡ 1 (mod 5), 1 ≤ j ≤ (p-1)/2} j⁻¹` and `∑_{j ≡ 3 (mod 5), 1 ≤ j ≤ (p-1)/2} j⁻¹`
are different. This file formalizes a finite computation answering the question
for every odd prime below 200: the two sums differ exactly when `p ≠ 17`
(so `p = 17` is the only odd prime below 200 where they agree). It does not
address the question for all primes.

Source: https://mathoverflow.net/questions/291531

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_291531

theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p → p < 200 →
    ((∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = 1), ((j : ℕ) : ZMod p)⁻¹) ≠
      (∑ j ∈ (Finset.Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = 3), ((j : ℕ) : ZMod p)⁻¹)
      ↔ p ≠ 17) := by sorry

end OMA.S_mo_291531
