import Mathlib

/-!
# A finite version of a special case of the Jacobi triple product

Source: https://mathoverflow.net/questions/344361

Status: known result (D. Shanks, 1958; MathOverflow question by Libli, 2019-10-22, asking for
a combinatorial interpretation). The question states the identity
`Σ_{s=0}^{n-1} q^{s(2n+1)} ∏_{k=s+1}^{n} (1 - q^{2k}) / (1 - q^{2k-1}) = Σ_{s=1}^{2n} q^{s(s-1)/2}`,
which Shanks uses to evaluate the quadratic Gauss sum and proves by induction; the asker asks
whether it has a combinatorial interpretation. This entry states the identity itself.

Conventions:
* The identity is one of rational functions in `q`; it is stated for every complex `q` at which
  the left-hand side is defined, i.e. `1 - q^(2k-1) ≠ 0` for `1 ≤ k ≤ n`.
* `s * (s - 1) / 2` is natural-number division, which is exact since `s * (s - 1)` is even.
* The statement is for every `n ≥ 0` (for `n = 0` both sides are empty sums).
-/

namespace OMA.S_mo_344361

/-- Shanks' finite identity. -/
theorem main : ∀ (q : ℂ) (n : ℕ), (∀ k ∈ Finset.Icc 1 n, 1 - q ^ (2 * k - 1) ≠ 0) →
    ∑ s ∈ Finset.range n, q ^ (s * (2 * n + 1)) *
        ∏ k ∈ Finset.Icc (s + 1) n, (1 - q ^ (2 * k)) / (1 - q ^ (2 * k - 1)) =
      ∑ s ∈ Finset.Icc 1 (2 * n), q ^ (s * (s - 1) / 2) := by
  sorry

end OMA.S_mo_344361
