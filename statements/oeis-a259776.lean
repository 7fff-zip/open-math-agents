import Mathlib

/-!
# OEIS A259776

Square array `A(n, k)` (`n >= 0`, `k >= 0`): the number of permutations `p` of `[n]` with no
fixed points and displacement of elements restricted by `k`, i.e., `1 <= |p(i) - i| <= k` for all
`i in [n]`.

Conjecture (OEIS A259776, Vaclav Kotesovec, Jul 07 2015):
'Conjecture: Column k > 0 has a linear recurrence (with constant coefficients) of order =
A005317(k) = (2^k + C(2*k,k))/2.'
-/

namespace OMA.S_oeis_a259776

/-- `A(n, k)` in OEIS A259776: the number of permutations `p` of `Fin n` satisfying
`1 <= |p(i) - i| <= k` for all `i : Fin n`. -/
def dispPermCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    ∀ i : Fin n,
      1 ≤ Int.natAbs ((p i : ℤ) - (i : ℤ)) ∧
      Int.natAbs ((p i : ℤ) - (i : ℤ)) ≤ k)).card

/-- The conjectured recurrence order `A005317(k) = (2^k + C(2*k, k)) / 2`. -/
def orderA005317 (k : ℕ) : ℕ :=
  (2 ^ k + Nat.choose (2 * k) k) / 2

/-- OEIS A259776 conjecture: For every `k > 0`, column `k` of `A(n, k)` satisfies a
constant-coefficient linear recurrence of order `d = A005317(k) = (2^k + C(2*k, k)) / 2`
(with nonzero trailing coefficient `c 0 != 0`). -/
theorem main :
    ∀ k : ℕ, 0 < k →
      ∃ c : Fin (orderA005317 k) → ℤ,
        (∃ h0 : 0 < orderA005317 k, c ⟨0, h0⟩ ≠ 0) ∧
        ∀ n : ℕ, (dispPermCount (n + orderA005317 k) k : ℤ) =
          ∑ j : Fin (orderA005317 k), c j * (dispPermCount (n + j.1) k : ℤ) := by
  sorry

end OMA.S_oeis_a259776
