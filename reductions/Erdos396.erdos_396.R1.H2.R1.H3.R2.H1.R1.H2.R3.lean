import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
import Mathlib

/-!
# Square-root smoothness split for aligned windows

For any `n ≥ k + 2`, offset `i < k + 2`, and prime `p > k + 2` dividing `n - i`:
when `2 * n < p ^ 2`, we have `0 < n - i < p ^ 2`, so `(n - i).factorization p = 1`,
and `Nat.log p (2 * n) = 1`. Since `n % p = i`, the single Kummer carry position `j = 1`
contributes `1` to `n.centralBinom.factorization p` whenever `p ≤ 2 * i` and `0` when
`2 * i < p`.

`H1` proves the automatic case `2 * n < p ^ 2` and `p ≤ 2 * i`.
`H2` reduces the large-prime condition to primes below `sqrt (2 * n)` together with the
smoothness bound `p ≤ 2 * i` whenever `2 * n < p ^ 2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3

open scoped BigOperators

/-- When `2 * n < p ^ 2` and `p ≤ 2 * i`, a prime `p > k + 2` dividing `n - i` automatically
satisfies `(n - i).factorization p ≤ n.centralBinom.factorization p`. -/
def H1 : Prop :=
  ∀ k n i p : ℕ, k + 2 ≤ n → i < k + 2 → p.Prime → k + 2 < p → p ∣ n - i →
    2 * n < p ^ 2 → p ≤ 2 * i → (n - i).factorization p ≤ n.centralBinom.factorization p

/-- Aligned endpoint search split at the square-root threshold `p ^ 2 ≤ 2 * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ n - i →
        (p ^ 2 ≤ 2 * n → (n - i).factorization p ≤ n.centralBinom.factorization p) ∧
        (2 * n < p ^ 2 → p ≤ 2 * i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 k hk hw
  obtain ⟨n, hn, ha, hf⟩ := h2 k hk hw
  refine ⟨n, hn, ha, fun i hi p hp hkp hpi => ?_⟩
  rcases le_or_gt (p ^ 2) (2 * n) with hle | hgt
  · exact (hf i hi p hp hkp hpi).1 hle
  · exact h1 k n i p hn hi hp hkp hpi hgt ((hf i hi p hp hkp hpi).2 hgt)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R3
