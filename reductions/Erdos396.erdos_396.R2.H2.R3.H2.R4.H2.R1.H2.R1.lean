import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1
import Mathlib

/-!
# Cofactor base-p digit carry reduction for Erdos 396

When a prime p > B >= 2 * k + 2 divides n - i for some i <= k <= n, Euclidean division
gives n / p = (n - i) / p and n % p = i < p / 2. Consequently, any base-p digit
at position s in the cofactor (n - i) / p with size at least p / 2 produces a carry
p ^ (s + 2) <= 2 * (n % p ^ (s + 2)) at scale j = s + 2 >= 2.

We split Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2 into:
1. H1 (cofactor digit-to-carry lemma): if 0 < p, i < p, i <= n, p | n - i, and
   p <= 2 * ((((n - i) / p) / p ^ s) % p), then p ^ (s + 2) <= 2 * (n % p ^ (s + 2)).
2. H2 (cofactor digit-carry sieve): the remaining open core asking for a base-p digit
   of size at least p / 2 in the cofactor (M * (t + 1) - 1 - i) / p.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1

open Finset

/-- A base-p digit of size at least p / 2 in the cofactor (n - i) / p forces a carry
p ^ (s + 2) <= 2 * (n % p ^ (s + 2)) when p divides n - i with i < p and i <= n. -/
def H1 : Prop :=
  ∀ n p i s : ℕ, 0 < p → i < p → i ≤ n → p ∣ n - i →
    p ≤ 2 * ((((n - i) / p) / p ^ s) % p) →
    p ^ (s + 2) ≤ 2 * (n % p ^ (s + 2))

/-- The cofactor digit-carry sieve: every prime p > B dividing M * (t + 1) - 1 - i
has a base-p digit at least p / 2 in the cofactor (M * (t + 1) - 1 - i) / p. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ s : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ s) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  obtain ⟨s, hs⟩ := hG t ht p hp hBp i hik hdvd
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact ⟨s + 2, by omega, h1 (M * (t + 1) - 1) p i s hp.pos (by omega) (by omega) hdvd hs⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
