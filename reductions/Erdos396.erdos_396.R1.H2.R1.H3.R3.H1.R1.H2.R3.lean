import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Base-p Large-Digit Sufficiency and Arithmetic-Progression Lifting

This reduction simplifies `Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R1.H2` by
separating two elementary reductions from the remaining density problem:

1. `H1` proves that every base-`p` digit `s ≤ log p m` satisfying
   `p ≤ 2 * ((m / p ^ s) % p)` induces a carry position `j = s + 1` in
   `[1, log p (2 * m)]` with `p ^ j ≤ 2 * (m % p ^ j)`, and lifts positive upper
   density along any arithmetic progression `Q * t + r` (`0 < Q`) to positive
   upper density in `Finset.range N`.

2. `H2` isolates the remaining open core: positive upper density along a chosen
   arithmetic progression `Q * t + r` of length-`(k+2)` windows satisfying the
   base-`p` large-digit count bound.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3

open scoped Classical

/-- Base-`p` large-digit sufficiency for Kummer carries, combined with lifting
positive upper density from an arithmetic progression `Q * t + r` to `ℕ`. -/
def H1 : Prop :=
  (∀ m p : ℕ, p.Prime → 0 < m →
    ((Finset.range (Nat.log p m + 1)).filter
      (fun s => p ≤ 2 * ((m / p ^ s) % p))).card ≤
    ((Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun j => p ^ j ≤ 2 * (m % p ^ j))).card) ∧
  ∀ k Q r d M : ℕ, 0 < Q → 0 < d →
    (∃ T ≥ max M 1, T ≤ d *
      ((Finset.range T).filter fun t => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ Q * t + r + i + 1 →
          (Q * t + r + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (Q * t + r + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((Q * t + r + i + 1) % p ^ j))).card).card) →
    ∃ N ≥ M, N ≤ (Q + r) * d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (Nat.log p (2 * (a + i + 1)) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card

/-- Positive upper density along an arithmetic progression `Q * t + r` of
length-`(k+2)` windows satisfying the base-`p` large-digit count lower bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ Q r d : ℕ, 0 < Q ∧ 0 < d ∧ ∀ M : ℕ, ∃ T ≥ M, T ≤ d *
      ((Finset.range T).filter fun t => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ Q * t + r + i + 1 →
          (Q * t + r + i + 1).factorization p ≤
            ((Finset.range (Nat.log p (Q * t + r + i + 1) + 1)).filter
              (fun s => p ≤ 2 * (((Q * t + r + i + 1) / p ^ s) % p))).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro ⟨hdigit, hlift⟩ h2 k hk hw
  obtain ⟨Q, r, d, hQ, hd, hfreq⟩ := h2 k hk hw
  refine ⟨(Q + r) * d, Nat.mul_pos (by omega) hd, fun M => ?_⟩
  obtain ⟨T, hT, hcard⟩ := hfreq (max M 1)
  refine hlift k Q r d M hQ hd ⟨T, hT, hcard.trans (Nat.mul_le_mul_left d ?_)⟩
  apply Finset.card_le_card
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun i hi p hp hpd =>
    (ht.2 i hi p hp hpd).trans (hdigit (Q * t + r + i + 1) p hp (by omega))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R3
