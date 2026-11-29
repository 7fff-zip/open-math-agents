import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3

/-!
# Local central-binomial tests for aligned windows

Keep the aligned endpoints and replace each large-prime carry bound by a test
on the corresponding window term, with the exact correction for the shift.
-/

-- Credit: @proxical
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2

open Finset

/-- The shift from a positive multiple m of p to m + i contributes one unit of
allowance to the valuation test exactly when it crosses p / 2. For odd p this
comes from the unique possibly p-divisible numerator in the successive
central-binomial ratios. If p² divides m, that numerator has valuation one.
If m has valuation one, a single factor already suffices for the test.
The only possible shift for p = 2 is i = 0.

The capped shift identity is also used in
Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1. -/
def H1 : Prop :=
  ∀ m p i : ℕ, p.Prime → 0 < m → i + 1 < p → p ∣ m →
    (padicValNat p m ≤ m.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) ↔
      padicValNat p m ≤
        ((Icc 1 (Nat.log p (2 * (m + i)))).filter
          fun j => p ^ j ≤ 2 * ((m + i) % p ^ j)).card)

/-- Find aligned windows meeting the corrected divisibility test at each
factor's own central binomial coefficient. The endpoint only enters the
large-prime test through the choice of factor and the shift. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro shift windows K
  obtain ⟨k, hK, n, hn, hsmall, hlarge⟩ := windows K
  refine ⟨k, hK, n, hn, hsmall, ?_⟩
  intro p hp hkp i hi hd
  have h := (shift (n - i) p i hp (by omega) (by omega) hd).mp
    (hlarge p hp hkp i hi hd)
  rwa [Nat.sub_add_cancel (by omega : i ≤ n)] at h

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2
