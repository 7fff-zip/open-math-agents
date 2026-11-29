import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 m)` (`R1.H2.R1.H3.R3.H1.R1.H2.R1`)

The step asks for windows `a + 1, ..., a + k + 2` in which every entry `m = a + i + 1` has, at
every prime `p ∣ m`, at least `m.factorization p` base-`p` carry positions
`j ∈ [1, log_p (2 m)]` (positions with `p ^ j ≤ 2 (m % p ^ j)`).

`H1` is the bound on carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (m % p ^ j)` then
`j ≤ log_p (2 m)`, since `p ^ j ≤ 2 (m % p ^ j) ≤ 2 m`.

`H2` is the step with the carry positions counted in the explicit range `[1, 2 m]` instead of
`[1, log_p (2 m)]`. By `H1` the carries in the larger range all lie in the smaller one, so the
two counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1

open scoped Classical

/-- A base-`p` carry position `j ≥ 1` of `m` satisfies `j ≤ log_p (2 m)`. -/
def H1 : Prop :=
  ∀ p m j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) → j ≤ Nat.log p (2 * m)

/-- The window density statement with carry positions counted in the range `[1, 2 m]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((Finset.range N).filter fun a => ∀ i ∈ Finset.range (k + 2),
        ∀ p : ℕ, p.Prime → p ∣ a + i + 1 →
          (a + i + 1).factorization p ≤
            ((Finset.Ico 1 (2 * (a + i + 1) + 1)).filter
              (fun j => p ^ j ≤ 2 * ((a + i + 1) % p ^ j))).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 k hk hw
  obtain ⟨d, hd, hfreq⟩ := h2 k hk hw
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, hcard⟩ := hfreq M
  refine ⟨N, hN, hcard.trans (Nat.mul_le_mul_left d ?_)⟩
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, fun i hi p hp hpd => (ha.2 i hi p hp hpd).trans (Finset.card_le_card ?_)⟩
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  have := h1 p (a + i + 1) j hp hj.1.1 hj.2
  exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R1
