import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 m)` (`R1.H2.R1.H3.R1.H1.R1.H2.R3`)

The step asks for an `a` with `(k + 2)! ^ 2 ∣ a + k + 3` such that every entry `m = a + j`
(`1 ≤ j ≤ k + 2`) has, at every prime `p > k + 2`, at least `m.factorization p` base-`p` carry
positions `r ∈ [1, log_p (2 m)]` (positions with `p ^ r ≤ 2 (m % p ^ r)`).

`H1` is the bound on carry positions: if `r ≥ 1` and `p ^ r ≤ 2 (m % p ^ r)` then
`r ≤ log_p (2 m)`, since `p ^ r ≤ 2 (m % p ^ r) ≤ 2 m`.

`H2` is the step with the carry positions counted in the explicit range `[1, 2 m]` instead of
`[1, log_p (2 m)]`. By `H1` the carries in the larger range all lie in the smaller one, so the
two counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3

/-- A base-`p` carry position `r ≥ 1` of `m` satisfies `r ≤ log_p (2 m)`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p.Prime → 1 ≤ r → p ^ r ≤ 2 * (m % p ^ r) → r ≤ Nat.log p (2 * m)

/-- The step with carry positions counted in the range `[1, 2 m]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤
          ((Finset.Ico 1 (2 * (a + j) + 1)).filter
            (fun r => p ^ r ≤ 2 * ((a + j) % p ^ r))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k hk hw
  obtain ⟨a, ha, hg⟩ := h2 k hk hw
  refine ⟨a, ha, fun j hj0 hjk p hp hkp => (hg j hj0 hjk p hp hkp).trans (Finset.card_le_card ?_)⟩
  intro r hr
  rw [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  have := h1 p (a + j) r hp hr.1.1 hr.2
  exact ⟨⟨hr.1.1, by omega⟩, hr.2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
