import OMAReductions.R_Erdos930_erdos_930_R1

/-!
# Erdős 930, several intervals (R1.H2): split by a prime occurring exactly once

Let `P` be the product of the disjoint intervals `I₁, …, I_r`. If some prime `p` divides `P`
exactly once (`v_p(P) = 1`), then `P` is not a perfect power: `v_p(m^l) = l · v_p(m)` is never `1`
for `l > 1`. This is the classical entry point of the Erdős–Selfridge method (a prime of the
products that occurs to the first power only).

* `H1` (proved): if some prime occurs exactly once in `P`, then `P` is not a perfect power.
* `H2` (open): for long intervals, the product is not a perfect power even when every prime
  occurs at least twice.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos930_erdos_930_R1_H2_R1

open Erdos930 Finset

/-- A prime occurring to the first power only rules out a perfect power. -/
def H1 : Prop :=
  ∀ r : ℕ, ∀ I₁ I₂ : Fin r → ℕ,
    (∃ p : ℕ, p.Prime ∧ (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p = 1) →
      ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m)

/-- The open case: products of long disjoint intervals in which no prime occurs exactly once. -/
def H2 : Prop :=
  ∀ r ≥ 2, ∃ k, ∀ I₁ I₂ : Fin r → ℕ,
    (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      (∀ i j : Fin r, i < j → I₂ i < I₁ j) →
        (∀ p : ℕ, p.Prime → (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p ≠ 1) →
          ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m)

theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos930_erdos_930_R1.H2
  intro r hr
  obtain ⟨k, hk⟩ := h2 r hr
  refine ⟨k, fun I₁ I₂ hlen hdisj => ?_⟩
  by_cases hp : ∃ p : ℕ, p.Prime ∧ (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p = 1
  · exact h1 r I₁ I₂ hp
  · push_neg at hp
    exact hk I₁ I₂ hlen hdisj hp

end OMA.R_Erdos930_erdos_930_R1_H2_R1
