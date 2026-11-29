import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Incidence-sum and ordered-pair bound for four-point line cores (`R2`)

For any finite planar configuration `U` and family `L` of four-point lines in `U`:
1. Double-counting point-line incidences gives `∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card`.
2. Distinct four-point lines share at most one point, so their `4 * 3 = 12` ordered pairs of
   distinct points of `U` are pairwise disjoint, giving `12 * L.card ≤ U.card * (U.card - 1)`.

For any core with `T.card ^ 2 ≤ 4 * s * L.card` and `U ⊆ T`, the pair bound forces
`12 * L.card < T.card ^ 2 ≤ 4 * s * L.card` whenever `1 ≤ T.card`, immediately settling all
`s ≤ 3` and equipping the open core (`4 ≤ s`) with the exact incidence identity.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Exact incidence-sum identity and ordered-pair bound for four-point line families. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
    (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (∑ p ∈ U, (L.filter (p ∈ ·)).card) = 4 * L.card ∧
    12 * L.card ≤ U.card * (U.card - 1)

/-- Anchor-disjoint core impossibility for `4 ≤ s` with the exact incidence-sum and pair bounds. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card) ∧
      (∑ p ∈ U, (L.filter (p ∈ ·)).card) = 4 * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H2 := by
  intro hinc hcore s C hs
  by_cases hs4 : 4 ≤ s
  · obtain ⟨N, hN⟩ := hcore s C hs4
    refine ⟨N, fun T B hT hnc hBT hB hgen hdel => ?_⟩
    rintro ⟨U, L, hUT, hU, hL, hL4, hdeg⟩
    obtain ⟨hsum, hpair⟩ := hinc U L (fun l hl => (hL4 l hl).1)
    exact hN T B hT hnc hBT hB hgen hdel ⟨U, L, hUT, hU, hL, hL4, hdeg, hsum, hpair⟩
  · refine ⟨1, fun T B hT _ _ _ _ _ => ?_⟩
    rintro ⟨U, L, hUT, _, hL, hL4, _⟩
    obtain ⟨_, hpair⟩ := hinc U L (fun l hl => (hL4 l hl).1)
    have hUle : U.card ≤ T.card := Finset.card_le_card hUT
    have hmul_le : U.card * (U.card - 1) ≤ T.card * (T.card - 1) :=
      Nat.mul_le_mul hUle (Nat.sub_le_sub_right hUle 1)
    have hlt : T.card * (T.card - 1) < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h4s : 4 * s * L.card ≤ 12 * L.card := Nat.mul_le_mul_right L.card (by omega)
    rw [pow_two] at hL
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2
