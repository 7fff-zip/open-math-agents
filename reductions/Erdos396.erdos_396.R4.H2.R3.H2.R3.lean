import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3

/-! A power-scale cutoff separates the one-variable small-prime estimate
from the joint large-prime carry problem for consecutive integers. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3

open Finset

private lemma valuation_of_carry {m p t : ℕ} (hp : p.Prime)
    (ht : 1 ≤ t) (carry : p ^ t ≤ 2 * (m % p ^ t)) :
    1 ≤ m.centralBinom.factorization p := by
  let b := Nat.log p (m + m) + t + 1
  have hlog : Nat.log p (m + m) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply card_pos.mpr
  refine ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht, ?_⟩, ?_⟩⟩
  · dsimp [b]
    omega
  · simpa only [two_mul] using carry

private lemma exceptional_starts (E : Finset ℕ) (L : ℕ) :
    ∃ F : Finset ℕ, F.card ≤ L * E.card ∧
      ∀ a j : ℕ, j < L → a + j + 1 ∈ E → a ∈ F := by
  let shifts := fun j : ℕ => E.image (fun m => m - (j + 1))
  refine ⟨(range L).biUnion shifts, ?_, ?_⟩
  · simpa only [card_range] using
      (card_biUnion_le_card_mul (range L) shifts E.card (fun _ _ => card_image_le))
  · intro a j hj hm
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_image.mpr ⟨a + j + 1, hm, ?_⟩⟩
    omega

/-- For each window length, a positive proportion along arbitrarily large
initial intervals passes the large-prime carry test. The proportion is
uniform as the threshold N^(1/u) decreases. Primes above the threshold
occur to exponent one among the selected window entries. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ u : ℕ, 0 < u → ∀ M : ℕ,
    ∃ N ≥ M, ∃ S : Finset ℕ, N < C * S.card ∧
      ∀ a ∈ S, a + L ≤ N ∧ ∀ j < L,
        ∀ p : ℕ, p.Prime → N < p ^ u → p ∣ a + j + 1 →
          ¬ p ^ 2 ∣ a + j + 1 ∧
          ∃ t : ℕ, 1 ≤ t ∧ p ^ t ≤ 2 * ((a + j + 1) % p ^ t)

/-- The small-prime part of an integer divides its central binomial
coefficient outside an exceptional set of arbitrarily small proportion.
This is the reciprocal-integer cutoff form of Ford and Konyagin,
Divisibility of the central binomial coefficient, Proposition 1. -/
def H2 : Prop :=
  ∀ D : ℕ, ∃ u : ℕ, 0 < u ∧ ∃ M : ℕ, ∀ N ≥ M,
    ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ m : ℕ, 0 < m → m ≤ N → m ∉ E →
        ∀ p : ℕ, p.Prime → p ^ u ≤ N →
          m.factorization p ≤ m.centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3.H2 := by
  intro large small
  refine ⟨0, fun L => ?_⟩
  obtain ⟨C, candidates⟩ := large L
  obtain ⟨u, hu, M, sparse⟩ := small (C * L)
  obtain ⟨N, hNM, S, hsize, hgood⟩ := candidates u hu M
  obtain ⟨E, hE, hsmall⟩ := sparse N hNM
  obtain ⟨F, hF, hit⟩ := exceptional_starts E L
  have hcount : C * F.card ≤ N := by
    exact (Nat.mul_le_mul_left C hF).trans (by simpa only [Nat.mul_assoc] using hE)
  have outside : ¬ S ⊆ F := by
    intro incl
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left C (card_le_card incl)).trans hcount)) hsize
  obtain ⟨a, ha, clean⟩ := Finset.not_subset.mp outside
  obtain ⟨hbound, hlarge⟩ := hgood a ha
  refine ⟨a, ?_⟩
  intro j hj p hp _
  have hm : 0 < a + j + 1 := by omega
  by_cases cutoff : p ^ u ≤ N
  · exact hsmall (a + j + 1) hm (by omega) (fun h => clean (hit a j hj h)) p hp cutoff
  · by_cases hd : p ∣ a + j + 1
    · obtain ⟨hn, t, ht, hc⟩ := hlarge j hj p hp (by omega) hd
      have hv : (a + j + 1).factorization p ≤ 1 := by
        by_contra! h
        exact hn ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mpr h)
      exact hv.trans (valuation_of_carry hp ht hc)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3
