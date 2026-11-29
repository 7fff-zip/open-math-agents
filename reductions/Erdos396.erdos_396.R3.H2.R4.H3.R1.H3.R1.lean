import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1

/-!
A cofactor digit test detects divisibility by primes occurring exactly once
in an index. A block passing all such tests can fail only if it meets the
exceptional set for repeated prime factors. Each exceptional index spoils
at most K starting positions for a block of length K.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1

open Finset
open scoped Classical

/-- Indices with a valuation deficit at a repeated prime factor have density zero.
For primes above a fixed cutoff one can count multiples of prime squares.
For each remaining prime, high valuations are rare and almost all indices
have arbitrarily many carries as the number of inspected digits increases. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    D * ((range X).filter fun n => ∃ p ∈ n.primeFactors,
      2 ≤ n.factorization p ∧ n.centralBinom.factorization p < n.factorization p).card < X

/-- For each length, a positive upper density of starts pass a cofactor test
throughout the block. Only decompositions n = p * m with p not dividing m
are tested. The test asks whether doubling m produces at least one carry. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ d : ℕ, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
    S ⊆ range T ∧ T ≤ d * S.card ∧
      ∀ a ∈ S, ∀ j < K, ∀ p m : ℕ, p.Prime → ¬ p ∣ m → a + 1 + j = p * m →
        ∃ r : ℕ, p ^ r ≤ 2 * (m % p ^ r)

lemma carry_of_cofactor {p m r : ℕ} (hp : p.Prime) (hr : p ^ r ≤ 2 * (m % p ^ r)) :
    1 ≤ (p * m).centralBinom.factorization p := by
  let n := p * m
  let b := Nat.log p (n + n) + r + 2
  change 1 ≤ n.centralBinom.factorization p
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := b) hp (by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  refine ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩⟩
  dsimp only [n]
  rw [pow_succ', Nat.mul_mod_mul_left, ← Nat.mul_add]
  exact Nat.mul_le_mul_left p (by simpa only [two_mul] using hr)

lemma repeated_factor_of_failure {n : ℕ} (hn : 0 < n) (hfail : ¬ n ∣ n.centralBinom)
    (htest : ∀ p m : ℕ, p.Prime → ¬ p ∣ m → n = p * m →
      ∃ r : ℕ, p ^ r ≤ 2 * (m % p ^ r)) :
    ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p ∧ n.centralBinom.factorization p < n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n),
    Finsupp.le_def] at hfail
  push Not at hfail
  obtain ⟨p, hdef⟩ := hfail
  have hpos : 1 ≤ n.factorization p := by omega
  have hp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hpos
    omega
  have hd := (hp.dvd_iff_one_le_factorization hn.ne').mpr hpos
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩, ?_, hdef⟩
  by_contra! hlow
  obtain ⟨m, hm⟩ := hd
  have hfree : ¬ p ∣ m := by
    intro hpm
    have hsq : p ^ 2 ∣ n := by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left p hpm
    have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hsq
    omega
  obtain ⟨r, hr⟩ := htest p m hp hfree hm
  have hcarry := carry_of_cofactor hp hr
  rw [← hm] at hcarry
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H3 := by
  intro hs hc K
  obtain ⟨d, hd⟩ := hc K
  obtain ⟨X₀, hX₀⟩ := hs (2 * (d * K))
  obtain ⟨T, hT, S, hST, hsize, htest⟩ := hd (X₀ + K + 1)
  let E := (range (2 * T)).filter fun n => ∃ p ∈ n.primeFactors,
    2 ≤ n.factorization p ∧ n.centralBinom.factorization p < n.factorization p
  have hsparse : 2 * (d * K) * E.card < 2 * T := hX₀ _ (by omega)
  by_contra! hfail
  have hcover : S ⊆ (range K).biUnion (fun j => E.image (fun n => n - (1 + j))) := by
    intro a ha
    obtain ⟨j, hj, hbad⟩ := hfail a
    have haT := mem_range.mp (hST ha)
    have hmem : a + 1 + j ∈ E := mem_filter.mpr ⟨mem_range.mpr (by omega),
      repeated_factor_of_failure (by omega) hbad (htest a ha j hj)⟩
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_image.mpr ⟨_, hmem, by omega⟩⟩
  have hcard : S.card ≤ K * E.card := calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ range K, E.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp
  have hbound := hsize.trans (Nat.mul_le_mul_left d hcard)
  rw [← Nat.mul_assoc] at hbound
  rw [Nat.mul_assoc 2] at hsparse
  omega

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R1
