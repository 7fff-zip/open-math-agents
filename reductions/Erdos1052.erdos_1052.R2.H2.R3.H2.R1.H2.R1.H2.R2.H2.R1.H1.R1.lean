import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1

/-! # 3-ledger witness count and per-witness `T`-divisor bound for `R2.H2.R1.H1`

* `H1`: By the 3-adic valuation of the unitary balance equation, at most `c.factorization 3 + 1`
  primes `s ∈ S` satisfy `s % 3 = 2`.
* `H2`: For each single `s ∈ S` with `s % 3 = 2`, at most `K1` primes `q ∈ T` divide `1 + s`
  with the composite-odd-part chain conditions (upgraded with `1663 ≤ q`, since
  `r = ordCompl[2] (1 + q)` is prime with `r % 3 = 1` and `r % 5 ∈ {1, 3}`, forcing `13 ≤ r`,
  and `128 ∣ 1 + q`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun s => s % 3 = 2)).card ≤ c.factorization 3 + 1

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ s ∈ S, s % 3 = 2 →
        (T.filter (fun q => 1663 ≤ q ∧ ∃ p' ∈ S, ∃ m : ℕ,
          p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ 3 ∣ m ∧
          p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
          1 + s = m * q)).card ≤ K1

lemma q_ge_1663 {q : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (hrS : ordCompl[2] (1 + q) ∈ S)
    (h128 : 128 ∣ 1 + q)
    (hr3 : ordCompl[2] (1 + q) % 3 = 1)
    (hr5 : ordCompl[2] (1 + q) % 5 = 1 ∨ ordCompl[2] (1 + q) % 5 = 3) :
    1663 ≤ q := by
  have hrp : (ordCompl[2] (1 + q)).Prime := hS _ hrS
  have hr2 : 2 ≤ ordCompl[2] (1 + q) := hrp.two_le
  have hr13 : 13 ≤ ordCompl[2] (1 + q) := by omega
  have hne : 1 + q ≠ 0 := by omega
  have hv7 : 7 ≤ (1 + q).factorization 2 := by
    have h27 : 2 ^ 7 ∣ 1 + q := by simpa using h128
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h27
  have hpow : 128 ≤ 2 ^ (1 + q).factorization 2 := by
    calc 128 = 2 ^ 7 := by decide
      _ ≤ 2 ^ (1 + q).factorization 2 := Nat.pow_le_pow_right (by decide) hv7
  have hdecomp : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hmul : 128 * 13 ≤ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) :=
    Nat.mul_le_mul hpow hr13
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 c hc hcfac
  obtain ⟨L, K1, hK1⟩ := h2 c hc hcfac
  refine ⟨L, (c.factorization 3 + 1) * K1, ?_⟩
  intro a S
  dsimp only
  intro ha hScard hSsub hS hbal
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 128 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3) ∧ (q % 5 = 2 ∨ q % 5 = 3))
  let S2 := S.filter (fun s => s % 3 = 2)
  let Fs := fun s => T.filter (fun q => 1663 ≤ q ∧ ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ 3 ∣ m ∧
    p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
    1 + s = m * q)
  have hsub : T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
      p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ 3 ∣ m ∧ s % 3 = 2 ∧
      p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
      1 + s = m * q) ⊆ S2.biUnion Fs := by
    intro q hq
    obtain ⟨hqT, s, hsS, p', hp'S, m, hp'q, hLm, h2m, h3m, hs3, hp'd, h3p', hnp, heq⟩ :=
      Finset.mem_filter.mp hq
    obtain ⟨_, hrS, h128, _, hr3, _, hr5, _⟩ := Finset.mem_filter.mp hqT
    have hq1663 : 1663 ≤ q := q_ge_1663 (fun p hp => (hS p hp).1) hrS h128 hr3 hr5
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hs3⟩,
      Finset.mem_filter.mpr ⟨hqT, hq1663, p', hp'S, m, hp'q, hLm, h2m, h3m, hp'd, h3p', hnp, heq⟩⟩
  have hper : ∀ s ∈ S2, (Fs s).card ≤ K1 := by
    intro s hs
    obtain ⟨hsS, hs3⟩ := Finset.mem_filter.mp hs
    exact hK1 a S ha hScard hSsub hS hbal s hsS hs3
  have hS2 : S2.card ≤ c.factorization 3 + 1 := h1 c a S hc ha hS hbal
  calc (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
          p' ≠ q ∧ L < m ∧ 2 ∣ m ∧ 3 ∣ m ∧ s % 3 = 2 ∧
          p' ∣ ordCompl[2] m ∧ 3 * p' ≤ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
          1 + s = m * q)).card
      ≤ (S2.biUnion Fs).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S2, (Fs s).card := Finset.card_biUnion_le
    _ ≤ S2.card * K1 := by
        simpa [smul_eq_mul] using Finset.sum_le_card_nsmul S2 (fun s => (Fs s).card) K1 hper
    _ ≤ (c.factorization 3 + 1) * K1 := Nat.mul_le_mul_right K1 hS2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1
