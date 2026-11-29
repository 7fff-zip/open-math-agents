import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3
-- Credit: @tsik2011-dev

/-!
# Order-2-part Fermat seed ceiling and repeated-prime support upgrade (`R3.H1.R3.H3.R1`)

Unconditionally upgrades the hypotheses of `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H3`:
1. Every prime `z ∈ S` satisfies `3 ≤ z` and `2 ≤ n.factorization z`.
2. Every odd prime `q ∣ 2 ^ padicValNat 2 n + 1` satisfies `q ≠ 2` and `q ∣ n`.
3. `H1`: Any prime `z ≠ 2` with `d := orderOf (2 : ZMod z) / 2`, `0 < d`,
   `Even (orderOf (2 : ZMod z))`, `d ∣ a`, and `Odd (a / d)` obeys
   `2 * d ∣ z - 1`, `2 * d + 1 ≤ z`, `d.factorization 2 = a.factorization 2`, and
   the Kobayashi-Wall exponential ceiling `2 ^ (a.factorization 2 + 1) + 1 ≤ z`.
4. `H2`: Uniform bound `padicValNat 2 n ≤ A₁` equipped with these upgraded seed and support invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1

lemma fermat_seed_prime_mem_odd_factors {n a q : ℕ}
    (hsub : (2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2)
    (hq : q.Prime) (hqd : q ∣ 2 ^ a + 1) : q ≠ 2 ∧ q ∣ n := by
  have hmem : q ∈ (2 ^ a + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.succ_ne_zero _⟩
  have hmem2 := hsub hmem
  rw [Finset.mem_erase] at hmem2
  exact ⟨hmem2.1, Nat.dvd_of_mem_primeFactors hmem2.2⟩

lemma repeated_prime_ge_three_and_val_ge_two {n z : ℕ} (hn : n ≠ 0)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n) :
    3 ≤ z ∧ 2 ≤ n.factorization z := by
  have hz3 : 3 ≤ z := by
    have h2 := hz.two_le
    omega
  have hz_val : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn).mp hzsq
  exact ⟨hz3, hz_val⟩

/-- Fermat-seed 2-adic valuation equality, `2 * d ∣ z - 1`, and exponential ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`. -/
def H1 : Prop :=
  ∀ a z : ℕ, z.Prime → z ≠ 2 →
    let d := orderOf (2 : ZMod z) / 2
    0 < d → Even (orderOf (2 : ZMod z)) → d ∣ a → Odd (a / d) →
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = a.factorization 2 ∧
        2 ^ (a.factorization 2 + 1) + 1 ≤ z

/-- Uniform `padicValNat 2 n ≤ A₁` bound carrying upgraded repeated-prime, Fermat-support, and 2-part ceiling invariants. -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, 3 ≤ z ∧ 2 ≤ n.factorization z) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q ≠ 2 ∧ q ∣ n) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2 ∧
        2 ^ ((padicValNat 2 n).factorization 2 + 1) + 1 ≤ z) →
    1 ≤ padicValNat 2 n →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3.H3 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h2
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 h43 hlt2 hSne hsub => ?_⟩
  have hS3 : ∀ z ∈ S, 3 ≤ z ∧ 2 ≤ n.factorization z := fun z hzS => by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
    exact repeated_prime_ge_three_and_val_ge_two hn.2.ne' hzp hz2 hzsq
  have hferm : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q ≠ 2 ∧ q ∣ n :=
    fun q hqp hqd => fermat_seed_prime_mem_odd_factors hsub hqp hqd
  obtain ⟨z, hzS, hzd, hd_pos, hord_ev, hd_dvd, hdiv_odd⟩ := hseed
  obtain ⟨hzp, hz2, _⟩ := (hS z).mp hzS
  obtain ⟨h2d_dvd, h2d_le, hv2, hceil⟩ := h1 (padicValNat 2 n) z hzp hz2 hd_pos hord_ev hd_dvd hdiv_odd
  exact hA₁ n hn hnsq S hS hnot hS3 hferm ⟨z, hzS, hzd, h2d_dvd, h2d_le, hv2, hceil⟩ ha1 h43 hlt2 hSne hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1
