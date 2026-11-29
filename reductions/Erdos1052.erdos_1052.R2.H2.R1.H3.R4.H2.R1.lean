import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4

/-!
For a squarefree seed, cancel its prime product from the balance equation.
Its primes contribute at most half the exponent plus a fixed constant to
the 2-adic valuation. The remaining primes must therefore supply a linear
total valuation. A sublinear count and a bounded average exclude this.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1

open scoped BigOperators

/-- After cancelling the squarefree factor, the number of remaining primes
grows sublinearly in the exponent, uniformly for each fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∀ k : ℕ, ∃ D : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      5 ≤ a → Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * c * ∏ p ∈ T, p →
      k * T.card ≤ a + D

/-- A uniform bound for the average of the shift valuations on the remaining
primes. The bound allows individual valuations to grow with the support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
      let F := (2 ^ a + 1).primeFactors
      5 ≤ a → Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F) →
      σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * c * ∏ p ∈ T, p →
      (∑ p ∈ T, (1 + p).factorization 2) ≤ M * (T.card + 1)

/-- For a prime equal to seven modulo eight, two is a square and minus one
is a nonsquare. The residue argument also appears in R2.H2.R1.H3.R2.H1.R1. -/
lemma seed_valuation {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) :
    (1 + p).factorization 2 ≤ 2 := by
  by_contra! h
  have h8 : 8 ∣ 1 + p := (pow_dvd_pow 2 h).trans (Nat.ordProj_dvd (1 + p) 2)
  have hr : p % 8 = 7 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr hr)
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have he : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  have hn := hs.pow a
  rw [he] at hn
  have := ZMod.exists_sq_eq_neg_one_iff.mp hn
  omega

/-- The primes at least sixteen cost four binary digits each in the seed
product, and contribute at most two each to the shift valuation. -/
lemma seed_sum (a : ℕ) (hs : Squarefree (2 ^ a + 1)) :
    2 * (∑ p ∈ (2 ^ a + 1).primeFactors, (1 + p).factorization 2) ≤ a + 65 := by
  classical
  let F := (2 ^ a + 1).primeFactors
  let L := F.filter (fun p => 16 ≤ p)
  have sub : L ⊆ F := Finset.filter_subset _ _
  have small : F \ L ⊆ Finset.range 16 := by
    intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_range.mpr (by
      by_contra! hh
      exact hn (Finset.mem_filter.mpr ⟨hm, hh⟩))
  have hc := Finset.card_le_card small
  rw [Finset.card_range] at hc
  have hlarge : (2 : ℕ) ^ (4 * L.card) ≤ 2 ^ (a + 1) := calc
    2 ^ (4 * L.card) = ∏ _p ∈ L, 16 := by simp [pow_mul]
    _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ ∏ p ∈ F, p := Nat.le_of_dvd (Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).pos) (Finset.prod_dvd_prod_of_subset L F _ sub)
    _ = 2 ^ a + 1 := Nat.prod_primeFactors_of_squarefree hs
    _ ≤ 2 ^ (a + 1) := by rw [pow_succ]; have := Nat.two_pow_pos a; omega
  have hlog : 4 * L.card ≤ a + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlarge
  have hsum : (∑ p ∈ F, (1 + p).factorization 2) ≤ ∑ _p ∈ F, 2 :=
    Finset.sum_le_sum fun p hp => seed_valuation (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hparts := Finset.card_sdiff_add_card_eq_card sub
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  change 2 * (∑ p ∈ F, (1 + p).factorization 2) ≤ a + 65
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4.H2 := by
  classical
  intro hcount havg c hc hpow hcard
  intro σ _
  obtain ⟨M, mean⟩ := havg c hc hpow hcard
  obtain ⟨D, count⟩ := hcount c hc hpow hcard (4 * M)
  apply (Set.finite_Iic (4 * σ.factorization 2 + D + 4 * M + 130)).subset
  rintro a ⟨ha, hcop, hsq, S, _, primes, sub, _, val, _, bal⟩
  let F := (2 ^ a + 1).primeFactors
  let T := S \ F
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∉ F := by
    intro p hp
    obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, hodd, hout⟩ := primes p hpS
    exact ⟨hpr, hodd, hout, hpF⟩
  have prodF : ∏ p ∈ F, p = 2 ^ a + 1 := Nat.prod_primeFactors_of_squarefree hsq
  have shifted := Finset.prod_sdiff (f := fun p : ℕ => 1 + p) sub
  have plain := Finset.prod_sdiff (f := fun p : ℕ => p) sub
  have cancel : σ * (∏ p ∈ F, (1 + p)) * (∏ p ∈ T, (1 + p)) =
      2 ^ (a + 1) * c * ∏ p ∈ T, p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a + 1)
    change (2 ^ a + 1) * σ * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * c * ∏ p ∈ S, p at bal
    rw [← shifted, ← plain, prodF] at bal
    exact (by linear_combination bal)
  have ht := mean a T ha hcop hsq hT cancel
  have hn := count a T ha hcop hsq hT cancel
  have hf := seed_sum a hsq
  have hsplit := Finset.sum_sdiff (f := fun p : ℕ => (1 + p).factorization 2) sub
  change (∑ p ∈ T, (1 + p).factorization 2) +
    (∑ p ∈ F, (1 + p).factorization 2) = _ at hsplit
  change 2 * (∑ p ∈ F, (1 + p).factorization 2) ≤ a + 65 at hf
  change σ.factorization 2 + (∑ p ∈ S, (1 + p).factorization 2) = a + 1 at val
  rw [Nat.mul_add, Nat.mul_one] at ht
  rw [Nat.mul_assoc] at hn
  change a ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R1
