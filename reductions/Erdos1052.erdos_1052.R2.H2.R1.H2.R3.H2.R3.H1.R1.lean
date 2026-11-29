import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1
-- Credit: @jannces
-- Proved in main: primes p in S' with p = 2 mod 3 number at most j - 1 (3-adic ledger), and
-- primes p in S' such that 1 + p has a prime factor q >= 5 with q = 2 mod 3 inject into those
-- (closure of S' plus squarefreeness of the product of S'). What is left: Mersenne primes of S'
-- (H1) and primes p of S' with 1 + p not a power of 2, all odd prime factors of 1 + p being 1 mod 3 (H2).

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1

def H1 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      (S'.filter (fun p => (1 + p).primeFactors = {2})).card ≤ M

def H2 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      (S'.filter (fun p => (∀ q ∈ (1 + p).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        (1 + p).primeFactors ≠ {2})).card ≤ M

theorem three_count (a k₀ j : ℕ) (S' : Finset ℕ) (ha : Odd a)
    (hS : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (heq : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    (S'.filter (fun p => p % 3 = 2)).card + 1 ≤ j := by
  set A := S'.filter (fun p => p % 3 = 2)
  have h3a : 3 ∣ 2 ^ a + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 ha
    simpa using this
  have hA : 3 ^ A.card ∣ ∏ p ∈ S', (1 + p) := by
    have h1 : 3 ^ A.card ∣ ∏ p ∈ A, (1 + p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      simp only [A, Finset.mem_filter] at hp
      omega
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hdiv : 3 ^ (A.card + 1) ∣ 3 ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by
    rw [pow_succ, mul_comm (3 ^ A.card) 3, show 3 ^ j * (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p)
      = (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) by rw [heq]; ring]
    exact mul_dvd_mul h3a hA
  have hcop : Nat.Coprime (3 ^ (A.card + 1)) (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (hS p hp).2.2.symm
  have := hcop.dvd_of_dvd_mul_right hdiv
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this

theorem sq_not_dvd (S' : Finset ℕ) (hS : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (q : ℕ) (hq : q.Prime)
    (h : q ^ 2 ∣ ∏ p ∈ S', p) : False := by
  have hq1 : q ∣ ∏ p ∈ S', p := (dvd_pow_self q two_ne_zero).trans h
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hq1
  have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hS r hr).1).1 hqr
  subst hqr'
  rw [← Finset.mul_prod_erase _ _ hr, pow_two] at h
  have h2 : q ∣ ∏ p ∈ S'.erase q, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
  obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
  have hs' := Finset.mem_erase.1 hs
  exact hs'.1 ((Nat.prime_dvd_prime_iff_eq hq (hS s hs'.2).1).1 hqs).symm

theorem b2_le (a k₀ j : ℕ) (S' : Finset ℕ)
    (hS : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (heq : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    (S'.filter (fun p => ∃ q ∈ (1 + p).primeFactors, 5 ≤ q ∧ q % 3 = 2)).card ≤
      (S'.filter (fun p => p % 3 = 2)).card := by
  classical
  let f : ℕ → ℕ := fun p => if h : ∃ q ∈ (1 + p).primeFactors, 5 ≤ q ∧ q % 3 = 2 then h.choose else 0
  have hf : ∀ p, (∃ q ∈ (1 + p).primeFactors, 5 ≤ q ∧ q % 3 = 2) →
      f p ∈ (1 + p).primeFactors ∧ 5 ≤ f p ∧ f p % 3 = 2 := by
    intro p hp
    simp only [f, dif_pos hp]
    exact hp.choose_spec
  have hclos : ∀ p ∈ S', ∀ q, q.Prime → 5 ≤ q → q ∣ 1 + p → q ∈ S' := by
    intro p hp q hq hq5 hqd
    have h1 : q ∣ 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p := by
      rw [← heq]
      exact Dvd.dvd.mul_left (hqd.trans (Finset.dvd_prod_of_mem _ hp)) _
    rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h); omega
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h); omega
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hS r hr).1).1 hqr]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    obtain ⟨h1, h2, h3⟩ := hf p hp'.2
    rw [Nat.mem_primeFactors] at h1
    exact Finset.mem_filter.2 ⟨hclos p hp'.1 _ h1.1 h2 h1.2.1, h3⟩
  · intro p hp p' hp' hpp
    by_contra hne
    have hp1 := Finset.mem_filter.1 hp
    have hp1' := Finset.mem_filter.1 hp'
    obtain ⟨h1, h2, h3⟩ := hf p hp1.2
    obtain ⟨h1', h2', h3'⟩ := hf p' hp1'.2
    rw [Nat.mem_primeFactors] at h1 h1'
    set q := f p
    rw [← hpp] at h1'
    have hdvd : q ^ 2 ∣ ∏ p ∈ S', (1 + p) := by
      rw [← Finset.mul_prod_erase _ _ hp1.1,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hne, hp1'.1⟩), pow_two, ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul h1.2.1 h1'.2.1) _
    have hdvd2 : q ^ 2 ∣ 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p := by
      rw [← heq]; exact Dvd.dvd.mul_left hdvd _
    have hcop : Nat.Coprime (q ^ 2) (2 ^ (a + 1 - k₀) * 3 ^ j) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes h1.1 Nat.prime_two).2 (by omega)
      · apply Nat.Coprime.pow_right
        exact (Nat.coprime_primes h1.1 Nat.prime_three).2 (by omega)
    exact sq_not_dvd S' hS q h1.1 (hcop.dvd_of_dvd_mul_left hdvd2)

theorem cover (S' G1 G2 A B2 : Finset ℕ)
    (hG1 : G1 = S'.filter (fun p => (1 + p).primeFactors = {2}))
    (hG2 : G2 = S'.filter (fun p => (∀ q ∈ (1 + p).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        (1 + p).primeFactors ≠ {2}))
    (hA : A = S'.filter (fun p => p % 3 = 2))
    (hB2 : B2 = S'.filter (fun p => ∃ q ∈ (1 + p).primeFactors, 5 ≤ q ∧ q % 3 = 2)) :
    S'.card ≤ G1.card + G2.card + A.card + B2.card := by
  have hsub : S' ⊆ G1 ∪ G2 ∪ (A ∪ B2) := by
    intro p hp
    subst hG1 hG2 hA hB2
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hall : ∀ q ∈ (1 + p).primeFactors, q = 2 ∨ q % 3 = 1
    · by_cases h2 : (1 + p).primeFactors = {2}
      · exact Or.inl (Or.inl ⟨hp, h2⟩)
      · exact Or.inl (Or.inr ⟨hp, hall, h2⟩)
    · push_neg at hall
      obtain ⟨q, hq, hq2, hq1⟩ := hall
      have hq' := Nat.mem_primeFactors.1 hq
      by_cases hq3 : q = 3
      · subst hq3
        have := hq'.2.1
        exact Or.inr (Or.inl ⟨hp, by omega⟩)
      · have h3 : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq'.1).1 h).symm
        have h4 : q ≠ 4 := by rintro rfl; exact absurd hq'.1 (by decide)
        have h2 := hq'.1.two_le
        exact Or.inr (Or.inr ⟨hp, q, hq, by omega, by omega⟩)
  have c1 := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (G1 ∪ G2) (A ∪ B2)
  have u2 := Finset.card_union_le G1 G2
  have u3 := Finset.card_union_le A B2
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro h1 h2 k₀ j hk hj hlt hratio
  obtain ⟨M1, hM1⟩ := h1 k₀ j hk hj hlt hratio
  obtain ⟨M2, hM2⟩ := h2 k₀ j hk hj hlt hratio
  refine ⟨M1 + M2 + 2 * j, ?_⟩
  intro a S' hka hodd h3 hsq hc1 hc2 hS hD heq
  have e1 := hM1 a S' hka hodd h3 hsq hc1 hc2 hS hD heq
  have e2 := hM2 a S' hka hodd h3 hsq hc1 hc2 hS hD heq
  have e3 := three_count a k₀ j S' hodd hS heq
  have e4 := b2_le a k₀ j S' hS heq
  have hc := cover S' _ _ _ _ rfl rfl rfl rfl
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1
