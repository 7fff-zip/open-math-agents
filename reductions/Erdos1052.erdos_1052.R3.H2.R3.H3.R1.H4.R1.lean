import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1

/-!
Write the exponent of two in n as a = 2^k * m with m odd. For every divisor d of m,
the number 2^(2^k * d) + 1 divides 2^a + 1 and hence divides n. Taking d = 1
detects the Fermat index k. Taking d to be a prime or a prime power detects the
support and multiplicities of m. Bounds on these data bound a by prime factorization.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1

/-- Only bounded Fermat indices occur among divisors of unitary perfect numbers. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ (2 ^ k) + 1 ∣ n → k ≤ K

/-- At a fixed Fermat index, only finitely many odd prime indices give divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ S : Finset ℕ, ∀ n q : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    q.Prime → Odd q → 2 ^ (2 ^ k * q) + 1 ∣ n → q ∈ S

/-- For each fixed odd prime, some height in its divisibility chain is excluded. -/
def H3 : Prop :=
  ∀ k q : ℕ, q.Prime → Odd q → ∃ j : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ¬ (2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n)

lemma divisor_at_odd_index {k m d n : ℕ} (hm : Odd m) (hd : d ∣ m)
    (h : 2 ^ (2 ^ k * m) + 1 ∣ n) : 2 ^ (2 ^ k * d) + 1 ∣ n := by
  obtain ⟨t, rfl⟩ := hd
  have ht := (Nat.odd_mul.mp hm).2
  apply dvd_trans _ h
  simpa only [← Nat.mul_assoc, pow_mul, one_pow] using
    ht.nat_add_dvd_pow_add_pow (2 ^ (2 ^ k * d)) 1

lemma odd_part_bound (h2 : H2) (h3 : H3) (k : ℕ) :
    ∃ M : ℕ, ∀ n m : ℕ, 0 < n →
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
      Odd m → 2 ^ (2 ^ k * m) + 1 ∣ n → m ≤ M := by
  classical
  obtain ⟨S, hS⟩ := h2 k
  choose! cutoff hcutoff using h3 k
  let weight (q : ℕ) := (q + 1) ^ cutoff q
  refine ⟨∏ q ∈ S, weight q, ?_⟩
  intro n m hn hprod hm hseed
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have odd_prime (q : ℕ) (hq : q ∈ m.primeFactors) : Odd q := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.odd_mul.mp (ht ▸ hm)).1
  have hsub : m.primeFactors ⊆ S := by
    intro q hq
    exact hS n q hn hprod (Nat.prime_of_mem_primeFactors hq) (odd_prime q hq)
      (divisor_at_odd_index hm (Nat.dvd_of_mem_primeFactors hq) hseed)
  have hexp (q : ℕ) (hq : q ∈ m.primeFactors) : m.factorization q ≤ cutoff q := by
    have hp := Nat.prime_of_mem_primeFactors hq
    by_contra! hlt
    have hd := (hp.pow_dvd_iff_le_factorization hm0).mpr hlt
    exact hcutoff q hp (odd_prime q hq) n hn hprod (divisor_at_odd_index hm hd hseed)
  calc
    m = ∏ q ∈ m.primeFactors, q ^ m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm0
    _ ≤ ∏ q ∈ m.primeFactors, weight q := by
      apply Finset.prod_le_prod'
      intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) (hexp q hq))
    _ ≤ ∏ q ∈ S, weight q := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
      intro q _ _
      exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos q) _)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1.H4 := by
  classical
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h1
  choose M hM using odd_part_bound h2 h3
  let bound := (Finset.range (K + 1)).sup fun k => 2 ^ k * M k
  refine ⟨bound + 1, ?_⟩
  intro n hn hprod ha hpartition hseed _
  obtain ⟨k, m, hm, hfactor⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization 2 ≠ 0)
  have hd := hseed.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))
  rw [hfactor] at hd
  have hfermat : 2 ^ (2 ^ k) + 1 ∣ n := by
    simpa using divisor_at_odd_index hm (one_dvd m) hd
  have hk := hK n k hn hprod hfermat
  have hle : n.factorization 2 ≤ bound := calc
    n.factorization 2 = 2 ^ k * m := hfactor
    _ ≤ 2 ^ k * M k := Nat.mul_le_mul_left _ (hM k n m hn hprod hm hd)
    _ ≤ bound := Finset.le_sup (f := fun i => 2 ^ i * M i) (Finset.mem_range.mpr (by omega))
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1
