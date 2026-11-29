import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H3.R1.H3
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n.
-- In this step 3 divides n exactly once and 4 divides a.
--
-- PROVED BELOW, no hypothesis needed (roots_in_kernel): if 4 divides a, a >= 10, 3 is not repeated,
-- every z in S is at least S.card + 3 and the product over S of (z + 1) / (z - 2 - S.card) is at
-- most 41/40, then every prime c = 2 mod 3 dividing 2^a + 1 is a repeated prime.
--
-- The ancestors use one constant, 2101/2097, and the condition z >= 128, for every case of
-- Graham's weight argument (master_gen in the ancestor R1.H2.R1.H1.R1).  Suppose a prime
-- c = 2 mod 3 outside S divides 2^a + 1.  Then c is simple, it is the only source of the factor 3
-- of n, and it is a root of its divisibility path (it divides 2^a + 1), so the leaf 3 has weight
-- (4/3)(1 + 1/c).  17 is not in S (its factor alone exceeds 41/40), hence a is not 4 mod 8 (17
-- would be a second source of 3), so 8 | a, 16 | c - 1 and c >= 113.  Then
--   1025/1024 * (4/3)(114/113) * (4/3)(16/15)(64/63) * 2048/2047 * 41/40 < 2
-- contradicts the balance equation for a >= 10.  Any constant below 1.0276 works.
--
-- H1 (OPEN, small kernel): the step when some repeated prime is below S.card + 3.
-- H2 (OPEN, dense kernel): the step when every repeated prime is at least S.card + 3 and the
--    product over S exceeds 41/40.
-- H3 (OPEN, sparse kernel): the step in the sparse region, where now every prime 2 mod 3 dividing
--    2^a + 1 is repeated.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H3_R1

/-- Graham's weight argument in a form that takes the weights as input.  n is unitary perfect,
S is its set of repeated odd primes, every z in S is at least S.card + 3, and the exponent of 2
is at least 10.  The weights β satisfy the two conditions of master_gen on the simple odd primes.
Then the balance equation forces the displayed product to be at least 2. -/
theorem pressure_bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hm : 10 ≤ n.factorization 2)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2 : ℚ) ≤ 1025 / 1024 * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  -- the balance equation with kernel supported on S
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 1 ≤ n.factorization z := fun z hz => by
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    exact ⟨Nat.prime_of_mem_primeFactors hzpf, hzS,
      (Nat.prime_of_mem_primeFactors hzpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hzpf)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℕ, K = ∏ z ∈ M, z ^ n.factorization z := ⟨_, rfl⟩
  obtain ⟨K', hK'd⟩ : ∃ K' : ℕ, K' = ∏ z ∈ M, (1 + z ^ n.factorization z) := ⟨_, rfl⟩
  rw [← hKd, ← hK'd] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    rw [hKd] at hd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hK0 : 0 < K := by
    rw [hKd]
    exact Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hB' : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      exact hB p a1 a2 a3
  have h4' : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ S → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c :=
    fun p hp c hc hcp _ hne => by
      obtain ⟨a1, a2, a3⟩ := (memP p).mp hp
      obtain ⟨b1, b2, b3⟩ := (memP c).mp hc
      exact h4 p a1 a2 a3 c b1 b2 b3 hcp hne
  obtain ⟨L, hLP, hLleaf, hpress⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK hK0 E β hB' h4'
  -- the leaves
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB' p hp).1]
  have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hNq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast hbig z hz
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have := hNq z hz
      exact div_nonneg (by linarith) (by linarith)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ x ∈ L.filter (fun x => (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le)
      (fun x hx => (hB' x (hLP (Finset.mem_filter.mp hx).1)).2)).trans ?_
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.nleaf_bound
      (fun z hz => ⟨((hS z).mp hz).1, hbig z hz⟩) _ (fun x hx => ?_)
    obtain ⟨hxL, hne⟩ := Finset.mem_filter.mp hx
    have hxP := hP x (hLP hxL)
    refine ⟨?_, hne, hLleaf x hxL⟩
    rcases hxP.1.eq_two_or_odd with h | h
    · exact absurd h hxP.2
    · omega
  have hmleaves : ∏ x ∈ L.filter (fun x => ¬ (x + 1) / 2 ^ (x + 1).factorization 2 ≠ 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound β _
      (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => ?_)
      (fun x hx => ⟨hβpos x (hLP (Finset.mem_filter.mp hx).1),
        (hB' x (hLP (Finset.mem_filter.mp hx).1)).2⟩) h1
    obtain ⟨hxL, hzd⟩ := Finset.mem_filter.mp hx
    have h1' : (x + 1) / 2 ^ (x + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (x + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(x + 1).factorization 2, hmul.symm⟩
  have hprodL : ∏ x ∈ L, β x ≤ (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hΛ0
    exact Finset.prod_nonneg fun x hx => (hβpos x (hLP (Finset.mem_filter.mp hx).1)).le
  -- the kernel ratio
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hX0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)) := by
    rw [hKd, hK'd]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ≤ (z : ℚ) ^ n.factorization z := by
        calc (z : ℚ) = (z : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hzpos : (0 : ℚ) < z := by linarith
      rw [div_le_iff₀ (by linarith)]
      have : 1 / (z : ℚ) * (z : ℚ) ^ n.factorization z ≥ 1 := by
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hzpos]
        linarith
      nlinarith
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    calc (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ (∏ z ∈ S, (1 + 1 / (z : ℚ))) * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hNq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
          field_simp
  -- the final inequality
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2' : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2'
    norm_num at this ⊢
    linarith
  have hB0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  calc (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) * ∏ x ∈ L, β x := hpress
    _ ≤ 1025 / 1024 * ((K' : ℚ) / K) *
        ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
          ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hT hX0) hprodL
          (Finset.prod_nonneg fun x hx => (hβpos x (hLP hx)).le)
          (mul_nonneg (by norm_num) hX0)
    _ = 1025 / 1024 * ((K' : ℚ) / K * (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
    _ ≤ 1025 / 1024 * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hB0) (by norm_num)

/-- The unique-source facts of the balance equation, stated for the simple odd primes of n. -/
theorem simple_facts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → c ∣ 2 ^ n.factorization 2 + 1 → c ∈ n.primeFactors) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      c ∣ p + 1 → c ∈ n.primeFactors) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      ∀ p' ∈ n.primeFactors, p' ≠ 2 → p' ∉ S → c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → c ∣ 2 ^ n.factorization 2 + 1 →
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      ¬ c * c ∣ p + 1) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  obtain ⟨P, hPd⟩ : ∃ P : Finset ℕ,
      P = (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : Finset ℕ,
      M = (n.primeFactors.erase 2).filter (fun r => r ∈ S) := ⟨_, rfl⟩
  rw [← hPd, ← hMd] at E
  have memP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    intro p
    rw [hPd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have memM : ∀ z, z ∈ M ↔ z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∈ S := by
    intro z
    rw [hMd, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors ((memP p).mp hp).1, ((memP p).mp hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ M, z ^ n.factorization z → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzpf, -, hzS⟩ := (memM z).mp hz
    rw [(Nat.prime_dvd_prime_iff_eq hc (Nat.prime_of_mem_primeFactors hzpf)).mp
      (hc.dvd_of_dvd_pow hcz)]
    exact hzS
  obtain ⟨F1, F2, F3, F4, -, F6, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcS hd
    exact ((memP c).mp (F2 c hc hc2 hcS hd)).1
  · intro c hc hc2 hcS p hp hp2 hpS hd
    exact ((memP c).mp (F1 c hc hc2 hcS p ((memP p).mpr ⟨hp, hp2, hpS⟩) hd)).1
  · intro c hc hc2 hcS p hp hp2 hpS p' hp' hp'2 hp'S hd hd'
    exact F3 c hc hc2 hcS p ((memP p).mpr ⟨hp, hp2, hpS⟩) p' ((memP p').mpr ⟨hp', hp'2, hp'S⟩)
      hd hd'
  · intro c hc hc2 hcS hd p hp hp2 hpS
    exact F4 c hc hc2 hcS hd p ((memP p).mpr ⟨hp, hp2, hpS⟩)
  · intro c hc hc2 hcS p hp hp2 hpS
    exact F6 c hc hc2 hcS p ((memP p).mpr ⟨hp, hp2, hpS⟩)

/-- If c is an odd prime dividing 2^m + 1 and 8 divides m, then 16 divides c - 1. -/
theorem sixteen_dvd_pred {c m : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (h8 : 8 ∣ m)
    (hd : c ∣ 2 ^ m + 1) : 16 ∣ c - 1 := by
  haveI : Fact c.Prime := ⟨hc⟩
  obtain ⟨k, rfl⟩ := h8
  have h0 : ((2 : ZMod c) ^ k) ^ 8 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ (8 * k) + 1) c).mpr hd
    push_cast at h
    rw [← pow_mul, mul_comm k 8]
    exact eq_neg_of_add_eq_zero_left h
  have h2ne : (2 : ZMod c) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod c) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h')
  have hne1 : (-1 : ZMod c) ≠ 1 := by
    intro h
    apply h2ne
    have t : (-1 : ZMod c) + 1 = 0 := by ring
    rw [h] at t
    calc (2 : ZMod c) = 1 + 1 := by norm_num
      _ = 0 := t
  have hnot : ¬ ((2 : ZMod c) ^ k) ^ 2 ^ 3 = 1 := by
    intro h
    have e : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [e, h0] at h
    exact hne1 h
  have hfin : ((2 : ZMod c) ^ k) ^ 2 ^ (3 + 1) = 1 := by
    have e : (2 : ℕ) ^ (3 + 1) = 8 * 2 := by norm_num
    rw [e, pow_mul, h0]
    norm_num
  have hord : orderOf ((2 : ZMod c) ^ k) = 2 ^ (3 + 1) := orderOf_eq_prime_pow hnot hfin
  have hx0 : (2 : ZMod c) ^ k ≠ 0 := pow_ne_zero _ h2ne
  have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hdiv
  norm_num at hdiv
  exact hdiv

/-- Graham's weight argument when 4 divides the exponent a of 2 and some prime c = 2 mod 3
outside S divides 2^a + 1: for sparse repeated odd primes (constant 41/40, with 3 and 17 not
repeated) the exponent of 2 is at most 9. -/
theorem root_sparse {n c : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h17S : 17 ∉ S) (h4m : padicValNat 2 n % 4 = 0)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2) (hcS : c ∉ S)
    (hcd : c ∣ 2 ^ padicValNat 2 n + 1)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  rw [← hfac] at hcd h4m
  obtain ⟨F1, F2, F3, F4, F5⟩ := simple_facts hn hS h2
  have hcn : c ∈ n.primeFactors := F1 c hc hc2 hcS hcd
  have h3c : 3 ∣ c + 1 := by omega
  -- c is the only simple prime with 3 dividing its successor, and 9 does not divide c + 1
  have huniq : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = c :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS c hcn hc2 hcS hd h3c
  have hroot : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ c ∣ p + 1 := F4 c hc hc2 hcS hcd
  have h9 : ¬ 3 * 3 ∣ c + 1 := F5 3 Nat.prime_three (by norm_num) h3S c hcn hc2 hcS
  -- 8 divides the exponent: otherwise 17 would be a second source of 3
  have h8 : 8 ∣ n.factorization 2 := by
    by_contra h8
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = 4 * k := ⟨n.factorization 2 / 4, by omega⟩
    have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
    have h17d : 17 ∣ 2 ^ n.factorization 2 + 1 := by
      have h := Odd.nat_add_dvd_pow_add_pow (2 ^ 4) 1 hkodd
      rw [one_pow, ← pow_mul, ← hk] at h
      exact h
    have h17n : 17 ∈ n.primeFactors := F1 17 (by norm_num) (by norm_num) h17S h17d
    have h17c : 17 = c := huniq 17 h17n (by norm_num) h17S (by norm_num)
    rw [← h17c] at h9
    exact h9 (by norm_num)
  have h16 : 16 ∣ c - 1 := sixteen_dvd_pred hc hc2 h8 hcd
  have hc113 : 113 ≤ c := by
    have h65 : c ≠ 65 := by
      intro h
      rw [h] at hc
      norm_num at hc
    have hc2' := hc.two_le
    omega
  -- the weights
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = 1 / (c : ℚ) := ⟨_, rfl⟩
  have hc0 : (0 : ℚ) < c := by exact_mod_cast hc.pos
  have hu0 : 0 < u := by
    rw [hu]
    positivity
  have hu1 : u ≤ 1 / 113 := by
    rw [hu]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hc113
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + u) else
      if p = c then 1 + u else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have hc3ne : c ≠ 3 := by omega
  have b3 : β 3 = 4 / 3 * (1 + u) := by rw [hβ, if_pos rfl]
  have bc : β c = 1 + u := by rw [hβ, if_neg hc3ne, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ c → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 hq => by rw [hβ, if_neg h3, if_neg hq]
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num) (by omega)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by omega)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by omega)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h3 : p = 3
      · rw [h3, b3]
        constructor
        · norm_num
          linarith
        · norm_num
          linarith
      · by_cases hq : p = c
        · rw [hq, bc, hu]
          exact ⟨le_rfl, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hc.two_le⟩
        · rw [bgen p h3 hq]
          exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
            (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS x _ _ _ hxp hne => by
      by_cases h3 : x = 3
      · rw [h3] at hxp ⊢
        have hpc : p = c := huniq p hp hp2 hpS hxp
        rw [hpc, bc, b3]
        norm_num
      · by_cases hq : x = c
        · rw [hq] at hxp
          exact absurd hxp (hroot p hp hp2 hpS)
        · exact absurd (bgen x h3 hq) hne)
    (by
      rw [b3, b7, b31, b127]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hu1 hΛ0, mul_nonneg hΛ0 hu0.le]

/-- In the sparse region with constant 41/40, 17 is not a repeated prime. -/
theorem seventeen_not_mem {S : Finset ℕ} (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40) : 17 ∉ S := by
  intro h17
  have hs : (S.card : ℚ) + 3 ≤ ((17 : ℕ) : ℚ) := by exact_mod_cast hbig 17 h17
  have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
  have hone : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := fun z hz => by
    have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ∏ z ∈ ({17} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr h17)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz
        rw [hz]
        exact (zero_le_one.trans (hone 17 h17)))
      (fun z hz _ => hone z hz)
  rw [Finset.prod_singleton] at hle
  have h := hle.trans hΛ
  have hpos : (0 : ℚ) < ((17 : ℕ) : ℚ) - 2 - (S.card : ℚ) := by
    push_cast at hs ⊢
    linarith
  rw [div_le_iff₀ hpos] at h
  push_cast at h hs
  linarith

/-- For 4 dividing the exponent a of 2 with a at least 10, 3 not repeated and sparse repeated
odd primes (constant 41/40): every prime c = 2 mod 3 dividing 2^a + 1 is a repeated prime. -/
theorem roots_in_kernel {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S)
    (h4m : padicValNat 2 n % 4 = 0) (hm : 10 ≤ padicValNat 2 n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40) :
    ∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S := by
  intro c hc hc3 hcd
  by_contra hcS
  have hc2 : c ≠ 2 := by
    intro h
    rw [h] at hcd
    have hpow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    exact absurd ((Nat.dvd_add_right hpow).mp hcd) (by norm_num)
  have := root_sparse hn hS h3S (seventeen_not_mem hbig hΛ) h4m hc hc2 hc3 hcS hcd hbig hΛ
  omega

-- Small kernel: some repeated odd prime is below S.card + 3.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n → 257 ∈ S →
    ¬ 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 257 ∧ 257 ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Dense kernel: every repeated odd prime is at least S.card + 3 and the product exceeds 41/40.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    41 / 40 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n → 257 ∈ S →
    ¬ 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 257 ∧ 257 ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- Sparse kernel: every prime 2 mod 3 dividing 2^a + 1 is a repeated prime.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40 →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n → 257 ∈ S →
    ¬ 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 257 ∧ 257 ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  refine ⟨max (max (max A1 A2) A3) 9, ?_⟩
  intro n hn S hS hcard _
  intros
  have h3v : n.factorization 3 = 1 := by assumption
  have h4m : padicValNat 2 n % 4 = 0 := by omega
  have h3S : 3 ∉ S := fun h => by
    have hsq := ((hS 3).mp h).2.2
    have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp hsq
    omega
  by_cases hbig : ∀ z ∈ S, S.card + 3 ≤ z
  · by_cases hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40
    · by_cases hm : padicValNat 2 n ≤ 9
      · exact hm.trans (le_max_right _ _)
      · have hroots := roots_in_kernel hn hS h3S h4m (by omega) hbig hΛ
        refine le_trans ?_ ((le_max_right (max A1 A2) A3).trans (le_max_left _ _))
        apply hA3 n hn S hS hcard hbig hΛ hroots <;> assumption
    · refine le_trans ?_ (((le_max_right A1 A2).trans (le_max_left _ _)).trans (le_max_left _ _))
      apply hA2 n hn S hS hcard hbig (not_le.mp hΛ) <;> assumption
  · have hsmall : ∃ z ∈ S, z < S.card + 3 := by
      by_contra hno
      apply hbig
      intro z hz
      by_contra hlt
      exact hno ⟨z, hz, by omega⟩
    refine le_trans ?_ (((le_max_left A1 A2).trans (le_max_left _ _)).trans (le_max_left _ _))
    apply hA1 n hn S hS hcard hsmall <;> assumption

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H3_R1
