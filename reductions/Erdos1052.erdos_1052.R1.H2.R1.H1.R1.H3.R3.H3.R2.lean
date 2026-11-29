import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n.
-- In this step 4 divides a, and S has at least two elements and is not admissible.
--
-- The ancestors use one constant, 2101/2097, and the condition z >= 128, for every case of
-- Graham's weight argument (master_gen of the reduction R1.H2.R1.H1.R1, repeated below as
-- leaf_pressure).  With a case-specific weight at the leaf 3 the argument reaches further.
-- Call S SPARSE WITH CONSTANT C when every z in S is at least S.card + 3 and the product over S
-- of (z + 1) / (z - 2 - S.card) is at most C.
--
-- PROVED BELOW, no hypothesis needed.
-- * no_three_sparse: 3 not dividing n and S sparse with constant 11/8 give a <= 9.  (The leaf 3
--   is absent, weight 1.)
-- * roots_in_kernel: 4 | a, a >= 10, 3 not repeated and S sparse with constant 41/40 force every
--   prime c = 2 mod 3 dividing 2^a + 1 into S.  (Otherwise c is the simple root supplying the
--   factor 3, c >= 113, weight (4/3)(1 + 1/c).)
-- * sparse_small_source: a >= 10, 3 not repeated and S sparse with constant 56/55 give a simple
--   prime w < 113 with 3 dividing w + 1.  (Weight 4/3 without a simple supplier, at most
--   (4/3)(114/112) with a supplier at least 113.)
-- In each case the product of 1025/1024, the weights of 3, 7, 31, 127, 2048/2047 and the constant
-- is below 2, against the balance equation.
--
-- H1 (OPEN): small kernel, some repeated prime below S.card + 3.
-- H2 (OPEN): 3 does not divide n and the product exceeds 11/8.
-- H3 (OPEN): 3 divides n and the product exceeds 41/40.
-- H4 (OPEN): 3 divides n, S sparse with constant 41/40, a >= 10: every prime 2 mod 3 dividing
--    2^a + 1 is repeated, and if the product is at most 56/55 a simple prime below 113 supplies
--    the factor 3.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2

/-- The pressure inequality of Graham's weight argument, with the weights as input.  This is
master_gen of the reduction R1.H2.R1.H1.R1 (by @adammcarter), repeated here with its helper
lemmas taken from R1.H2.R1, so that the file depends only on that common ancestor. -/
theorem leaf_pressure {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  obtain ⟨g, hg⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step hc.1.two_le (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac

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
    leaf_pressure hP hK hK0 E β hB' h4'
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

/-- A unitary perfect number coprime to 3 whose repeated odd primes are sparse (constant 11/8)
has exponent of 2 at most 9. -/
theorem no_three_sparse {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : ¬ 3 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 11 / 8) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 1 := by rw [hβ, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h => by rw [hβ, if_neg h]
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num)]
    norm_num
  have hne3 : ∀ p ∈ n.primeFactors, p ≠ 3 := fun p hp h => by
    rw [h] at hp
    exact h3 (Nat.dvd_of_mem_primeFactors hp)
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      rw [bgen p (hne3 p hp)]
      exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
        (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p _ _ _ c hc _ _ _ hne => absurd (bgen c (hne3 c hc)) hne)
    (by
      rw [b3, b7, b31, b127]
      norm_num)
  rw [b3, b7, b31, b127] at key
  linarith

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

/-- If 3 is not repeated and no simple prime p has 3 dividing p + 1, then for sparse repeated
odd primes (constant 29/28) the exponent of 2 is at most 9. -/
theorem nosource_sparse {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hno : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 3 ∣ p + 1)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 29 / 28) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 := by rw [hβ, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h => by rw [hβ, if_neg h]
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3]
        constructor <;> norm_num
      · rw [bgen p h]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
          (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp
        exact absurd hcp (hno p hp hp2 hpS)
      · exact absurd (bgen c h) hne)
    (by
      rw [b3, b7, b31, b127]
      norm_num)
  rw [b3, b7, b31, b127] at key
  linarith

/-- If 3 is not repeated and some simple prime q at least 113 has 3 dividing q + 1, then for
sparse repeated odd primes (constant 56/55) the exponent of 2 is at most 9. -/
theorem source_sparse {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hqS : q ∉ S) (hq3 : 3 ∣ q + 1) (hq113 : 113 ≤ q)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, -, F3, -, -⟩ := simple_facts hn hS h2
  have huniq : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = q :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS q hq hq2 hqS hd hq3
  obtain ⟨w, hw⟩ : ∃ w : ℚ, w = ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, rfl⟩
  have hw1 : w ≤ 57 / 56 := by
    rw [hw]
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 113) (b := q) (by norm_num) hq113
    norm_num at h ⊢
    linarith
  have hw0 : 1 ≤ w := by
    rw [hw]
    have hq1 : (113 : ℚ) ≤ q := by exact_mod_cast hq113
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * w else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * w := by rw [hβ, if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h => by rw [hβ, if_neg h]
  have hq3ne : q ≠ 3 := by omega
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3]
        constructor
        · norm_num
          linarith
        · norm_num
          linarith
      · rw [bgen p h]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
          (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpq : p = q := huniq p hp hp2 hpS hcp
        rw [hpq, bgen q hq3ne, b3, ← hw]
        norm_num
      · exact absurd (bgen c h) hne)
    (by
      rw [b3, b7, b31, b127]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hw1 hΛ0, mul_nonneg hΛ0 (by linarith : (0 : ℚ) ≤ w)]

/-- In the sparse region with constant 56/55 and exponent of 2 at least 10, with 3 not repeated,
the factor 3 of n is supplied by a simple prime below 113. -/
theorem sparse_small_source {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55)
    (hm : 10 ≤ padicValNat 2 n) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ 3 ∣ q + 1 ∧ q < 113 := by
  by_contra hnone
  by_cases hex : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ 3 ∣ q + 1
  · obtain ⟨q, hq, hq2, hqS, hq3⟩ := hex
    have hq113 : 113 ≤ q := by
      by_contra hlt
      exact hnone ⟨q, hq, hq2, hqS, hq3, by omega⟩
    have := source_sparse hn hS h3S hq hq2 hqS hq3 hq113 hbig hΛ
    omega
  · have hno : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 3 ∣ p + 1 :=
      fun p hp hp2 hpS hd => hex ⟨p, hp, hp2, hpS, hd⟩
    have := nosource_sparse hn hS hno hbig (hΛ.trans (by norm_num))
    omega

-- Small kernel: some repeated odd prime is below S.card + 3.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

-- 3 does not divide n: the product exceeds 11/8.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

-- 3 divides n: the product exceeds 41/40.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    41 / 40 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    3 ∣ n →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

-- 3 divides n, sparse with constant 41/40, exponent at least 10: the two structure facts.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40 →
    3 ∣ n → 10 ≤ padicValNat 2 n →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
      ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  obtain ⟨A4, hA4⟩ := h4
  refine ⟨max (max (max (max A1 A2) A3) A4) 9, ?_⟩
  intro n hn S hS hcard _ hge hdv hcount hn3 hn5 hq
  by_cases hm : padicValNat 2 n ≤ 9
  · exact hm.trans (le_max_right _ _)
  by_cases hbig : ∀ z ∈ S, S.card + 3 ≤ z
  · have h3S : 3 ∉ S := fun h => by
      have := hbig 3 h
      omega
    by_cases h3n : 3 ∣ n
    · by_cases hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 41 / 40
      · have hroots := roots_in_kernel hn hS h3S (by omega) (by omega) hbig hΛ
        have hsrc : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
            ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113 :=
          fun h56 => sparse_small_source hn hS h3S hbig h56 (by omega)
        exact (hA4 n hn S hS hcard hbig hΛ h3n (by omega) hroots hsrc hge hdv hcount hn3 hn5
          hq).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (hA3 n hn S hS hcard hbig (not_le.mp hΛ) h3n hge hdv hcount hn3 hn5 hq).trans
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · by_cases hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 11 / 8
      · exact absurd (no_three_sparse hn hS h3n hbig hΛ) hm
      · exact (hA2 n hn S hS hcard hbig (not_le.mp hΛ) h3n hge hdv hcount hn3 hn5 hq).trans
          ((((le_max_right A1 A2).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
            (le_max_left _ _))
  · have hsmall : ∃ z ∈ S, z < S.card + 3 := by
      by_contra hno
      apply hbig
      intro z hz
      by_contra hlt
      exact hno ⟨z, hz, by omega⟩
    exact (hA1 n hn S hS hcard hsmall hge hdv hcount hn3 hn5 hq).trans
      ((((le_max_left A1 A2).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
        (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2
