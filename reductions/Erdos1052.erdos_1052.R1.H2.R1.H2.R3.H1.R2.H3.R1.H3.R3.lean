import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n.
-- In this step S is admissible (every z in S at least 128 and at least S.card + 3, product over S
-- of (z + 1) / (z - 2 - S.card) at most 2101/2097), 4 divides a, a >= 64, and 3 divides n once.
-- A simple prime p is a PARENT of the simple prime c when c divides p + 1; a simple prime that
-- divides neither 2^a + 1 nor z^e + 1 (z repeated) has exactly one parent.  The SUPPLIER of 3 is
-- its parent.
--
-- PROVED BELOW, no hypothesis needed, for every unitary perfect number of this step:
-- * roots_in_kernel: every prime c = 2 mod 3 dividing 2^a + 1 is a repeated prime.
-- * The supplier of 3 exists and is 5.  sparse_small_source gives a supplier w < 113; then
--   17, 53, 71, 89, 107 are out (9 | w + 1), 29 and 59 are out (5 | w + 1 and 3 | 5 + 1),
--   101 is out (17 | 102 and 9 | 18), and 11, 23, 41, 47, 83 lose to the weight bound
--   (supplier_small, supplier_three_seven, supplier_47).
-- * 7 divides n (supplier_five_no_seven).
-- All of these are Graham's weight argument (master_gen of the reduction R1.H2.R1.H1.R1, repeated
-- below as leaf_pressure, in the form pressure_bound that takes the weights as input) with the
-- weight of each leaf computed from the possible parents instead of the generic (c + 1)/(c - 1).
-- Example, supplier 11: the parent of 11 is 43 or at least 307, the parent of 43 at least 601, the
-- parent of 7 is 13 or at least 223, of 13 at least 103, of 31 is 61 or at least 433, of 61 at
-- least 487, of 127 at least 1777, and
--   1025/1024 * (112/75)(64/51)(256/243)(112/111) * 2048/2047 * 2101/2097 = 1.99875 < 2.
--
-- So the unitary perfect numbers of this step have 5 as a simple prime, every other simple prime
-- except 3 is 1 mod 3, and 7 divides n.  The two hypotheses are the step with these facts added,
-- split by whether 19 (the smallest possible parent of 5) divides n.
-- H1 (OPEN): 19 divides n.
-- H2 (OPEN): 19 does not divide n.
--
-- This file contains what my reduction R2 of the same step (pull request 71590) and the proofs of
-- its hypotheses H2 and H3 (pull requests 75210 and 74765) contain, in one file, plus the case
-- 7 not dividing n.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R3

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

/-- The supplier of 3 also supplies 7 and is at least 41 (in the step: 41 or 83). -/
theorem supplier_three_seven {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S) (h7S : 7 ∉ S)
    (hw : w ∈ n.primeFactors) (hw2 : w ≠ 2) (hwS : w ∉ S) (hw3 : 3 ∣ w + 1) (hw7 : 7 ∣ w + 1)
    (hw41 : 41 ≤ w) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, -, F3, -, -⟩ := simple_facts hn hS h2
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS w hw hw2 hwS hd hw3
  have huniq7 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 7 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 7 (by norm_num) (by norm_num) h7S p hp hp2 hpS w hw hw2 hwS hd hw7
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = ((w : ℚ) + 1) / ((w : ℚ) - 1) := ⟨_, rfl⟩
  have hr1 : r ≤ 21 / 20 := by
    rw [hr]
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 41) (b := w) (by norm_num) hw41
    norm_num at h ⊢
    linarith
  have hr0 : 1 ≤ r := by
    rw [hr]
    have hq1 : (41 : ℚ) ≤ w := by exact_mod_cast hw41
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * r else
      if p = 7 then 8 / 7 * r else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * r := by rw [hβ, if_pos rfl]
  have b7 : β 7 = 8 / 7 * r := by rw [hβ, if_neg (by norm_num), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h h' => by rw [hβ, if_neg h, if_neg h']
  have hw3ne : w ≠ 3 := by omega
  have hw7ne : w ≠ 7 := by omega
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num)]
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
      · by_cases h' : p = 7
        · rw [h', b7]
          constructor
          · norm_num
            linarith
          · norm_num
            linarith
        · rw [bgen p h h']
          exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpw : p = w := huniq3 p hp hp2 hpS hcp
        rw [hpw, bgen w hw3ne hw7ne, b3, ← hr]
        norm_num
      · by_cases h' : c = 7
        · rw [h'] at hcp ⊢
          have hpw : p = w := huniq7 p hp hp2 hpS hcp
          rw [hpw, bgen w hw3ne hw7ne, b7, ← hr]
          norm_num
        · exact absurd (bgen c h h') hne)
    (by
      rw [b3, b7, b31, b127]
      refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ hΛ0
  have hrr : r * r ≤ 441 / 400 := by nlinarith
  have hX : L * (r * r) ≤ 2101 / 2097 * (441 / 400) :=
    mul_le_mul hΛ hrr (by nlinarith) (by norm_num)
  have e : 1025 / 1024 * (L * (4 / 3 * r * (8 / 7 * r) * (16 / 15) * (64 / 63) * (2048 / 2047))) =
      1025 / 1024 * (4 / 3) * (8 / 7) * (16 / 15) * (64 / 63) * (2048 / 2047) * (L * (r * r)) := by
    ring
  rw [e] at key
  linarith

/-- The supplier of 3 is 47. -/
theorem supplier_47 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S)
    (hw : 47 ∈ n.primeFactors) (hwS : 47 ∉ S) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, -, F3, -, -⟩ := simple_facts hn hS h2
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 47 :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS 47 hw (by norm_num)
      hwS hd (by norm_num)
  have hparent : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 47 ∣ p + 1 → 751 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    obtain ⟨k, hk⟩ := hd
    have hk15 : k ≤ 15 := by omega
    obtain rfl : p = 47 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 47 * k - 1 + 1
    · exact absurd (huniq3 _ hp hp2 hpS h3p) (by omega)
    · interval_cases k <;> first
        | omega
        | exact absurd hpp (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = 6016 / 5875 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * b else
      if p = 47 then b else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * b := by rw [hβ, if_pos rfl]
  have b47 : β 47 = b := by rw [hβ, if_neg (by norm_num), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 47 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h h' => by rw [hβ, if_neg h, if_neg h']
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num) (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3, hb]
        constructor <;> norm_num
      · by_cases h' : p = 47
        · rw [h', b47, hb]
          constructor <;> norm_num
        · rw [bgen p h h']
          exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpw : p = 47 := huniq3 p hp hp2 hpS hcp
        rw [hpw, b47, b3]
        norm_num
      · by_cases h' : c = 47
        · rw [h'] at hcp ⊢
          have hp751 : 751 ≤ p := hparent p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 751) (b := p) (by norm_num) hp751
          rw [bgen p (by omega) (by omega), b47, hb]
          norm_num at hB ⊢
          linarith
        · exact absurd (bgen c h h') hne)
    (by
      rw [b3, b7, b31, b127, hb]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127, hb] at key
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ
  linarith

/-- The supplier of 3 is 11 or 23. -/
theorem supplier_small {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hsmall : ∀ c : ℕ, c < 128 → c ∉ S)
    (hw : w ∈ n.primeFactors) (hwS : w ∉ S) (hww : w = 11 ∨ w = 23)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, F2, F3, -, F5⟩ := simple_facts hn hS h2
  have hw2 : w ≠ 2 := by omega
  have hw3 : 3 ∣ w + 1 := by omega
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) (hsmall 3 (by norm_num)) p hp hp2 hpS
      w hw hw2 hwS hd hw3
  have no5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 5 ∣ p + 1 := by
    intro p hp hp2 hpS hd
    have h5n : 5 ∈ n.primeFactors :=
      F2 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) p hp hp2 hpS hd
    have h := huniq3 5 h5n (by norm_num) (hsmall 5 (by norm_num)) (by norm_num)
    omega
  have par13 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 13 ∣ p + 1 → 103 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 7 := by omega
    obtain rfl : p = 13 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 13 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 13 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par7 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 7 ∣ p + 1 → p = 13 ∨ 223 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 31 := by omega
    obtain rfl : p = 7 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 7 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 7 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · rcases (by omega : k = 14 ∨ k = 26 ∨ (k ≠ 14 ∧ k ≠ 26)) with rfl | rfl | hk
        · exact absurd (by norm_num : 7 * 7 ∣ 7 * 14 - 1 + 1)
            (F5 7 (by norm_num) (by norm_num) (hsmall 7 (by norm_num)) _ hp hp2 hpS)
        · have h13n : 13 ∈ n.primeFactors :=
            F2 13 (by norm_num) (by norm_num) (hsmall 13 (by norm_num)) _ hp hp2 hpS (by norm_num)
          have h := F3 7 (by norm_num) (by norm_num) (hsmall 7 (by norm_num)) _ hp hp2 hpS 13 h13n
            (by norm_num) (hsmall 13 (by norm_num)) hd' (by norm_num)
          omega
        · interval_cases k <;> first
            | omega
            | exact absurd hpp (by norm_num)
  have par61 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 61 ∣ p + 1 → 487 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 7 := by omega
    obtain rfl : p = 61 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 61 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 61 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par31 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 31 ∣ p + 1 → p = 61 ∨ 433 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 31 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 31 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 31 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par127 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 127 ∣ p + 1 → 1777 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 127 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 127 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 127 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par43 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 43 ∣ p + 1 → 601 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 43 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 43 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 43 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par11 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 11 ∣ p + 1 → p = 43 ∨ 307 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 27 := by omega
    obtain rfl : p = 11 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 11 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 11 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · rcases (by omega : k = 22 ∨ (k ≠ 22)) with rfl | hk
        · exact absurd (by norm_num : 11 * 11 ∣ 11 * 22 - 1 + 1)
            (F5 11 (by norm_num) (by norm_num) (hsmall 11 (by norm_num)) _ hp hp2 hpS)
        · interval_cases k <;> first
            | omega
            | exact absurd hpp (by norm_num)
  have par23 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 23 ∣ p + 1 → 367 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 15 := by omega
    obtain rfl : p = 23 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 23 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 23 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  obtain ⟨b3, hb3⟩ : ∃ b3 : ℚ, b3 = if w = 11 then 112 / 75 else 256 / 183 := ⟨_, rfl⟩
  have hb3lo : 4 / 3 ≤ b3 := by
    rw [hb3]
    split_ifs <;> norm_num
  have hb3hi : b3 ≤ 112 / 75 := by
    rw [hb3]
    split_ifs <;> norm_num
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then b3 else if p = 7 then 64 / 51 else if p = 11 then 28 / 25 else if p = 13 then 56 / 51 else if p = 23 then 64 / 61 else if p = 31 then 256 / 243 else if p = 43 then 77 / 75 else if p = 61 then 248 / 243 else if p = 127 then 112 / 111 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have bv3 : β 3 = b3 := by
    rw [hβ]
    norm_num
  have bv7 : β 7 = 64 / 51 := by
    rw [hβ]
    norm_num
  have bv11 : β 11 = 28 / 25 := by
    rw [hβ]
    norm_num
  have bv13 : β 13 = 56 / 51 := by
    rw [hβ]
    norm_num
  have bv23 : β 23 = 64 / 61 := by
    rw [hβ]
    norm_num
  have bv31 : β 31 = 256 / 243 := by
    rw [hβ]
    norm_num
  have bv43 : β 43 = 77 / 75 := by
    rw [hβ]
    norm_num
  have bv61 : β 61 = 248 / 243 := by
    rw [hβ]
    norm_num
  have bv127 : β 127 = 112 / 111 := by
    rw [hβ]
    norm_num
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → p ≠ 11 → p ≠ 13 → p ≠ 23 → p ≠ 31 → p ≠ 43 → p ≠ 61 → p ≠ 127 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h7 h11 h13 h23 h31 h43 h61 h127 => by
      rw [hβ, if_neg h3, if_neg h7, if_neg h11, if_neg h13, if_neg h23, if_neg h31, if_neg h43, if_neg h61, if_neg h127]
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases hsp : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 23 ∨ p = 31 ∨ p = 43 ∨ p = 61 ∨ p = 127
      · rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [bv3]
          constructor <;> norm_num <;> linarith
        · rw [bv7]
          constructor <;> norm_num
        · rw [bv11]
          constructor <;> norm_num
        · rw [bv13]
          constructor <;> norm_num
        · rw [bv23]
          constructor <;> norm_num
        · rw [bv31]
          constructor <;> norm_num
        · rw [bv43]
          constructor <;> norm_num
        · rw [bv61]
          constructor <;> norm_num
        · rw [bv127]
          constructor <;> norm_num
      · rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c hc _ _ hcp hne => by
      by_cases hsc : c = 3 ∨ c = 7 ∨ c = 11 ∨ c = 13 ∨ c = 23 ∨ c = 31 ∨ c = 43 ∨ c = 61 ∨ c = 127
      · rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hpw : p = w := huniq3 p hp hp2 hpS hcp
          rcases hww with h11 | h23
          · rw [hpw, h11, bv11, bv3, hb3, if_pos h11]
            norm_num
          · rw [hpw, h23, bv23, bv3, hb3, if_neg (by omega)]
            norm_num
        · rcases par7 p hp hp2 hpS hcp with rfl | hge
          · rw [bv13, bv7]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 223) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv7]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 112 / 111 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
            rw [e]
            linarith
        · rcases par11 p hp hp2 hpS hcp with rfl | hge
          · rw [bv43, bv11]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 307) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv11]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 154 / 153 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((11 : ℕ) : ℚ)) = 12 / 11 := by norm_num
            rw [e]
            linarith
        · have hge := par13 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 103) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv13]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 52 / 51 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((13 : ℕ) : ℚ)) = 14 / 13 := by norm_num
          rw [e]
          linarith
        · have hge := par23 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 367) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv23]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 184 / 183 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((23 : ℕ) : ℚ)) = 24 / 23 := by norm_num
          rw [e]
          linarith
        · rcases par31 p hp hp2 hpS hcp with rfl | hge
          · rw [bv61, bv31]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 433) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv31]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 217 / 216 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((31 : ℕ) : ℚ)) = 32 / 31 := by norm_num
            rw [e]
            linarith
        · have hge := par43 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 601) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv43]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 301 / 300 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((43 : ℕ) : ℚ)) = 44 / 43 := by norm_num
          rw [e]
          linarith
        · have hge := par61 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 487) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv61]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 244 / 243 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((61 : ℕ) : ℚ)) = 62 / 61 := by norm_num
          rw [e]
          linarith
        · have hge := par127 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 1777) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv127]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 889 / 888 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((127 : ℕ) : ℚ)) = 128 / 127 := by norm_num
          rw [e]
          linarith
      · exact absurd (bgen c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hne)
    (by
      rw [bv3, bv7, bv31, bv127]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [bv3, bv7, bv31, bv127] at key
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ
  have hX : L * b3 ≤ 2101 / 2097 * (112 / 75) := mul_le_mul hΛ hb3hi (by linarith) (by norm_num)
  have e : 1025 / 1024 * (L * (b3 * (64 / 51) * (256 / 243) * (112 / 111) * (2048 / 2047))) =
      1025 / 1024 * (64 / 51) * (256 / 243) * (112 / 111) * (2048 / 2047) * (L * b3) := by
    ring
  rw [e] at key
  linarith

/-- Admissible repeated set, the factor 3 supplied by the simple prime 5, and 7 not dividing n:
then a <= 9.  The path above 5 is bounded through the parents of 5, 19, 37 and 73: the parent of
5 is 19, 79 or at least 619; of 19 is 37 or at least 151; of 37 is 73 or at least 739; of 73 at
least 1459 (1021 would need 7).  So the leaf 3 carries at most (4/3)(6/5)(20/19)(38/37)(74/73)
(1460/1458) = 1280/729, the leaf 7 is absent, and
  1025/1024 * (1280/729)(16/15)(64/63) * 2048/2047 * 2101/2097 < 2. -/
theorem supplier_five_no_seven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hsmall : ∀ c : ℕ, c < 128 → c ∉ S)
    (hw : 5 ∈ n.primeFactors) (h7 : ¬ 7 ∣ n) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, F2, F3, -, F5⟩ := simple_facts hn hS h2
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 5 :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) (hsmall 3 (by norm_num)) p hp hp2 hpS
      5 hw (by norm_num) (hsmall 5 (by norm_num)) hd (by norm_num)
  have no7 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 7 ∣ p + 1 := fun p hp hp2 hpS hd =>
    h7 (Nat.dvd_of_mem_primeFactors
      (F2 7 (by norm_num) (by norm_num) (hsmall 7 (by norm_num)) p hp hp2 hpS hd))
  have nochild : ∀ q : ℕ, q.Prime → q < 128 → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ q ∣ p + 1 := by
    intro q hq hq128 hq2 hq5 hq3 p hp hp2 hpS hd
    have hqn : q ∈ n.primeFactors := F2 q hq hq2 (hsmall q hq128) p hp hp2 hpS hd
    exact hq5 (huniq3 q hqn hq2 (hsmall q hq128) hq3)
  have par73 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 73 ∣ p + 1 → 1459 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 19 := by omega
    obtain rfl : p = 73 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 73 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h7p : 7 ∣ 73 * k - 1 + 1
      · exact no7 _ hp hp2 hpS h7p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par37 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 37 ∣ p + 1 → p = 73 ∨ 739 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 19 := by omega
    obtain rfl : p = 37 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 37 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h7p : 7 ∣ 37 * k - 1 + 1
      · exact no7 _ hp hp2 hpS h7p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par19 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 19 ∣ p + 1 → p = 37 ∨ 151 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 7 := by omega
    obtain rfl : p = 19 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 19 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h7p : 7 ∣ 19 * k - 1 + 1
      · exact no7 _ hp hp2 hpS h7p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 5 ∣ p + 1 → p = 19 ∨ p = 79 ∨ 619 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 123 := by omega
    obtain rfl : p = 5 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 5 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h7p : 7 ∣ 5 * k - 1 + 1
      · exact no7 _ hp hp2 hpS h7p
      · rcases (by omega : k = 22 ∨ k = 40 ∨ k = 46 ∨ k = 76 ∨ k = 82 ∨ k = 88 ∨ k = 100 ∨ (k ≠ 22 ∧ k ≠ 40 ∧ k ≠ 46 ∧ k ≠ 76 ∧ k ≠ 82 ∧ k ≠ 88 ∧ k ≠ 100)) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk
        · exact nochild 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            _ hp hp2 hpS (by norm_num)
        · exact absurd (by norm_num : 5 * 5 ∣ 5 * 40 - 1 + 1)
            (F5 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) _ hp hp2 hpS)
        · exact nochild 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            _ hp hp2 hpS (by norm_num)
        · have h19n : 19 ∈ n.primeFactors :=
            F2 19 (by norm_num) (by norm_num) (hsmall 19 (by norm_num)) _ hp hp2 hpS (by norm_num)
          have h := F3 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) _ hp hp2 hpS 19 h19n
            (by norm_num) (hsmall 19 (by norm_num)) hd' (by norm_num)
          omega
        · exact nochild 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            _ hp hp2 hpS (by norm_num)
        · exact nochild 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            _ hp hp2 hpS (by norm_num)
        · exact absurd (by norm_num : 5 * 5 ∣ 5 * 100 - 1 + 1)
            (F5 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) _ hp hp2 hpS)
        · interval_cases k <;> first
            | omega
            | exact absurd hpp (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 1280 / 729 else if p = 5 then 320 / 243 else if p = 7 then 1 else if p = 19 then 800 / 729 else if p = 37 then 760 / 729 else if p = 73 then 740 / 729 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have bv3 : β 3 = 1280 / 729 := by
    rw [hβ]
    norm_num
  have bv5 : β 5 = 320 / 243 := by
    rw [hβ]
    norm_num
  have bv7 : β 7 = 1 := by
    rw [hβ]
    norm_num
  have bv19 : β 19 = 800 / 729 := by
    rw [hβ]
    norm_num
  have bv37 : β 37 = 760 / 729 := by
    rw [hβ]
    norm_num
  have bv73 : β 73 = 740 / 729 := by
    rw [hβ]
    norm_num
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 19 → p ≠ 37 → p ≠ 73 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h5 h7 h19 h37 h73 => by
      rw [hβ, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h37, if_neg h73]
  have bv31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have bv127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases hsp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 37 ∨ p = 73
      · rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [bv3]
          constructor <;> norm_num
        · rw [bv5]
          constructor <;> norm_num
        · exact absurd (Nat.dvd_of_mem_primeFactors hp) h7
        · rw [bv19]
          constructor <;> norm_num
        · rw [bv37]
          constructor <;> norm_num
        · rw [bv73]
          constructor <;> norm_num
      · rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B
          (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c hc _ _ hcp hne => by
      by_cases hsc : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 37 ∨ c = 73
      · rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl
        · have hpw : p = 5 := huniq3 p hp hp2 hpS hcp
          rw [hpw, bv5, bv3]
          norm_num
        · rcases par5 p hp hp2 hpS hcp with rfl | rfl | hge
          · rw [bv19, bv5]
            norm_num
          · rw [bgen 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), bv5]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 619) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv5]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 310 / 309 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((5 : ℕ) : ℚ)) = 6 / 5 := by norm_num
            rw [e]
            linarith
        · exact absurd (Nat.dvd_of_mem_primeFactors hc) h7
        · rcases par19 p hp hp2 hpS hcp with rfl | hge
          · rw [bv37, bv19]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 151) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv19]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 76 / 75 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((19 : ℕ) : ℚ)) = 20 / 19 := by norm_num
            rw [e]
            linarith
        · rcases par37 p hp hp2 hpS hcp with rfl | hge
          · rw [bv73, bv37]
            norm_num
          · have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 739) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv37]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 370 / 369 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((37 : ℕ) : ℚ)) = 38 / 37 := by norm_num
            rw [e]
            linarith
        · have hge := par73 p hp hp2 hpS hcp
          have hB := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti (a := 1459) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv73]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 730 / 729 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((73 : ℕ) : ℚ)) = 74 / 73 := by norm_num
          rw [e]
          linarith
      · exact absurd (bgen c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hne)
    (by
      rw [bv3, bv7, bv31, bv127]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
  rw [bv3, bv7, bv31, bv127] at key
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ
  linarith

-- 5 supplies the factor 3, 7 divides n, and 19 divides n.
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    5 ∈ n.primeFactors → 5 ∉ S →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 5) → 7 ∣ n → 19 ∣ n →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      (2^padicValNat 2 n+1).factorization z = 1 ∧
      ∃ p ∈ n.primeFactors.erase 2, p∉S ∧ n.factorization p = 1 ∧ z ∣ p+1 ∧ 4*z-1≤p) → padicValNat 2 n ≤ A₁

-- 5 supplies the factor 3, 7 divides n, and 19 does not divide n.
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    5 ∈ n.primeFactors → 5 ∉ S →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 5) → 7 ∣ n → ¬ 19 ∣ n →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      (2^padicValNat 2 n+1).factorization z = 1 ∧
      ∃ p ∈ n.primeFactors.erase 2, p∉S ∧ n.factorization p = 1 ∧ z ∣ p+1 ∧ 4*z-1≤p) → padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max (max A1 A2) 9, ?_⟩
  intro n hn hsq S hS hz hΛ
  intros
  have hbig : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz' => (hz z hz').2
  have hsmall : ∀ c : ℕ, c < 128 → c ∉ S := fun c hc h => by
    have := (hz c h).1
    omega
  have h3S := hsmall 3 (by norm_num)
  have h4m : padicValNat 2 n % 4 = 0 := by omega
  have hm : 10 ≤ padicValNat 2 n := by omega
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, F2, F3, -, F5⟩ := simple_facts hn hS h2n
  have hroots := roots_in_kernel hn hS h3S h4m hm hbig (hΛ.trans (by norm_num))
  obtain ⟨w, hw, hw2, hwS, hw3, hwlt⟩ :=
    sparse_small_source hn hS h3S hbig (hΛ.trans (by norm_num)) hm
  have hwp := Nat.prime_of_mem_primeFactors hw
  have hcases : w = 5 ∨ w = 11 ∨ w = 17 ∨ w = 23 ∨ w = 29 ∨ w = 41 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨
      w = 71 ∨ w = 83 ∨ w = 89 ∨ w = 101 ∨ w = 107 := by
    have hw2' := hwp.two_le
    clear hw hwS F2 F3 F5 hroots
    interval_cases w <;> first
      | omega
      | exact absurd hwp (by norm_num)
  have hrest : w ≠ 5 → padicValNat 2 n ≤ 9 := by
    intro hne
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact supplier_small hn hS hsmall hw hwS (Or.inl rfl) hbig hΛ
    · exact absurd (by norm_num : 3 * 3 ∣ 17 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 17 hw (by norm_num) hwS)
    · exact supplier_small hn hS hsmall hw hwS (Or.inr rfl) hbig hΛ
    · have h5n : 5 ∈ n.primeFactors :=
        F2 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) 29 hw (by norm_num) hwS (by norm_num)
      exact absurd (F3 3 Nat.prime_three (by norm_num) h3S 29 hw (by norm_num) hwS 5 h5n
        (by norm_num) (hsmall 5 (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    · exact supplier_three_seven hn hS h3S (hsmall 7 (by norm_num)) hw (by norm_num) hwS
        (by norm_num) (by norm_num) (by norm_num) hbig hΛ
    · exact supplier_47 hn hS h3S hw hwS hbig hΛ
    · exact absurd (by norm_num : 3 * 3 ∣ 53 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 53 hw (by norm_num) hwS)
    · have h5n : 5 ∈ n.primeFactors :=
        F2 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) 59 hw (by norm_num) hwS (by norm_num)
      exact absurd (F3 3 Nat.prime_three (by norm_num) h3S 59 hw (by norm_num) hwS 5 h5n
        (by norm_num) (hsmall 5 (by norm_num)) (by norm_num) (by norm_num)) (by norm_num)
    · exact absurd (by norm_num : 3 * 3 ∣ 71 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 71 hw (by norm_num) hwS)
    · exact supplier_three_seven hn hS h3S (hsmall 7 (by norm_num)) hw (by norm_num) hwS
        (by norm_num) (by norm_num) (by norm_num) hbig hΛ
    · exact absurd (by norm_num : 3 * 3 ∣ 89 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 89 hw (by norm_num) hwS)
    · have h17n : 17 ∈ n.primeFactors :=
        F2 17 (by norm_num) (by norm_num) (hsmall 17 (by norm_num)) 101 hw (by norm_num) hwS (by norm_num)
      exact absurd (by norm_num : 3 * 3 ∣ 17 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 17 h17n (by norm_num) (hsmall 17 (by norm_num)))
    · exact absurd (by norm_num : 3 * 3 ∣ 107 + 1)
        (F5 3 Nat.prime_three (by norm_num) h3S 107 hw (by norm_num) hwS)
  by_cases h5 : w = 5
  · rw [h5] at hw hwS
    have huniq : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 5 :=
      fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS 5 hw (by norm_num)
        hwS hd (by norm_num)
    by_cases h7 : 7 ∣ n
    · by_cases h19 : 19 ∣ n
      · refine le_trans ?_ ((le_max_left A1 A2).trans (le_max_left _ _))
        apply hA1 n hn hsq S hS hz hΛ hroots hw hwS huniq h7 h19 <;> assumption
      · refine le_trans ?_ ((le_max_right A1 A2).trans (le_max_left _ _))
        apply hA2 n hn hsq S hS hz hΛ hroots hw hwS huniq h7 h19 <;> assumption
    · exact (supplier_five_no_seven hn hS hsmall hw h7 hbig hΛ).trans (le_max_right _ _)
  · exact (hrest h5).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R3
