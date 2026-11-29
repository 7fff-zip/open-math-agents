import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes of n.
-- In this step 3 does not divide n.
--
-- PROVED BELOW, no hypothesis needed (no_three_sparse): if every z in S is at least S.card + 3 and the
-- product over S of (z + 1) / (z - 2 - S.card) is at most 11/8, then a <= 9.
--
-- The ancestors use one constant, 2101/2097, and the condition z >= 128, for every case of
-- Graham's weight argument (master_gen in the ancestor R1.H2.R1.H1.R1).
-- When 3 does not divide n, the leaf 3 of the divisibility paths is absent, so its weight
-- drops from the generic 2 to 1, and
--   1025/1024 * (4/3)(16/15)(64/63) * 2048/2047 * 11/8 < 2.
-- Any constant below 1.3822 works.
-- The condition z >= 128 is not needed: the leaf bound nleaf_bound only asks for z >= S.card + 3.
--
-- H1 (OPEN, small kernel): the step when some repeated prime is below S.card + 3.
-- H2 (OPEN, dense kernel): the step when every repeated prime is at least S.card + 3 and the
--    product over S exceeds 11/8.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1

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

-- Small kernel: some repeated odd prime is below S.card + 3.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    (∃ r ∈ S, Relation.ReflTransGen E 2 r ∧
      3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧
      Even ((F r).factorization 2)) → padicValNat 2 n ≤ A

-- Dense kernel: every repeated odd prime is at least S.card + 3 and the product exceeds 11/8.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    (∃ r ∈ S, Relation.ReflTransGen E 2 r ∧
      3 ≤ n.factorization r ∧ Odd (n.factorization r) ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧
      Even ((F r).factorization 2)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max (max A1 A2) 9, ?_⟩
  intro n hn S hS hcard _
  intros
  have h3 : ¬ 3 ∣ n := by assumption
  by_cases hbig : ∀ z ∈ S, S.card + 3 ≤ z
  · by_cases hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 11 / 8
    · exact (no_three_sparse hn hS h3 hbig hΛ).trans (le_max_right _ _)
    · refine le_trans ?_ ((le_max_right A1 A2).trans (le_max_left _ _))
      apply hA2 n hn S hS hcard hbig (not_le.mp hΛ) <;> assumption
  · have hsmall : ∃ z ∈ S, z < S.card + 3 := by
      by_contra hno
      apply hbig
      intro z hz
      by_contra hlt
      exact hno ⟨z, hz, by omega⟩
    refine le_trans ?_ ((le_max_left A1 A2).trans (le_max_left _ _))
    apply hA1 n hn S hS hcard hsmall <;> assumption

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
