import OMAStatements.S_oeis_a076964

/-!
# Proof of OEIS A076964

We prove `OMA.S_oeis_a076964.main`: `a 2 = 9`, and for all `n >= 2`, `a (n + 1)` equals the
smallest positive integer `M (a n)` with `a n` divisors (OEIS A005179).

## Proof overview
1. **Structural properties of `M D`**: Every `M D` is supported on an initial segment of primes
   with antitone exponents. We prove a splitting lemma (`M_split`), an unmerged-prime lower bound
   (`M_unmB`), an upper bound on the largest exponent (`M_e0_le`), and an elementary Chebyshev
   upper bound `p s <= 2 * s * (Nat.log 2 s + 4)` (`p_le_chebyshev`).
2. **Self-sustaining invariant (`Inv D`)**: For `D` satisfying `Inv D` (antitone exponents, at
   least 242 prime factors, a threshold index `t` with `4 * t <= r`, `20 <= p t`, `e_0 < p t`,
   Chebyshev headroom below `2 ^ (p t)`, and tail exponent sum `>= 4 * r`), we prove
   `Inv_step : Inv D -> D | M D /\ Inv (M D)`.
3. **Finite base cases (`n = 2..8`)**: We compute `a 2 = 9`, `a 3 = 36`, `a 4 = 1260`,
   `a 5 = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13`, and `a 6 = M (a 5)`, derive unmerged-prime bounds
   for `a 7 = M (a 6)`, and establish `a 8 = M (a 7)` and `Inv (a 8)` with threshold `t = 55`.
   Induction via `Inv_step` then gives `a (n + 1) = M (a n)` for all `n >= 2`.
-/

namespace P
open Finset
open OMA.S_oeis_a076964 (a)

/-- The `i`-th prime (0-indexed: `p 0 = 2, p 1 = 3, ...`). -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma pP (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma pSM : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma pPos (i : ℕ) : 0 < p i := (pP i).pos

lemma p2 (i : ℕ) : 2 ≤ p i := (pP i).two_le

lemma p0 : p 0 = 2 := Nat.nth_prime_zero_eq_two

lemma p1 : p 1 = 3 := Nat.nth_prime_one_eq_three

/-- Helper to evaluate `p i = q` for concrete small primes. -/
lemma p_eq_of_count {i q : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = i) : p i = q := by
  rw [← hc]; exact Nat.nth_count hq

lemma p2_ : p 2 = 5 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p3 : p 3 = 7 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p4 : p 4 = 11 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)

lemma p_ge_two_mul_add_three (i : ℕ) (hi : 4 ≤ i) : 2 * i + 3 ≤ p i := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have : k = 3 := by omega
      subst this; rw [p4]
    · have h1 : 2 * k + 3 ≤ p k := ih (by omega)
      have hlt : p k < p (k + 1) := pSM (Nat.lt_succ_self k)
      have hodd1 : Odd (p k) := (pP k).odd_of_ne_two (by
        have := pSM (show 0 < k by omega); rw [p0] at this; omega)
      have hodd2 : Odd (p (k + 1)) := (pP (k + 1)).odd_of_ne_two (by
        have := pSM (Nat.succ_pos k); rw [p0] at this; omega)
      rcases hodd1 with ⟨a, ha⟩
      rcases hodd2 with ⟨b, hb⟩
      omega

lemma p_ge_two_mul_add_one (i : ℕ) (hi : 1 ≤ i) : 2 * i + 1 ≤ p i := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [p1]
    · have h1 : 2 * k + 1 ≤ p k := ih (by omega)
      have hlt : p k < p (k + 1) := pSM (Nat.lt_succ_self k)
      have hodd1 : Odd (p k) := (pP k).odd_of_ne_two (by
        have := pSM (Nat.pos_of_ne_zero hk); rw [p0] at this; omega)
      have hodd2 : Odd (p (k + 1)) := (pP (k + 1)).odd_of_ne_two (by
        have := pSM (Nat.succ_pos k); rw [p0] at this; omega)
      rcases hodd1 with ⟨a, ha⟩
      rcases hodd2 with ⟨b, hb⟩
      omega

lemma p_count_le (N s : ℕ) (h : N < p s) :
    ((Finset.Icc 1 N).filter Nat.Prime).card ≤ s := by
  have hsub : ((Finset.Icc 1 N).filter Nat.Prime) ⊆ (range s).image p := by
    intro q hq
    simp only [mem_filter, Finset.mem_Icc] at hq
    rw [mem_image]
    refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hq.2⟩
    rw [mem_range]
    by_contra hge
    have hge' : s ≤ Nat.count Nat.Prime q := Nat.le_of_not_lt hge
    have hle : p s ≤ p (Nat.count Nat.Prime q) := pSM.monotone hge'
    have hcnt : p (Nat.count Nat.Prime q) = q := Nat.nth_count hq.2
    omega
  calc ((Finset.Icc 1 N).filter Nat.Prime).card
      ≤ ((range s).image p).card := card_le_card hsub
    _ ≤ (range s).card := Finset.card_image_le
    _ = s := card_range s

lemma pow_four_le_choose (N : ℕ) : 4 ^ N ≤ (2 * N + 1) * Nat.choose (2 * N) N := by
  have hsum : ∑ k ∈ range (2 * N + 1), Nat.choose (2 * N) k = 2 ^ (2 * N) :=
    Nat.sum_range_choose (2 * N)
  have h4 : 4 ^ N = 2 ^ (2 * N) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← hsum]
  calc ∑ k ∈ range (2 * N + 1), Nat.choose (2 * N) k
      ≤ ∑ _k ∈ range (2 * N + 1), Nat.choose (2 * N) N := by
        refine sum_le_sum fun k _ => ?_
        simpa [Nat.mul_div_right _ (show 0 < 2 by norm_num)] using Nat.choose_le_middle k (2 * N)
    _ = (2 * N + 1) * Nat.choose (2 * N) N := by simp

lemma choose_le_pow_primes (N : ℕ) (hN : 1 ≤ N) :
    Nat.choose (2 * N) N ≤ (2 * N) ^ (((Finset.Icc 1 (2 * N)).filter Nat.Prime).card) := by
  have hpos : Nat.choose (2 * N) N ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [← Nat.prod_factorization_pow_eq_self hpos]
  rw [Finsupp.prod]
  have hsub : (Nat.choose (2 * N) N).factorization.support ⊆ (Finset.Icc 1 (2 * N)).filter Nat.Prime := by
    intro q hq
    rw [Nat.support_factorization] at hq
    simp only [mem_filter, Finset.mem_Icc]
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q ∣ Nat.choose (2 * N) N := Nat.dvd_of_mem_primeFactors hq
    have hle : q ≤ 2 * N := by
      have hdvd2 : q ∣ (2 * N).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N by omega)
        exact dvd_trans hdvd ⟨N.factorial * (2 * N - N).factorial, by linarith⟩
      exact (Nat.Prime.dvd_factorial hp).mp hdvd2
    exact ⟨⟨hp.pos, hle⟩, hp⟩
  calc ∏ q ∈ (Nat.choose (2 * N) N).factorization.support, q ^ (Nat.choose (2 * N) N).factorization q
      ≤ ∏ _q ∈ (Nat.choose (2 * N) N).factorization.support, (2 * N) := by
        refine Finset.prod_le_prod' fun q hq => ?_
        rw [Nat.support_factorization] at hq
        have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hlog : (Nat.choose (2 * N) N).factorization q ≤ Nat.log q (2 * N) :=
          Nat.factorization_choose_le_log
        calc q ^ (Nat.choose (2 * N) N).factorization q
            ≤ q ^ Nat.log q (2 * N) := Nat.pow_le_pow_right hp.pos hlog
          _ ≤ 2 * N := Nat.pow_log_le_self q (by omega)
    _ = (2 * N) ^ (Nat.choose (2 * N) N).factorization.support.card := by simp
    _ ≤ (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right (by omega) (card_le_card hsub)

lemma two_mul_le_two_pow (L : ℕ) : 2 * L ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have : 2 * (m + 1) ≤ 2 ^ (m + 1) := ih
      calc 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
        _ ≤ 2 * (m + 1) + 2 * (m + 1) := by omega
        _ = 2 * (2 * (m + 1)) := by ring
        _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 this
        _ = 2 ^ (m + 1 + 1) := by ring

lemma three_mul_sq_lt_eight_pow (s : ℕ) (hs : 2 ≤ s) :
    3 * s * (s + 4) < 8 ^ s := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have : k = 1 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have h1 : 3 * (k + 1) * (k + 1 + 4) ≤ 8 * (3 * k * (k + 4)) := by nlinarith
      calc 3 * (k + 1) * (k + 1 + 4) ≤ 8 * (3 * k * (k + 4)) := h1
        _ < 8 * 8 ^ k := by omega
        _ = 8 ^ (k + 1) := by ring

lemma three_mul_log_lt_eight_pow (s : ℕ) (hs : 2 ≤ s) :
    3 * s * (Nat.log 2 s + 4) < 8 ^ s := by
  have hlog : Nat.log 2 s ≤ s := Nat.log_le_self 2 s
  have h1 : 3 * s * (Nat.log 2 s + 4) ≤ 3 * s * (s + 4) := by nlinarith
  exact lt_of_le_of_lt h1 (three_mul_sq_lt_eight_pow s hs)

/-- Elementary Chebyshev upper bound on the `s`-th prime. -/
lemma p_le_chebyshev (s : ℕ) (hs : 2 ≤ s) : p s ≤ 2 * s * (Nat.log 2 s + 4) := by
  by_contra hgt
  have hgt' : 2 * s * (Nat.log 2 s + 4) < p s := Nat.lt_of_not_ge hgt
  set L := Nat.log 2 s + 4
  set N := s * L
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
  have h4 := pow_four_le_choose N
  have hc := choose_le_pow_primes N hN1
  have hpi : ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card ≤ s :=
    p_count_le (2 * N) s (by simpa [N, L, mul_assoc] using hgt')
  have hcomb : 4 ^ N ≤ (2 * N + 1) * (2 * N) ^ s := by
    calc 4 ^ N ≤ (2 * N + 1) * Nat.choose (2 * N) N := h4
      _ ≤ (2 * N + 1) * (2 * N) ^ ((Finset.Icc 1 (2 * N)).filter Nat.Prime).card :=
          Nat.mul_le_mul_left _ hc
      _ ≤ (2 * N + 1) * (2 * N) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hpi)
  have h2L : 8 * s < 2 ^ L := by
    have hlt : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
    have : 2 ^ L = 8 * 2 ^ (Nat.log 2 s + 1) := by
      show 2 ^ (Nat.log 2 s + 4) = 8 * 2 ^ (Nat.log 2 s + 1)
      rw [show Nat.log 2 s + 4 = (Nat.log 2 s + 1) + 3 by omega, pow_add]
      ring
    omega
  have h2L2 : 16 * N < 2 ^ (2 * L) := by
    have h2l : 2 * L ≤ 2 ^ L := two_mul_le_two_pow L
    calc 16 * N = (8 * s) * (2 * L) := by simp [N]; ring
      _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_lt_of_le' h2L h2l (by positivity)
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have hlhs : (16 * N) ^ s < 4 ^ N := by
    have h4N : 4 ^ N = (2 ^ (2 * L)) ^ s := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1; simp [N]; ring
    rw [h4N]
    exact Nat.pow_lt_pow_left h2L2 (by omega)
  have hrhs : (2 * N + 1) * (2 * N) ^ s < (16 * N) ^ s := by
    have h16 : (16 * N) ^ s = 8 ^ s * (2 * N) ^ s := by
      rw [← mul_pow]; congr 1; ring
    rw [h16]
    have h2N1 : 2 * N + 1 ≤ 3 * N := by omega
    have h8 : 3 * N < 8 ^ s := by
      simpa [N, L, mul_assoc] using three_mul_log_lt_eight_pow s hs
    have hpos : 0 < (2 * N) ^ s := by positivity
    exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h2N1 h8) hpos
  omega

/-- The smallest positive integer with `D` divisors. -/
noncomputable def M (D : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ k.divisors.card = D}

lemma M_set_nonempty {D : ℕ} (hD : 1 ≤ D) : {k : ℕ | 0 < k ∧ k.divisors.card = D}.Nonempty := by
  refine ⟨2 ^ (D - 1), by positivity, ?_⟩
  rw [Nat.card_divisors (by positivity)]
  by_cases hD1 : D = 1
  · subst hD1; simp
  · have hsub : D - 1 ≠ 0 := by omega
    rw [Nat.primeFactors_pow 2 hsub, Nat.Prime.primeFactors Nat.prime_two]
    simp only [Finset.prod_singleton]
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization Nat.prime_two]
    simp; omega

lemma M_mem {D : ℕ} (hD : 1 ≤ D) : 0 < M D ∧ (M D).divisors.card = D :=
  Nat.sInf_mem (M_set_nonempty hD)

lemma M_pos {D : ℕ} (hD : 1 ≤ D) : 0 < M D := (M_mem hD).1

lemma M_dc {D : ℕ} (hD : 1 ≤ D) : (M D).divisors.card = D := (M_mem hD).2

lemma M_le {D k : ℕ} (hk : 0 < k) (hcard : k.divisors.card = D) : M D ≤ k :=
  Nat.sInf_le ⟨hk, hcard⟩

/-- Build a positive integer from a finitely-supported prime exponent function `f : ℕ →₀ ℕ`
(indexed by prime indices `i : ℕ`, representing `∏ i, p i ^ f i`). -/
noncomputable def bn (s : ℕ) (e : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range s, (p i) ^ (e i)

lemma bn_pos (s : ℕ) (e : ℕ → ℕ) : 0 < bn s e :=
  Finset.prod_pos fun i _ => pow_pos (pPos i) _

lemma bn_f (s : ℕ) (e : ℕ → ℕ) (q : ℕ) :
    (bn s e).factorization q =
      ∑ i ∈ range s, if q = p i then e i else 0 := by
  unfold bn
  rw [Nat.factorization_prod (fun i _ => (pow_pos (pPos i) _).ne')]
  rw [Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (pP i).factorization]
  simp only [Finsupp.single_apply]
  by_cases h : q = p i
  · subst h; simp
  · have h' : p i ≠ q := Ne.symm h
    simp [h, h']

lemma bn_fp (s : ℕ) (e : ℕ → ℕ) (j : ℕ) :
    (bn s e).factorization (p j) = if j < s then e j else 0 := by
  rw [bn_f]
  have hinj : Function.Injective p := pSM.injective
  by_cases hj : j < s
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg (fun h => hij (hinj h.symm))]
    · intro hnot
      exact absurd (mem_range.mpr hj) hnot
  · rw [if_neg hj]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [if_neg (fun h => hj (by have := hinj h; omega))]

lemma bn_dc (s : ℕ) (e : ℕ → ℕ) :
    (bn s e).divisors.card = ∏ i ∈ range s, (e i + 1) := by
  rw [Nat.card_divisors (bn_pos s e).ne']
  have hsub : (bn s e).primeFactors ⊆ (range s).image p := by
    intro q hq
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
    rw [bn_f] at hq
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
    split_ifs at hne with hqp
    · rw [mem_image]; exact ⟨i, hi, hqp.symm⟩
    · contradiction
  have hprod : ∏ q ∈ (bn s e).primeFactors, ((bn s e).factorization q + 1) =
      ∏ q ∈ (range s).image p, ((bn s e).factorization q + 1) := by
    refine Finset.prod_subset hsub fun q _ hq => ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    simp [hq]
  rw [hprod, prod_image (fun i _ j _ h => pSM.injective h)]
  refine prod_congr rfl fun i hi => ?_
  rw [bn_fp, if_pos (mem_range.mp hi)]

/-- In `M D`, the prime exponents at `p i` are antitone in `i`. -/
lemma M_anti {D : ℕ} (hD : 1 ≤ D) {i j : ℕ} (hij : i ≤ j) :
    (M D).factorization (p j) ≤ (M D).factorization (p i) := by
  by_contra hlt
  have hlt' : (M D).factorization (p i) < (M D).factorization (p j) := Nat.lt_of_not_ge hlt
  have hij_lt : i < j := lt_of_le_of_ne hij (fun h => by subst h; omega)
  set m := M D
  have hm : m ≠ 0 := (M_pos hD).ne'
  set ei := m.factorization (p i)
  set ej := m.factorization (p j)
  -- Swap exponents of p i and p j
  set S := m.primeFactors ∪ {p i, p j}
  set f : ℕ → ℕ := fun q => if q = p i then ej else if q = p j then ei else m.factorization q
  set m' := ∏ q ∈ S, q ^ (f q)
  have hpne : p i ≠ p j := (pSM hij_lt).ne
  have hS_prime : ∀ q ∈ S, q.Prime := by
    intro q hq
    simp only [S, mem_union, mem_insert, mem_singleton] at hq
    rcases hq with hq | rfl | rfl
    · exact Nat.prime_of_mem_primeFactors hq
    · exact pP i
    · exact pP j
  have hm'_pos : 0 < m' := Finset.prod_pos fun q hq => pow_pos (hS_prime q hq).pos _
  have hm'_fac : ∀ q, m'.factorization q = if q ∈ S then f q else 0 := by
    intro q
    unfold m'
    rw [Nat.factorization_prod (fun r hr => (pow_pos (hS_prime r hr).pos _).ne')]
    rw [Finsupp.finsetSum_apply]
    by_cases hqS : q ∈ S
    · rw [if_pos hqS, Finset.sum_eq_single q]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS_prime q hqS).factorization]
        simp
      · intro r hr hrq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS_prime r hr).factorization]
        simp [hrq.symm]
      · intro hnot; exact absurd hqS hnot
    · rw [if_neg hqS]
      refine sum_eq_zero fun r hr => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS_prime r hr).factorization]
      have hne : r ≠ q := fun h => hqS (h ▸ hr)
      simp [hne]
  have hpiS : p i ∈ S := by simp [S]
  have hpjS : p j ∈ S := by simp [S]
  have hm_eq : m = ∏ q ∈ S, q ^ m.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm, Finsupp.prod]
    refine Finset.prod_subset (by intro q hq; rw [Nat.support_factorization] at hq; simp [S, hq]) ?_
    intro q _ hq
    rw [Finsupp.mem_support_iff, not_not] at hq
    simp [hq]
  have hm'_card : m'.divisors.card = D := by
    rw [← M_dc hD, Nat.card_divisors hm'_pos.ne', Nat.card_divisors hm]
    have hsub1 : m'.primeFactors ⊆ S := by
      intro q hq
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hm'_fac] at hq
      split_ifs at hq with h
      · exact h
      · contradiction
    have hsub2 : m.primeFactors ⊆ S := Finset.subset_union_left
    rw [Finset.prod_subset hsub1 (fun q _ hq => by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq; simp [hq])]
    rw [Finset.prod_subset hsub2 (fun q _ hq => by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq; simp [hq])]
    have hSsplit : S = insert (p i) (insert (p j) (S \ {p i, p j})) := by
      ext q; simp only [mem_insert, Finset.mem_sdiff, mem_singleton]
      constructor
      · intro hq; by_cases h1 : q = p i
        · exact Or.inl h1
        · by_cases h2 : q = p j
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hq, by tauto⟩)
      · rintro (rfl | rfl | ⟨hq, _⟩); exact hpiS; exact hpjS; exact hq
    have hpi_not : p i ∉ insert (p j) (S \ {p i, p j}) := by simp [hpne]
    have hpj_not : p j ∉ S \ {p i, p j} := by simp
    rw [hSsplit, prod_insert hpi_not, prod_insert hpj_not,
        prod_insert hpi_not, prod_insert hpj_not]
    have hrest : ∏ q ∈ S \ {p i, p j}, (m'.factorization q + 1) =
        ∏ q ∈ S \ {p i, p j}, (m.factorization q + 1) := by
      refine prod_congr rfl fun q hq => ?_
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hq
      rw [hm'_fac, if_pos hq.1]; simp [f, hq.2.1, hq.2.2]
    rw [hrest, hm'_fac, if_pos hpiS, hm'_fac, if_pos hpjS]
    simp only [f, ↓reduceIte, hpne.symm, ei, ej]
    ring
  have hm'_lt : m' < m := by
    have hSsplit : S = insert (p i) (insert (p j) (S \ {p i, p j})) := by
      ext q; simp only [mem_insert, Finset.mem_sdiff, mem_singleton]
      constructor
      · intro hq; by_cases h1 : q = p i
        · exact Or.inl h1
        · by_cases h2 : q = p j
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨hq, by tauto⟩)
      · rintro (rfl | rfl | ⟨hq, _⟩); exact hpiS; exact hpjS; exact hq
    have hpi_not : p i ∉ insert (p j) (S \ {p i, p j}) := by simp [hpne]
    have hpj_not : p j ∉ S \ {p i, p j} := by simp
    rw [hm_eq]
    unfold m'
    rw [hSsplit, prod_insert hpi_not, prod_insert hpj_not,
        prod_insert hpi_not, prod_insert hpj_not]
    have hrest : ∏ q ∈ S \ {p i, p j}, q ^ f q = ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q := by
      refine prod_congr rfl fun q hq => ?_
      simp only [Finset.mem_sdiff, mem_insert, mem_singleton, not_or] at hq
      simp [f, hq.2.1, hq.2.2]
    rw [hrest]
    simp only [f, ↓reduceIte, hpne.symm]
    have hRpos : 0 < ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q :=
      Finset.prod_pos fun q hq => pow_pos (hS_prime q (Finset.mem_sdiff.mp hq).1).pos _
    have hpow : p i ^ ej * p j ^ ei < p i ^ ei * p j ^ ej := by
      have h1 : p i ^ ej * p j ^ ei = (p i ^ ei * p j ^ ei) * p i ^ (ej - ei) := by
        rw [mul_assoc, mul_comm (p j ^ ei), ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt'.le]
      have h2 : p i ^ ei * p j ^ ej = (p i ^ ei * p j ^ ei) * p j ^ (ej - ei) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt'.le]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (pSM hij_lt) (by omega))
        (Nat.mul_pos (pow_pos (pPos i) _) (pow_pos (pPos j) _))
    calc p i ^ ej * (p j ^ ei * ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q)
        = (p i ^ ej * p j ^ ei) * ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q := by ring
      _ < (p i ^ ei * p j ^ ej) * ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q :=
          Nat.mul_lt_mul_of_pos_right hpow hRpos
      _ = p i ^ ei * (p j ^ ej * ∏ q ∈ S \ {p i, p j}, q ^ m.factorization q) := by ring
  have hle : m ≤ m' := M_le hm'_pos hm'_card
  omega

/-- If `n > 0` has antitone prime exponents at `p i`, its `primeFactors` is the first `r` primes. -/
lemma anti_pf {n : ℕ}
    (hanti : ∀ i j, i ≤ j → n.factorization (p j) ≤ n.factorization (p i)) :
    n.primeFactors = (range n.primeFactors.card).image p := by
  set r := n.primeFactors.card
  have hinj : Function.Injective p := pSM.injective
  have hmem_iff : ∀ q, q ∈ n.primeFactors → ∃ i, p i = q := by
    intro q hq
    exact ⟨Nat.count Nat.Prime q, Nat.nth_count (Nat.prime_of_mem_primeFactors hq)⟩
  have hlt_r : ∀ i, p i ∈ n.primeFactors → i < r := by
    intro i hi
    have hsub : (range (i + 1)).image p ⊆ n.primeFactors := by
      intro q hq
      rw [mem_image] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [mem_range] at hj
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hi ⊢
      have hle := hanti j i (by omega)
      omega
    have hcard : i + 1 ≤ r := by
      calc i + 1 = (range (i + 1)).card := (card_range _).symm
        _ = ((range (i + 1)).image p).card := (card_image_of_injective _ hinj).symm
        _ ≤ n.primeFactors.card := card_le_card hsub
    omega
  have hsub : n.primeFactors ⊆ (range r).image p := by
    intro q hq
    rcases hmem_iff q hq with ⟨i, rfl⟩
    rw [mem_image]
    exact ⟨i, mem_range.mpr (hlt_r i hq), rfl⟩
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ hinj, card_range])

lemma anti_fp {n : ℕ}
    (hanti : ∀ i j, i ≤ j → n.factorization (p j) ≤ n.factorization (p i))
    {i : ℕ} (hi : i < n.primeFactors.card) :
    1 ≤ n.factorization (p i) := by
  have hmem : p i ∈ n.primeFactors := by
    rw [anti_pf hanti, mem_image]
    exact ⟨i, mem_range.mpr hi, rfl⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
  omega

lemma anti_f0 {n : ℕ}
    (hanti : ∀ i j, i ≤ j → n.factorization (p j) ≤ n.factorization (p i))
    {i : ℕ} (hi : n.primeFactors.card ≤ i) :
    n.factorization (p i) = 0 := by
  by_contra hne
  have hmem : p i ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
  rw [anti_pf hanti, mem_image] at hmem
  rcases hmem with ⟨j, hj, hjp⟩
  have := pSM.injective hjp
  rw [mem_range] at hj
  omega

lemma anti_eq {n : ℕ} (hn : 0 < n)
    (hanti : ∀ i j, i ≤ j → n.factorization (p j) ≤ n.factorization (p i)) :
    n = bn n.primeFactors.card (fun i => n.factorization (p i)) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne', Finsupp.prod, Nat.support_factorization]
  conv_lhs => rw [anti_pf hanti]
  rw [prod_image (fun i _ j _ h => pSM.injective h)]
  rfl

lemma M_ps {D : ℕ} (hD : 1 ≤ D) :
    ∏ i ∈ range (M D).primeFactors.card, ((M D).factorization (p i) + 1) = D := by
  have h := M_dc hD
  rw [Nat.card_divisors (M_pos hD).ne'] at h
  conv_lhs at h => rw [anti_pf (fun _ _ hij => M_anti hD hij)]
  rw [prod_image (fun i _ j _ h => pSM.injective h)] at h
  exact h

/-- Total number of prime factors with multiplicity. -/
def omega (n : ℕ) : ℕ := ∑ q ∈ n.primeFactors, n.factorization q

lemma omega_eq_sum_range {n : ℕ}
    (hanti : ∀ i j, i ≤ j → n.factorization (p j) ≤ n.factorization (p i)) :
    omega n = ∑ i ∈ range n.primeFactors.card, n.factorization (p i) := by
  unfold omega
  conv_lhs => rw [anti_pf hanti]
  rw [sum_image (fun i _ j _ h => pSM.injective h)]

lemma omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : omega (a * b) = omega a + omega b := by
  unfold omega
  have h1 : ∀ n : ℕ, ∑ q ∈ n.primeFactors, n.factorization q = n.factorization.sum fun _ e => e := by
    intro n; rw [Finsupp.sum, Nat.support_factorization]
  rw [h1, h1, h1, Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma omega_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    omega (∏ i ∈ s, f i) = ∑ i ∈ s, omega (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hfa : f a ≠ 0 := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (mem_insert_of_mem hi)
    have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [omega_mul hfa hprod, ih hfs]

lemma omega_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ omega n := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  have hpos : 1 ≤ n.factorization n.minFac := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem; omega
  calc 1 ≤ n.factorization n.minFac := hpos
    _ ≤ ∑ q ∈ n.primeFactors, n.factorization q :=
        single_le_sum (fun _ _ => Nat.zero_le _) hmem

lemma M_so {D : ℕ} (hD : 1 ≤ D) : (M D).primeFactors.card ≤ omega D := by
  set s := (M D).primeFactors.card
  rw [← M_ps hD]
  rw [omega_prod _ _ (fun i _ => Nat.succ_ne_zero _)]
  calc s = ∑ _i ∈ range s, 1 := by simp
    _ ≤ ∑ i ∈ range s, omega ((M D).factorization (p i) + 1) := by
        refine sum_le_sum fun i hi => omega_pos_of_two_le ?_
        have := anti_fp (fun _ _ hij => M_anti hD hij) (mem_range.mp hi)
        omega

/-- Splitting lemma: if `j < s` and `(M D).factorization (p j) + 1 = u * v` with `u, v ≥ 2`,
then `(p j) ^ u ≤ p s`. -/
lemma M_split {D j u v : ℕ} (hD : 1 ≤ D) (hj : j < (M D).primeFactors.card)
    (hu : 2 ≤ u) (hv : 2 ≤ v)
    (heq : (M D).factorization (p j) + 1 = u * v) :
    (p j) ^ u ≤ p ((M D).primeFactors.card) := by
  set m := M D
  set s := m.primeFactors.card
  have hanti : ∀ a b, a ≤ b → m.factorization (p b) ≤ m.factorization (p a) :=
    fun _ _ hab => M_anti hD hab
  set e' : ℕ → ℕ := fun i =>
    if i = j then u - 1 else if i = s then v - 1 else m.factorization (p i)
  set m' := bn (s + 1) e'
  have hm'_pos : 0 < m' := bn_pos (s + 1) e'
  have hm'_card : m'.divisors.card = D := by
    rw [bn_dc, prod_range_succ, ← M_ps hD]
    have hjs : s ≠ j := by omega
    simp only [e', hjs, ↓reduceIte]
    have hsplit : range s = insert j ((range s).erase j) :=
      (Finset.insert_erase (mem_range.mpr hj)).symm
    have hjn : j ∉ (range s).erase j := Finset.notMem_erase j _
    rw [hsplit, prod_insert hjn, prod_insert hjn]
    have hrest : ∏ i ∈ (range s).erase j,
        ((if i = j then u - 1 else if i = s then v - 1 else m.factorization (p i)) + 1) =
        ∏ i ∈ (range s).erase j, (m.factorization (p i) + 1) := by
      refine prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have his : i ≠ s := by have := mem_range.mp (Finset.mem_erase.mp hi).2; omega
      simp [hij, his]
    rw [hrest, if_pos rfl]
    have hu1 : u - 1 + 1 = u := by omega
    have hv1 : v - 1 + 1 = v := by omega
    rw [hu1, hv1, heq]; ring
  have hle : m ≤ m' := M_le hm'_pos hm'_card
  have hm_eq : m = bn s (fun i => m.factorization (p i)) := anti_eq (M_pos hD) hanti
  rw [hm_eq] at hle
  unfold m' bn at hle
  rw [prod_range_succ] at hle
  have hjs : s ≠ j := by omega
  simp only [e', hjs, ↓reduceIte] at hle
  have hsplit : range s = insert j ((range s).erase j) :=
    (Finset.insert_erase (mem_range.mpr hj)).symm
  have hjn : j ∉ (range s).erase j := Finset.notMem_erase j _
  rw [hsplit, prod_insert hjn, prod_insert hjn] at hle
  have hrest : ∏ i ∈ (range s).erase j,
      p i ^ (if i = j then u - 1 else if i = s then v - 1 else m.factorization (p i)) =
      ∏ i ∈ (range s).erase j, p i ^ m.factorization (p i) := by
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have his : i ≠ s := by have := mem_range.mp (Finset.mem_erase.mp hi).2; omega
    simp [hij, his]
  rw [hrest, if_pos rfl] at hle
  have hRpos : 0 < ∏ i ∈ (range s).erase j, p i ^ m.factorization (p i) :=
    Finset.prod_pos fun i _ => pow_pos (pPos i) _
  have hpow_le : p j ^ m.factorization (p j) ≤ p j ^ (u - 1) * p s ^ (v - 1) := by
    have h1 : p j ^ m.factorization (p j) * (∏ i ∈ (range s).erase j, p i ^ m.factorization (p i)) ≤
        (p j ^ (u - 1) * p s ^ (v - 1)) * (∏ i ∈ (range s).erase j, p i ^ m.factorization (p i)) := by
      calc p j ^ m.factorization (p j) * ∏ i ∈ (range s).erase j, p i ^ m.factorization (p i)
          ≤ p j ^ (u - 1) * (∏ i ∈ (range s).erase j, p i ^ m.factorization (p i)) * p s ^ (v - 1) := hle
        _ = (p j ^ (u - 1) * p s ^ (v - 1)) * ∏ i ∈ (range s).erase j, p i ^ m.factorization (p i) := by ring
    exact Nat.le_of_mul_le_mul_right h1 hRpos
  have hexp : m.factorization (p j) = (u - 1) + u * (v - 1) := by
    have : u * v = u + u * (v - 1) := by
      calc u * v = u * (1 + (v - 1)) := by congr 1; omega
        _ = u + u * (v - 1) := by ring
    omega
  rw [hexp, pow_add, pow_mul] at hpow_le
  have hcancel : (p j ^ u) ^ (v - 1) ≤ p s ^ (v - 1) :=
    Nat.le_of_mul_le_mul_left hpow_le (pow_pos (pPos j) _)
  exact (Nat.pow_le_pow_iff_left (show v - 1 ≠ 0 by omega)).mp hcancel

/-- Any prime `q` with `p s < 2 ^ q` cannot properly divide any `(M D).factorization (p j) + 1`,
so the number of `j < s` with `(M D).factorization (p j) + 1 = q` equals `D.factorization q`. -/
lemma M_unm {D q : ℕ} (hD : 1 ≤ D) (hq : q.Prime)
    (hsmall : p ((M D).primeFactors.card) < 2 ^ q) :
    ((range (M D).primeFactors.card).filter
      (fun j => (M D).factorization (p j) + 1 = q)).card = D.factorization q := by
  set m := M D
  set s := m.primeFactors.card
  have hprod : ∏ j ∈ range s, (m.factorization (p j) + 1) = D := M_ps hD
  rw [← hprod, Nat.factorization_prod (fun j _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply]
  have hterm : ∀ j ∈ range s,
      (m.factorization (p j) + 1).factorization q =
        if m.factorization (p j) + 1 = q then 1 else 0 := by
    intro j hj
    split_ifs with heq
    · rw [heq, hq.factorization]; simp
    · by_contra hne
      have hdvd : q ∣ m.factorization (p j) + 1 :=
        Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      rcases hdvd with ⟨v, hv⟩
      have hv2 : 2 ≤ v := by
        have hpos : 0 < m.factorization (p j) + 1 := Nat.succ_pos _
        by_contra hvlt
        have hv1 : v = 0 ∨ v = 1 := by omega
        rcases hv1 with rfl | rfl
        · omega
        · exact heq (by linarith)
      have hsplit : p j ^ q ≤ p s := M_split hD (mem_range.mp hj) hq.two_le hv2 hv
      have h2le : 2 ^ q ≤ p j ^ q := Nat.pow_le_pow_left (p2 j) q
      have hsmall' : p s < 2 ^ q := hsmall
      omega
  rw [sum_congr rfl hterm, Finset.sum_boole]
  simp

/-- If `p s < 2 ^ B`, then every prime factor `q ≥ B` of `D` appears unmerged in `M D`,
so `K := ∑_{q ∈ D.primeFactors, B ≤ q} D.factorization q` satisfies `K ≤ s` and
`∀ j < K, B - 1 ≤ (M D).factorization (p j)`. -/
lemma M_unmB {D B : ℕ} (hD : 1 ≤ D) (hB : 2 ≤ B)
    (hsmall : p ((M D).primeFactors.card) < 2 ^ B) :
    let K := ∑ q ∈ D.primeFactors.filter (fun q => B ≤ q), D.factorization q
    K ≤ (M D).primeFactors.card ∧ ∀ j < K, B - 1 ≤ (M D).factorization (p j) := by
  set m := M D
  set s := m.primeFactors.card
  set Q := D.primeFactors.filter (fun q => B ≤ q)
  set K := ∑ q ∈ Q, D.factorization q
  set J := (range s).filter (fun j => B ≤ m.factorization (p j) + 1)
  have hK_le_J : K ≤ J.card := by
    have hbi : Q.biUnion (fun q => (range s).filter (fun j => m.factorization (p j) + 1 = q)) ⊆ J := by
      intro j hj
      rw [mem_biUnion] at hj
      rcases hj with ⟨q, hq, hjq⟩
      rw [mem_filter] at hq hjq ⊢
      exact ⟨hjq.1, hjq.2.symm ▸ hq.2⟩
    have hdisj : Set.PairwiseDisjoint (Q : Set ℕ)
        (fun q => (range s).filter (fun j => m.factorization (p j) + 1 = q)) := by
      intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro j hj1 hj2
      rw [mem_filter] at hj1 hj2
      exact hne (hj1.2.symm.trans hj2.2)
    calc K = ∑ q ∈ Q, D.factorization q := rfl
      _ = ∑ q ∈ Q, ((range s).filter (fun j => m.factorization (p j) + 1 = q)).card := by
          refine sum_congr rfl fun q hq => ?_
          rw [mem_filter] at hq
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
          have h2le : 2 ^ B ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq.2
          exact (M_unm hD hqp (lt_of_lt_of_le hsmall h2le)).symm
      _ = (Q.biUnion (fun q => (range s).filter (fun j => m.factorization (p j) + 1 = q))).card :=
          (card_biUnion hdisj).symm
      _ ≤ J.card := card_le_card hbi
  have hJ_le_s : J.card ≤ s := by
    calc J.card ≤ (range s).card := card_filter_le _ _
      _ = s := card_range s
  refine ⟨le_trans hK_le_J hJ_le_s, fun j hj => ?_⟩
  by_contra hlt
  have hlt' : m.factorization (p j) + 1 < B := by omega
  have hJsub : J ⊆ range j := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    rw [mem_range]
    by_contra hge
    have hle : m.factorization (p k) ≤ m.factorization (p j) := M_anti hD (Nat.le_of_not_lt hge)
    omega
  have hcard : J.card ≤ j := by
    calc J.card ≤ (range j).card := card_le_card hJsub
      _ = j := card_range j
  omega

/-- Upper bound on the largest exponent `(M D).factorization (p 0)`:
either `(M D).factorization (p 0) + 1` is prime (and divides `D`), or there is `u ≥ 2`
with `2 ^ u ≤ p s` and `(M D).factorization (p 0) + 1 ≤ u ^ 2`. -/
lemma M_e0_le {D : ℕ} (hD : 2 ≤ D) :
    let e0 := (M D).factorization (p 0)
    ((e0 + 1).Prime ∧ (e0 + 1) ∣ D) ∨
      ∃ u : ℕ, 2 ≤ u ∧ 2 ^ u ≤ p ((M D).primeFactors.card) ∧ e0 + 1 ≤ u ^ 2 := by
  set m := M D
  set s := m.primeFactors.card
  set e0 := m.factorization (p 0)
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs0' : s = 0 := by omega
    have hprod := M_ps (by omega : 1 ≤ D)
    rw [show m.primeFactors.card = 0 from hs0', range_zero, prod_empty] at hprod
    omega
  have he0_pos : 1 ≤ e0 := anti_fp (fun _ _ h => M_anti (by omega) h) hs_pos
  have hdvd : e0 + 1 ∣ D := by
    rw [← M_ps (by omega : 1 ≤ D)]
    exact dvd_prod_of_mem _ (mem_range.mpr hs_pos)
  by_cases hp : (e0 + 1).Prime
  · exact Or.inl ⟨hp, hdvd⟩
  · right
    set v := (e0 + 1).minFac
    have hv_prime : v.Prime := Nat.minFac_prime (by omega)
    have hv_dvd : v ∣ e0 + 1 := Nat.minFac_dvd (e0 + 1)
    set u := (e0 + 1) / v
    have huv : e0 + 1 = u * v := by
      have h1 : v * u = e0 + 1 := Nat.mul_div_cancel' hv_dvd
      rw [mul_comm]; exact h1.symm
    have hv_le_u : v ≤ u := by
      have hsq : v ^ 2 ≤ e0 + 1 := Nat.minFac_sq_le_self (by omega) hp
      nlinarith
    have hu2 : 2 ≤ u := le_trans hv_prime.two_le hv_le_u
    have hsplit := M_split (by omega : 1 ≤ D) hs_pos hu2 hv_prime.two_le huv
    rw [p0] at hsplit
    refine ⟨u, hu2, hsplit, ?_⟩
    nlinarith

/-- Helper: `2 ^ u > u ^ 4 * (4 * u + 4)` for all `u ≥ 26`. -/
lemma pow_two_gt_poly (u : ℕ) (hu : 26 ≤ u) : u ^ 4 * (4 * u + 4) < 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 26
    · have : k = 25 := by omega
      subst this; norm_num
    · have hk26 : 26 ≤ k := by omega
      have hih := ih hk26
      have h4 : 2 * (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
        have hexp : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
        have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 3 * 5 := by
          have : k ^ 3 = k * k ^ 2 := by ring
          nlinarith
        have h2 : 10 * k ^ 3 ≤ k ^ 4 := by
          have : k ^ 4 = k * k ^ 3 := by ring
          nlinarith
        omega
      have hlin : 3 * (4 * (k + 1) + 4) ≤ 4 * (4 * k + 4) := by omega
      have hstep : (k + 1) ^ 4 * (4 * (k + 1) + 4) ≤ 2 * (k ^ 4 * (4 * k + 4)) := by
        have hmul : 2 * ((k + 1) ^ 4 * (4 * (k + 1) + 4)) ≤ 4 * (k ^ 4 * (4 * k + 4)) := by
          calc 2 * ((k + 1) ^ 4 * (4 * (k + 1) + 4))
              = (2 * (k + 1) ^ 4) * (4 * (k + 1) + 4) := by ring
            _ ≤ (3 * k ^ 4) * (4 * (k + 1) + 4) := Nat.mul_le_mul_right _ h4
            _ = k ^ 4 * (3 * (4 * (k + 1) + 4)) := by ring
            _ ≤ k ^ 4 * (4 * (4 * k + 4)) := Nat.mul_le_mul_left _ hlin
            _ = 4 * (k ^ 4 * (4 * k + 4)) := by ring
        omega
      calc (k + 1) ^ 4 * (4 * (k + 1) + 4) ≤ 2 * (k ^ 4 * (4 * k + 4)) := hstep
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring

/-- Helper: if `P ≥ 484` and `2 ^ u ≤ P ^ 2 * (2 * Nat.log 2 P + 4)`, then `u ^ 2 ≤ P`. -/
lemma u_sq_le_of_pow_le {P u : ℕ} (hP : 484 ≤ P)
    (h : 2 ^ u ≤ P ^ 2 * (2 * Nat.log 2 P + 4)) : u ^ 2 ≤ P := by
  by_contra hgt
  have hgt' : P < u ^ 2 := Nat.lt_of_not_ge hgt
  have hu23 : 23 ≤ u := by nlinarith
  by_cases hu26 : 26 ≤ u
  · have hlog : Nat.log 2 P ≤ 2 * u := by
      have h1 : Nat.log 2 P ≤ Nat.log 2 (u ^ 2) := Nat.log_mono_right hgt'.le
      have h2 : Nat.log 2 (u ^ 2) < 2 * u := by
        have : u ^ 2 < 2 ^ (2 * u) := by
          have hlt : u < 2 ^ u := Nat.lt_two_pow_self
          calc u ^ 2 = u * u := sq u
            _ < 2 ^ u * 2 ^ u := Nat.mul_lt_mul'' hlt hlt
            _ = 2 ^ (2 * u) := by rw [← pow_add, two_mul]
        exact (Nat.log_lt_iff_lt_pow (by norm_num) (by nlinarith)).mpr this
      omega
    have hpoly : P ^ 2 * (2 * Nat.log 2 P + 4) ≤ u ^ 4 * (4 * u + 4) := by
      have hP2 : P ^ 2 ≤ u ^ 4 := by
        have : P ^ 2 ≤ (u ^ 2) ^ 2 := Nat.pow_le_pow_left hgt'.le 2
        simpa [← pow_mul] using this
      exact Nat.mul_le_mul hP2 (by omega)
    have hlt := pow_two_gt_poly u hu26
    omega
  · -- 23 ≤ u ≤ 25: P < 625 < 2^10, so Nat.log 2 P ≤ 9, hence 2 * Nat.log 2 P + 4 ≤ 22
    have hP625 : P < 625 := by nlinarith
    have hlog9 : Nat.log 2 P ≤ 9 := by
      have : Nat.log 2 P < 10 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by omega)
      omega
    have hP2 : P ^ 2 ≤ u ^ 4 := by
      have : P ^ 2 ≤ (u ^ 2) ^ 2 := Nat.pow_le_pow_left hgt'.le 2
      simpa [← pow_mul] using this
    have h2u : 2 ^ u ≤ u ^ 4 * 22 := by
      calc 2 ^ u ≤ P ^ 2 * (2 * Nat.log 2 P + 4) := h
        _ ≤ u ^ 4 * 22 := Nat.mul_le_mul hP2 (by omega)
    have : u = 23 ∨ u = 24 ∨ u = 25 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num at h2u

/-- Helper: `P ^ 3 * (3 * P + 4) < 2 ^ P` for all `P ≥ 25`. -/
lemma cube_poly_lt_pow_two (P : ℕ) (hP : 25 ≤ P) : P ^ 3 * (3 * P + 4) < 2 ^ P := by
  induction P with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 25
    · have : k = 24 := by omega
      subst this; norm_num
    · have hk25 : 25 ≤ k := by omega
      have hih := ih hk25
      have h3 : 2 * (k + 1) ^ 3 ≤ 3 * k ^ 3 := by
        have hexp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
        have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ 4 * k ^ 2 := by nlinarith
        have h2 : 8 * k ^ 2 ≤ k ^ 3 := by
          have : k ^ 3 = k * k ^ 2 := by ring
          nlinarith
        omega
      have hlin : 3 * (3 * (k + 1) + 4) ≤ 4 * (3 * k + 4) := by omega
      have hstep : (k + 1) ^ 3 * (3 * (k + 1) + 4) ≤ 2 * (k ^ 3 * (3 * k + 4)) := by
        have hmul : 2 * ((k + 1) ^ 3 * (3 * (k + 1) + 4)) ≤ 4 * (k ^ 3 * (3 * k + 4)) := by
          calc 2 * ((k + 1) ^ 3 * (3 * (k + 1) + 4))
              = (2 * (k + 1) ^ 3) * (3 * (k + 1) + 4) := by ring
            _ ≤ (3 * k ^ 3) * (3 * (k + 1) + 4) := Nat.mul_le_mul_right _ h3
            _ = k ^ 3 * (3 * (3 * (k + 1) + 4)) := by ring
            _ ≤ k ^ 3 * (4 * (3 * k + 4)) := Nat.mul_le_mul_left _ hlin
            _ = 4 * (k ^ 3 * (3 * k + 4)) := by ring
        omega
      calc (k + 1) ^ 3 * (3 * (k + 1) + 4) ≤ 2 * (k ^ 3 * (3 * k + 4)) := hstep
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring

/-- Inductive invariant on `D = a n` for `n ≥ 8`. -/
def Inv (D : ℕ) : Prop :=
  0 < D ∧
  (∀ i j, i ≤ j → D.factorization (p j) ≤ D.factorization (p i)) ∧
  242 ≤ D.primeFactors.card ∧
  ∃ t < D.primeFactors.card,
    4 * t ≤ D.primeFactors.card ∧
    20 ≤ p t ∧
    D.factorization (p 0) < p t ∧
    2 * omega D * (Nat.log 2 (omega D) + 4) < 2 ^ (p t) ∧
    4 * D.primeFactors.card ≤ ∑ i ∈ Ico t D.primeFactors.card, D.factorization (p i)

/-- Divisibility criterion for antitone-exponent numbers: if `e j ≥ c j` for all `j < r`,
then `D ∣ m`. -/
lemma dvd_of_antitone {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (hantiD : ∀ i j, i ≤ j → D.factorization (p j) ≤ D.factorization (p i))
    (hexp : ∀ j < D.primeFactors.card, D.factorization (p j) ≤ m.factorization (p j)) :
    D ∣ m := by
  rw [← Nat.factorization_le_iff_dvd hD.ne' hm.ne']
  intro q
  by_cases hq : q ∈ D.primeFactors
  · rw [anti_pf hantiD, mem_image] at hq
    rcases hq with ⟨j, hj, rfl⟩
    exact hexp j (mem_range.mp hj)
  · have h0 : D.factorization q = 0 := by
      by_contra hne
      exact hq (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
    rw [h0]; exact Nat.zero_le _

lemma Inv_e0_lt_P {D : ℕ} (hDpos : 0 < D)
    (hantiD : ∀ i j, i ≤ j → D.factorization (p j) ≤ D.factorization (p i))
    (hr242 : 242 ≤ D.primeFactors.card)
    {t : ℕ} (htr : t < D.primeFactors.card)
    (hc0 : D.factorization (p 0) < p t) :
    2 * omega D ≤ p (D.primeFactors.card - 1) ^ 2 ∧
    (M D).factorization (p 0) < p (D.primeFactors.card - 1) := by
  set r := D.primeFactors.card
  set P := p (r - 1)
  have hD1 : 1 ≤ D := hDpos
  have hD2 : 2 ≤ D := by
    have h1 := anti_fp hantiD (show 0 < r by omega)
    have hdvd : 2 ∣ D := by
      rw [← p0]
      exact Nat.dvd_of_mem_primeFactors (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega)
    exact Nat.le_of_dvd hDpos hdvd
  have hP484 : 484 ≤ P := by
    have := p_ge_two_mul_add_three (r - 1) (by omega); omega
  have h2r_le_P : 2 * r ≤ P := by
    have := p_ge_two_mul_add_three (r - 1) (by omega); omega
  have hpt_le_P : p t ≤ P := pSM.monotone (by omega)
  have hom_ge_r : r ≤ omega D := by
    rw [omega_eq_sum_range hantiD]
    calc r = ∑ _i ∈ range r, 1 := by simp
      _ ≤ ∑ i ∈ range r, D.factorization (p i) :=
          sum_le_sum fun i hi => anti_fp hantiD (mem_range.mp hi)
  have hom_le_P2 : 2 * omega D ≤ P ^ 2 := by
    have h1 : omega D ≤ r * D.factorization (p 0) := by
      rw [omega_eq_sum_range hantiD]
      calc ∑ i ∈ range r, D.factorization (p i)
          ≤ ∑ _i ∈ range r, D.factorization (p 0) :=
            sum_le_sum fun i _ => hantiD 0 i (Nat.zero_le i)
        _ = r * D.factorization (p 0) := by simp
    nlinarith
  refine ⟨hom_le_P2, ?_⟩
  have hps_le : p (M D).primeFactors.card ≤ 2 * omega D * (Nat.log 2 (omega D) + 4) := by
    calc p (M D).primeFactors.card ≤ p (omega D) := pSM.monotone (M_so hD1)
      _ ≤ 2 * omega D * (Nat.log 2 (omega D) + 4) := p_le_chebyshev (omega D) (by omega)
  rcases M_e0_le hD2 with ⟨hp_e0, hdvd_e0⟩ | ⟨u, _hu2, h2u_le, he0_le⟩
  · have hmem : (M D).factorization (p 0) + 1 ∈ D.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_e0, hdvd_e0, hDpos.ne'⟩
    rw [anti_pf hantiD, mem_image] at hmem
    rcases hmem with ⟨i, hi, hieq⟩
    rw [mem_range] at hi
    have hle : p i ≤ P := pSM.monotone (by omega)
    omega
  · have hlog_om : Nat.log 2 (omega D) ≤ 2 * Nat.log 2 P := by
      have h2 : P ^ 2 < 2 ^ (2 * Nat.log 2 P + 2) := by
        have hlt : P < 2 ^ (Nat.log 2 P + 1) := Nat.lt_pow_succ_log_self (by norm_num) P
        calc P ^ 2 = P * P := sq P
          _ < 2 ^ (Nat.log 2 P + 1) * 2 ^ (Nat.log 2 P + 1) := Nat.mul_lt_mul'' hlt hlt
          _ = 2 ^ (2 * Nat.log 2 P + 2) := by rw [← pow_add]; congr 1; ring
      have h3 : omega D < 2 ^ (2 * Nat.log 2 P + 1) := by
        have hlt : 2 * omega D < 2 ^ (2 * Nat.log 2 P + 2) := lt_of_le_of_lt hom_le_P2 h2
        rw [show 2 * Nat.log 2 P + 2 = (2 * Nat.log 2 P + 1) + 1 by omega, pow_succ] at hlt
        omega
      have hlt' : Nat.log 2 (omega D) < 2 * Nat.log 2 P + 1 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h3
      omega
    have h2u_P : 2 ^ u ≤ P ^ 2 * (2 * Nat.log 2 P + 4) := by
      calc 2 ^ u ≤ p (M D).primeFactors.card := h2u_le
        _ ≤ 2 * omega D * (Nat.log 2 (omega D) + 4) := hps_le
        _ ≤ P ^ 2 * (2 * Nat.log 2 P + 4) := Nat.mul_le_mul hom_le_P2 (by omega)
    have husq := u_sq_le_of_pow_le hP484 h2u_P
    omega

lemma arith_K_step {r s K pt : ℕ} (hr : 1 ≤ r) (hpt : 20 ≤ pt)
    (h4rK : 4 * r ≤ K) (hK_le_s : K ≤ s) (hs_ub : 4 * s ≤ 4 * K + r * pt) :
    4 * s ≤ (K - (r - 1)) * (pt - 1) + (s - K) := by
  have hKr : K - r ≤ K - (r - 1) := by omega
  have h1 : 16 * K ≤ 2 * (K - r) * (pt - 1) := by
    have ha : 3 * K ≤ 4 * (K - r) := by omega
    have hb : 19 ≤ pt - 1 := by omega
    nlinarith
  have h2 : 3 * r * pt ≤ 2 * (K - r) * (pt - 1) := by
    have ha : 3 * r ≤ K - r := by omega
    have hb : 3 * pt ≤ 6 * (pt - 1) := by omega
    nlinarith
  have h3 : 16 * K + 3 * r * pt ≤ 4 * (K - (r - 1)) * (pt - 1) := by
    have hle1 : 4 * (K - r) * (pt - 1) ≤ 4 * (K - (r - 1)) * (pt - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hKr)
    have hadd : 2 * (K - r) * (pt - 1) + 2 * (K - r) * (pt - 1) = 4 * (K - r) * (pt - 1) := by ring
    linarith
  have h4 : 4 * (3 * s + K) ≤ 16 * K + 3 * r * pt := by linarith
  have h5 : 4 * (3 * s + K) ≤ 4 * ((K - (r - 1)) * (pt - 1)) := by linarith
  have h6 : 3 * s + K ≤ (K - (r - 1)) * (pt - 1) := by omega
  omega

/-- Main inductive step: `Inv D → D ∣ M D ∧ Inv (M D)`. -/
lemma Inv_step {D : ℕ} (h : Inv D) : D ∣ M D ∧ Inv (M D) := by
  rcases h with ⟨hDpos, hantiD, hr242, t, htr, h4t, hpt20, hc0, hom, h4rK⟩
  have hD1 : 1 ≤ D := hDpos
  have hantiM : ∀ i j, i ≤ j → (M D).factorization (p j) ≤ (M D).factorization (p i) :=
    fun _ _ hij => M_anti hD1 hij
  have hmpos : 0 < M D := M_pos hD1
  have hom_ge_r : D.primeFactors.card ≤ omega D := by
    rw [omega_eq_sum_range hantiD]
    calc D.primeFactors.card = ∑ _i ∈ range D.primeFactors.card, 1 := by simp
      _ ≤ ∑ i ∈ range D.primeFactors.card, D.factorization (p i) :=
          sum_le_sum fun i hi => anti_fp hantiD (mem_range.mp hi)
  have hs_le_om : (M D).primeFactors.card ≤ omega D := M_so hD1
  have hps_le : p (M D).primeFactors.card ≤ 2 * omega D * (Nat.log 2 (omega D) + 4) := by
    calc p (M D).primeFactors.card ≤ p (omega D) := pSM.monotone hs_le_om
      _ ≤ 2 * omega D * (Nat.log 2 (omega D) + 4) := p_le_chebyshev (omega D) (by omega)
  have hps_lt : p (M D).primeFactors.card < 2 ^ (p t) := lt_of_le_of_lt hps_le hom
  have hK_eq : ∑ q ∈ D.primeFactors.filter (fun q => p t ≤ q), D.factorization q =
      ∑ i ∈ Ico t D.primeFactors.card, D.factorization (p i) := by
    have hfilt : D.primeFactors.filter (fun q => p t ≤ q) =
        (Ico t D.primeFactors.card).image p := by
      ext q
      simp only [mem_filter, mem_image, mem_Ico]
      constructor
      · rintro ⟨hq, hle⟩
        rw [anti_pf hantiD, mem_image] at hq
        rcases hq with ⟨i, hi, rfl⟩
        rw [mem_range] at hi
        exact ⟨i, ⟨pSM.le_iff_le.mp hle, hi⟩, rfl⟩
      · rintro ⟨i, ⟨hti, hir⟩, rfl⟩
        refine ⟨?_, pSM.monotone hti⟩
        rw [anti_pf hantiD, mem_image]
        exact ⟨i, mem_range.mpr hir, rfl⟩
    rw [hfilt, sum_image (fun i _ j _ h => pSM.injective h)]
  have hunm := M_unmB hD1 (p2 t) hps_lt
  rw [hK_eq] at hunm
  rcases hunm with ⟨hK_le_s, he_ge⟩
  -- 1. Prove D ∣ M D
  have hdvd : D ∣ M D := by
    refine dvd_of_antitone hDpos hmpos hantiD (fun j hj => ?_)
    have h1 : D.factorization (p j) ≤ D.factorization (p 0) := hantiD 0 j (Nat.zero_le j)
    have h2 : p t - 1 ≤ (M D).factorization (p j) := he_ge j (by omega)
    omega
  -- 2. Get e0 < P and 2 * omega D ≤ P^2
  have ⟨hom_le_P2, he0_lt_P⟩ := Inv_e0_lt_P hDpos hantiD hr242 htr hc0
  have hP484 : 484 ≤ p (D.primeFactors.card - 1) := by
    have := p_ge_two_mul_add_three (D.primeFactors.card - 1) (by omega); omega
  -- 3. Prove Inv (M D) with t' = D.primeFactors.card - 1
  refine ⟨hdvd, hmpos, hantiM, by omega, D.primeFactors.card - 1, by omega, by omega, by omega, he0_lt_P, ?_, ?_⟩
  · -- 2 * omega (M D) * (Nat.log 2 (omega (M D)) + 4) < 2 ^ P
    set P := p (D.primeFactors.card - 1)
    have homM_le : 2 * omega (M D) ≤ P ^ 3 := by
      have h1 : omega (M D) ≤ (M D).primeFactors.card * (M D).factorization (p 0) := by
        rw [omega_eq_sum_range hantiM]
        calc ∑ j ∈ range (M D).primeFactors.card, (M D).factorization (p j)
            ≤ ∑ _j ∈ range (M D).primeFactors.card, (M D).factorization (p 0) :=
              sum_le_sum fun j _ => hantiM 0 j (Nat.zero_le j)
          _ = (M D).primeFactors.card * (M D).factorization (p 0) := by simp
      calc 2 * omega (M D) ≤ 2 * ((M D).primeFactors.card * (M D).factorization (p 0)) := by omega
        _ = (2 * (M D).primeFactors.card) * (M D).factorization (p 0) := by ring
        _ ≤ (2 * omega D) * P := Nat.mul_le_mul (by omega) he0_lt_P.le
        _ ≤ P ^ 2 * P := Nat.mul_le_mul_right P hom_le_P2
        _ = P ^ 3 := by ring
    have hlogM : Nat.log 2 (omega (M D)) ≤ 3 * P := by
      have h1 : omega (M D) ≤ P ^ 3 := by omega
      have h2 : P ^ 3 < 2 ^ (3 * P) := by
        have hlt : P < 2 ^ P := Nat.lt_two_pow_self
        calc P ^ 3 = P * (P * P) := by ring
          _ < 2 ^ P * (2 ^ P * 2 ^ P) := Nat.mul_lt_mul'' hlt (Nat.mul_lt_mul'' hlt hlt)
          _ = 2 ^ (3 * P) := by rw [← pow_add, ← pow_add]; congr 1; ring
      by_cases h0 : omega (M D) = 0
      · simp [h0]
      · exact (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr (lt_of_le_of_lt h1 h2) |>.le
    calc 2 * omega (M D) * (Nat.log 2 (omega (M D)) + 4)
        ≤ P ^ 3 * (3 * P + 4) := Nat.mul_le_mul homM_le (by omega)
      _ < 2 ^ P := cube_poly_lt_pow_two P (by omega)
  · -- 4 * s ≤ ∑ j ∈ Ico (r - 1) s, (M D).factorization (p j)
    set r := D.primeFactors.card
    set s := (M D).primeFactors.card
    set K := ∑ i ∈ Ico t r, D.factorization (p i)
    have hs_ub : 4 * s ≤ 4 * K + r * p t := by
      have hom_split : omega D = (∑ i ∈ range t, D.factorization (p i)) + K := by
        rw [omega_eq_sum_range hantiD]
        exact (Finset.sum_range_add_sum_Ico (fun i => D.factorization (p i)) htr.le).symm
      have hsmall_sum : ∑ i ∈ range t, D.factorization (p i) ≤ t * p t := by
        calc ∑ i ∈ range t, D.factorization (p i)
            ≤ ∑ _i ∈ range t, D.factorization (p 0) :=
              sum_le_sum fun i _ => hantiD 0 i (Nat.zero_le i)
          _ = t * D.factorization (p 0) := by simp
          _ ≤ t * p t := Nat.mul_le_mul_left t hc0.le
      nlinarith
    have hK'_lb : (K - (r - 1)) * (p t - 1) + (s - K) ≤
        ∑ j ∈ Ico (r - 1) s, (M D).factorization (p j) := by
      have hsplit : ∑ j ∈ Ico (r - 1) s, (M D).factorization (p j) =
          (∑ j ∈ Ico (r - 1) K, (M D).factorization (p j)) +
          (∑ j ∈ Ico K s, (M D).factorization (p j)) :=
        (sum_Ico_consecutive (fun j => (M D).factorization (p j)) (by omega) hK_le_s).symm
      rw [hsplit]
      have h1 : (K - (r - 1)) * (p t - 1) ≤ ∑ j ∈ Ico (r - 1) K, (M D).factorization (p j) := by
        calc (K - (r - 1)) * (p t - 1)
            = ∑ _j ∈ Ico (r - 1) K, (p t - 1) := by simp
          _ ≤ ∑ j ∈ Ico (r - 1) K, (M D).factorization (p j) :=
              sum_le_sum fun j hj => he_ge j (mem_Ico.mp hj).2
      have h2 : s - K ≤ ∑ j ∈ Ico K s, (M D).factorization (p j) := by
        calc s - K = ∑ _j ∈ Ico K s, 1 := by simp
          _ ≤ ∑ j ∈ Ico K s, (M D).factorization (p j) :=
              sum_le_sum fun j hj => anti_fp hantiM (mem_Ico.mp hj).2
      omega
    exact le_trans (arith_K_step (by omega) hpt20 h4rK hK_le_s hs_ub) hK'_lb

/-! ### Base cases: `a 2 = 9` through `Inv (a 8)` -/

lemma a_succ_eq_M {n : ℕ} (hn : 1 ≤ n) (hpos : 1 ≤ a n)
    (hdvd : a n ∣ M (a n)) :
    a (n + 1) = M (a n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change sInf {k : ℕ | 0 < k ∧ a (m + 1) ∣ k ∧
    k.divisors.card = a (m + 1)} = M (a (m + 1))
  apply le_antisymm
  · exact Nat.sInf_le ⟨M_pos hpos, hdvd, M_dc hpos⟩
  · have hne : {k : ℕ | 0 < k ∧ a (m + 1) ∣ k ∧
        k.divisors.card = a (m + 1)}.Nonempty :=
      ⟨M (a (m + 1)), M_pos hpos, hdvd, M_dc hpos⟩
    have hmem := Nat.sInf_mem hne
    exact M_le hmem.1 hmem.2.2

lemma p5 : p 5 = 13 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p6 : p 6 = 17 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p7 : p 7 = 19 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p8 : p 8 = 23 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p9 : p 9 = 29 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p10 : p 10 = 31 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p11 : p 11 = 37 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p12 : p 12 = 41 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p13 : p 13 = 43 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p14 : p 14 = 47 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p15 : p 15 = 53 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p16 : p 16 = 59 := p_eq_of_count (by decide) (by rw [Nat.count_eq_card_filter_range]; decide)
lemma p_le_of_list {s N : ℕ} {L : List ℕ}
    (hlen : s < L.length) (hsort : L.Pairwise (· < ·))
    (hmem : ∀ q ∈ L, q.Prime ∧ q ≤ N) : p s ≤ N := by
  by_contra hgt
  have hnodup : L.Nodup := hsort.imp (fun h => ne_of_lt h)
  have hsub : L.toFinset ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
    intro q hq
    rw [List.mem_toFinset] at hq
    exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hmem q hq).1.pos, (hmem q hq).2⟩, (hmem q hq).1⟩
  have hle := p_count_le N s (Nat.lt_of_not_ge hgt)
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
  have := card_le_card hsub
  omega

lemma p_56_le : p 56 ≤ 269 := by
  refine p_le_of_list (L := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,
    229,233,239,241,251,257,263,269]) (by decide) (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num⟩

lemma p_55_le : p 55 ≤ 263 := by
  have hlt : p 55 < p 56 := pSM (by omega)
  have hle : p 56 ≤ 269 := p_56_le
  have hne : p 55 ≠ 268 ∧ p 55 ≠ 267 ∧ p 55 ≠ 266 ∧ p 55 ≠ 265 ∧ p 55 ≠ 264 := by
    have hp := pP 55
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (rw [h] at hp; norm_num at hp)
  omega

lemma om_bn (s : ℕ) (e : ℕ → ℕ) :
    omega (bn s e) = ∑ i ∈ range s, e i := by
  unfold omega
  have hsub : (bn s e).primeFactors ⊆ (range s).image p := by
    intro q hq
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, bn_f] at hq
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
    split_ifs at hne with hqp
    · rw [mem_image]; exact ⟨i, hi, hqp.symm⟩
    · contradiction
  have hsum : ∑ q ∈ (bn s e).primeFactors, (bn s e).factorization q =
      ∑ q ∈ (range s).image p, (bn s e).factorization q := by
    refine sum_subset hsub fun q _ hq => ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hq
    exact hq
  rw [hsum, sum_image (fun i _ j _ h => pSM.injective h)]
  refine sum_congr rfl fun i hi => ?_
  rw [bn_fp, if_pos (mem_range.mp hi)]

lemma a_two : a 2 = 9 := by
  change sInf {k : ℕ | 0 < k ∧ 3 ∣ k ∧ k.divisors.card = 3} = 9
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by norm_num, by decide⟩
  · refine le_csInf ⟨9, by norm_num, by norm_num, by decide⟩ ?_
    intro k ⟨hkpos, h3dvd, hcard⟩
    by_contra hlt
    have hk9 : k < 9 := Nat.lt_of_not_ge hlt
    have : k = 3 ∨ k = 6 := by omega
    rcases this with rfl | rfl <;> exact absurd hcard (by decide)

lemma M_nine : M 9 = 36 := by
  apply le_antisymm
  · exact M_le (by norm_num) (by decide)
  · refine le_csInf (M_set_nonempty (by norm_num)) ?_
    intro k ⟨hkpos, hcard⟩
    by_contra hlt
    have hk36 : k ∈ Ico 1 36 := mem_Ico.mpr ⟨hkpos, Nat.lt_of_not_ge hlt⟩
    have hall : ∀ x ∈ Ico 1 36, x.divisors.card ≠ 9 := by decide
    exact hall k hk36 hcard

lemma bn_dvd {r1 r2 : ℕ} {e1 e2 : ℕ → ℕ} (hr : r1 ≤ r2) (he : ∀ i < r1, e1 i ≤ e2 i) :
    bn r1 e1 ∣ bn r2 e2 := by
  rw [← Nat.factorization_le_iff_dvd (bn_pos _ _).ne' (bn_pos _ _).ne']
  intro q
  rw [bn_f, bn_f]
  calc ∑ i ∈ range r1, (if q = p i then e1 i else 0)
      ≤ ∑ i ∈ range r1, (if q = p i then e2 i else 0) :=
        sum_le_sum fun i hi => by split_ifs; exact he i (mem_range.mp hi); rfl
    _ ≤ ∑ i ∈ range r2, (if q = p i then e2 i else 0) :=
        sum_le_sum_of_subset (range_mono hr)

lemma M_cs {D j : ℕ} (hD : 1 ≤ D) (hj : j < (M D).primeFactors.card)
    (hnp : ¬ ((M D).factorization (p j) + 1).Prime) :
    ∃ u v, v.Prime ∧ 2 ≤ v ∧ v ≤ u ∧ (M D).factorization (p j) + 1 = u * v ∧
      p j ^ u ≤ p (M D).primeFactors.card := by
  have hge2 : 2 ≤ (M D).factorization (p j) + 1 := by
    have := anti_fp (fun _ _ h => M_anti hD h) hj; omega
  let v := ((M D).factorization (p j) + 1).minFac
  have hvp : v.Prime := Nat.minFac_prime (by omega)
  let u := ((M D).factorization (p j) + 1) / v
  have huv : (M D).factorization (p j) + 1 = u * v := by
    rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
  have hvu : v ≤ u := by
    have hsq : v ^ 2 ≤ (M D).factorization (p j) + 1 := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  exact ⟨u, v, hvp, hvp.two_le, hvu, huv, M_split hD hj (le_trans hvp.two_le hvu) hvp.two_le huv⟩

lemma a_three : a 3 = 36 := by
  have h := a_succ_eq_M (n := 2) (by norm_num) (by rw [a_two]; norm_num)
    (by rw [a_two, M_nine]; norm_num)
  rw [a_two, M_nine] at h; exact h

lemma list_prod_map_range (s : ℕ) (f : ℕ → ℕ) :
    ((List.range s).map f).prod = ∏ i ∈ range s, f i := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_succ, ih]
    simp

/-- If every factor `(M D).factorization (p j) + 1` for `j < s` is prime, and `L` is the
non-increasing list of prime factors of `D`, then `M D = bn L.length (fun i => L.getD i 0 - 1)`. -/
lemma M_allP {D : ℕ} (hD : 1 ≤ D) {L : List ℕ}
    (hL_sorted : L.Pairwise (· ≥ ·))
    (hL_prime : ∀ q ∈ L, q.Prime)
    (hL_prod : L.prod = D)
    (hall : ∀ j < (M D).primeFactors.card, ((M D).factorization (p j) + 1).Prime) :
    M D = bn L.length (fun i => L.getD i 0 - 1) := by
  let L' := (List.range (M D).primeFactors.card).map (fun j => (M D).factorization (p j) + 1)
  have hL'_prime : ∀ q ∈ L', q.Prime := by
    intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨j, hj, rfl⟩; exact hall j (List.mem_range.mp hj)
  have hL'_prod : L'.prod = D := by rw [list_prod_map_range, M_ps hD]
  have hperm : L'.Perm L :=
    (Nat.primeFactorsList_unique hL'_prod hL'_prime).trans (Nat.primeFactorsList_unique hL_prod hL_prime).symm
  have hL'_sorted : L'.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Nat.add_le_add_right (M_anti hD h.le) 1
  have hLeq : L' = L := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hL'_sorted hL_sorted
  have hs_eq : (M D).primeFactors.card = L.length := by simpa [L'] using congrArg List.length hLeq
  rw [anti_eq (M_pos hD) (fun _ _ h => M_anti hD h)]
  unfold bn; rw [hs_eq]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < L.length := mem_range.mp hi
  have hget : L'.getD i 0 = L.getD i 0 := by rw [hLeq]
  have hget' : L'.getD i 0 = (M D).factorization (p i) + 1 := by
    change ((List.range (M D).primeFactors.card).map _).getD i 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [hs_eq, hi'])]; simp
  rw [hget'] at hget; congr 1; dsimp only; omega

lemma M_oneC {D c : ℕ} (hD : 1 ≤ D) (hc2 : 2 ≤ c) {L : List ℕ}
    (hL_sorted : L.Pairwise (· ≥ ·))
    (hc_top : ∀ q ∈ L.tail, q.Prime ∧ q ≤ c)
    (hL_head : L.head? = some c)
    (hL_tail_prod : c * L.tail.prod = D)
    (he0 : (M D).factorization (p 0) + 1 = c)
    (hrest_prime : ∀ j, 1 ≤ j → j < (M D).primeFactors.card → ((M D).factorization (p j) + 1).Prime) :
    M D = bn L.length (fun i => L.getD i 0 - 1) := by
  have hs_pos : 1 ≤ (M D).primeFactors.card := by
    by_contra hs0
    have h0 := anti_f0 (fun _ _ h => M_anti hD h) (show (M D).primeFactors.card ≤ 0 by omega)
    rw [h0] at he0; omega
  let R' := (List.range ((M D).primeFactors.card - 1)).map (fun j => (M D).factorization (p (j + 1)) + 1)
  have hR'_prime : ∀ q ∈ R', q.Prime := by
    intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨j, hj, rfl⟩
    exact hrest_prime (j + 1) (by omega) (by have := List.mem_range.mp hj; omega)
  have hR'_prod : c * R'.prod = D := by
    have h1 : ∏ j ∈ range (M D).primeFactors.card, ((M D).factorization (p j) + 1) =
        ((M D).factorization (p 0) + 1) *
        ∏ j ∈ range ((M D).primeFactors.card - 1), ((M D).factorization (p (j + 1)) + 1) := by
      have hs1 : (M D).primeFactors.card = ((M D).primeFactors.card - 1) + 1 := by omega
      conv_lhs => rw [hs1, prod_range_succ']; rw [mul_comm]
    rw [← he0, list_prod_map_range, ← h1, M_ps hD]
  have hprod_eq : R'.prod = L.tail.prod := Nat.eq_of_mul_eq_mul_left (by omega) (hR'_prod.trans hL_tail_prod.symm)
  have hperm : R'.Perm L.tail :=
    (Nat.primeFactorsList_unique hprod_eq hR'_prime).trans (Nat.primeFactorsList_unique rfl (fun q hq => (hc_top q hq).1)).symm
  have hR'_sorted : R'.Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => Nat.add_le_add_right (M_anti hD (by omega)) 1
  have hL_tail_sorted : L.tail.Pairwise (· ≥ ·) := by
    cases L with
    | nil => simp at hL_head
    | cons a t => exact (List.pairwise_cons.mp hL_sorted).2
  have hReq : R' = L.tail := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hR'_sorted hL_tail_sorted
  have hL_cons : L = c :: L.tail := by
    cases L with
    | nil => simp at hL_head
    | cons a t => simp at hL_head; subst hL_head; rfl
  have hs_eq : (M D).primeFactors.card = L.length := by
    have := congrArg List.length hReq; simp [R'] at this; rw [hL_cons]; simp; omega
  rw [anti_eq (M_pos hD) (fun _ _ h => M_anti hD h)]
  unfold bn; rw [hs_eq]
  refine prod_congr rfl fun i hi => ?_
  have hi' : i < L.length := mem_range.mp hi
  cases i with
  | zero => rw [hL_cons]; simp only [List.getD_cons_zero]; congr 1; omega
  | succ k =>
    have hk : k < L.tail.length := by rw [List.length_tail]; omega
    have hget : R'.getD k 0 = L.tail.getD k 0 := by rw [hReq]
    have hget' : R'.getD k 0 = (M D).factorization (p (k + 1)) + 1 := by
      change ((List.range ((M D).primeFactors.card - 1)).map _).getD k 0 = _
      rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
    rw [hget'] at hget; rw [hL_cons]; simp only [List.getD_cons_succ]; rw [← hget]; simp

lemma M_36 : M 36 = 1260 := by
  have h1260 : bn 4 (fun i => [2, 2, 1, 1].getD i 0) = 1260 := by
    unfold bn; simp [prod_range_succ, p0, p1, p2_, p3]
  have hcard : (1260 : ℕ).divisors.card = 36 := by
    rw [← h1260, bn_dc]; simp [prod_range_succ]
  have hle1260 : M 36 ≤ 1260 := M_le (by norm_num) hcard
  have h36 : bn 2 (fun i => [2, 2].getD i 0) = 36 := by
    unfold bn; simp [prod_range_succ, p0, p1]
  have hs_le : (M 36).primeFactors.card ≤ 4 := by
    have := M_so (by norm_num : 1 ≤ 36)
    have hom : omega 36 = 4 := by rw [← h36, om_bn]; simp [sum_range_succ]
    omega
  have hps_le : p (M 36).primeFactors.card ≤ 11 :=
    le_trans (pSM.monotone hs_le) (by rw [p4])
  have hrest : ∀ j, 1 ≤ j → j < (M 36).primeFactors.card → ((M 36).factorization (p j) + 1).Prime := by
    intro j hj1 hjs
    by_contra hnp
    obtain ⟨u, v, _, hv2, hvu, huv, hsplit⟩ := M_cs (by norm_num) hjs hnp
    have hpj3 : 3 ≤ p j := by rw [← p1]; exact pSM.monotone hj1
    have h3u : 3 ^ u ≤ 11 := le_trans (Nat.pow_le_pow_left hpj3 u) (le_trans hsplit hps_le)
    have hu2 : u = 2 := by
      by_contra hne; have : 3 ^ 3 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
    have hv2' : v = 2 := by omega
    have hj1' : j = 1 := by
      by_contra hne; have hpj5 : 5 ≤ p j := by rw [← p2_]; exact pSM.monotone (by omega)
      have : 5 ^ 2 ≤ p j ^ u := by rw [hu2]; exact Nat.pow_le_pow_left hpj5 2
      norm_num at this; omega
    have h4 : (M 36).factorization (p 1) + 1 = 4 := by subst hj1'; rw [huv, hu2, hv2']
    have he0_ge4 : 4 ≤ (M 36).factorization (p 0) + 1 := by
      have := M_anti (by norm_num : 1 ≤ 36) (Nat.zero_le 1); omega
    have hmul : ((M 36).factorization (p 0) + 1) * 4 ∣ 36 := by
      rw [← h4]
      conv_rhs => rw [← M_ps (by norm_num : 1 ≤ 36)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (M 36).primeFactors.card := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [mem_range]; rcases hx with rfl | rfl <;> omega
      simpa [prod_pair] using prod_dvd_prod_of_subset _ _ (fun j => (M 36).factorization (p j) + 1) hsub
    have h9 : (M 36).factorization (p 0) + 1 = 9 := by
      rcases hmul with ⟨k, hk⟩
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    have hs2 : (M 36).primeFactors.card = 2 := by
      by_contra hne
      have hs3 : 3 ≤ (M 36).primeFactors.card := by omega
      have hprod := M_ps (by norm_num : 1 ≤ 36)
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (M 36).primeFactors.card := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [mem_range]; rcases hx with rfl | rfl | rfl <;> omega
      have hge2 : 2 ≤ (M 36).factorization (p 2) + 1 := by
        have := anti_fp (fun _ _ h => M_anti (by norm_num) h) (by omega : 2 < (M 36).primeFactors.card); omega
      have hd := prod_dvd_prod_of_subset _ _ (fun j => (M 36).factorization (p j) + 1) hsub
      rw [hprod] at hd
      have hle := Nat.le_of_dvd (by norm_num) hd
      simp only [prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        prod_pair (by decide : (1 : ℕ) ≠ 2), h9, h4] at hle
      omega
    have hm_ge : 2 ^ 8 * 3 ^ 3 ≤ M 36 := by
      rw [anti_eq (M_pos (by norm_num : 1 ≤ 36)) (fun _ _ h => M_anti (by norm_num) h)]
      unfold bn; rw [hs2, prod_range_succ, prod_range_one]
      have h0e : (M 36).factorization (p 0) = 8 := by omega
      have h1e : (M 36).factorization (p 1) = 3 := by omega
      dsimp only; rw [h0e, h1e, p0, p1]
    norm_num at hm_ge; omega
  have hall : ∀ j < (M 36).primeFactors.card, ((M 36).factorization (p j) + 1).Prime := by
    intro j hjs
    by_cases hj1 : 1 ≤ j
    · exact hrest j hj1 hjs
    · have hj0 : j = 0 := by omega
      subst hj0
      by_contra hnp
      obtain ⟨u, v, hvp, hv2, hvu, huv, hsplit⟩ := M_cs (by norm_num) hjs hnp
      rw [p0] at hsplit
      have hu3 : u ≤ 3 := by
        by_contra hgt; have : 2 ^ 4 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
      have hcdvd : (M 36).factorization (p 0) + 1 ∣ 36 := by
        conv_rhs => rw [← M_ps (by norm_num : 1 ≤ 36)]
        exact dvd_prod_of_mem (fun j => (M 36).factorization (p j) + 1) (mem_range.mpr hjs)
      have hc : (M 36).factorization (p 0) + 1 = 4 ∨ (M 36).factorization (p 0) + 1 = 6 ∨
          (M 36).factorization (p 0) + 1 = 9 := by
        interval_cases u <;> interval_cases v <;> omega
      rcases hc with hc | hc | hc
      · have hm := M_oneC (D := 36) (c := 4) (by norm_num) (by norm_num)
          (L := [4, 3, 3]) (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨by norm_num, by norm_num⟩)
          rfl (by decide) hc hrest
        rw [hm] at hle1260; unfold bn at hle1260
        simp [prod_range_succ, p0, p1, p2_] at hle1260
      · have hm := M_oneC (D := 36) (c := 6) (by norm_num) (by norm_num)
          (L := [6, 3, 2]) (by decide) (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
          rfl (by decide) hc hrest
        rw [hm] at hle1260; unfold bn at hle1260
        simp [prod_range_succ, p0, p1, p2_] at hle1260
      · have hm := M_oneC (D := 36) (c := 9) (by norm_num) (by norm_num)
          (L := [9, 2, 2]) (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨by norm_num, by norm_num⟩)
          rfl (by decide) hc hrest
        rw [hm] at hle1260; unfold bn at hle1260
        simp [prod_range_succ, p0, p1, p2_] at hle1260
  have hres := M_allP (D := 36) (by norm_num) (L := [3, 3, 2, 2]) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num) (by decide) hall
  rw [hres]; unfold bn; simp [prod_range_succ, p0, p1, p2_, p3]

lemma a_four : a 4 = 1260 := by
  have h := a_succ_eq_M (n := 3) (by norm_num) (by rw [a_three]; norm_num)
    (by rw [a_three, M_36]; norm_num)
  rw [a_three, M_36] at h; exact h

/-- `a 5 = M 1260 = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13`. -/
lemma M_1260 : M 1260 = bn 6 (fun i => [6, 4, 2, 2, 1, 1].getD i 0) := by
  have h1260 : bn 4 (fun i => [2, 2, 1, 1].getD i 0) = 1260 := by
    unfold bn; simp [prod_range_succ, p0, p1, p2_, p3]
  have hs_le : (M 1260).primeFactors.card ≤ 6 := by
    have := M_so (by norm_num : 1 ≤ 1260)
    have hom : omega 1260 = 6 := by rw [← h1260, om_bn]; simp [sum_range_succ]
    omega
  have hps_le : p (M 1260).primeFactors.card ≤ 17 :=
    le_trans (pSM.monotone hs_le) (by rw [p6])
  have hu5 := M_unm (D := 1260) (by norm_num) (by norm_num) (by omega : p (M 1260).primeFactors.card < 2 ^ 5)
  have hu7 := M_unm (D := 1260) (by norm_num) (by norm_num) (by omega : p (M 1260).primeFactors.card < 2 ^ 7)
  rw [show (1260 : ℕ).factorization 5 = 1 by rw [← h1260, ← p2_, bn_fp]; simp] at hu5
  rw [show (1260 : ℕ).factorization 7 = 1 by rw [← h1260, ← p3, bn_fp]; simp] at hu7
  obtain ⟨j7, hj7⟩ := card_pos.mp (by omega : 0 < ((range (M 1260).primeFactors.card).filter (fun j => (M 1260).factorization (p j) + 1 = 7)).card)
  obtain ⟨j5, hj5⟩ := card_pos.mp (by omega : 0 < ((range (M 1260).primeFactors.card).filter (fun j => (M 1260).factorization (p j) + 1 = 5)).card)
  rw [mem_filter, mem_range] at hj7 hj5
  have he0_ge7 : 7 ≤ (M 1260).factorization (p 0) + 1 := by
    have := M_anti (by norm_num : 1 ≤ 1260) (Nat.zero_le j7); omega
  have he1_ge5 : 5 ≤ (M 1260).factorization (p 1) + 1 := by
    have hne : j7 ≠ j5 := fun h => by subst h; omega
    by_cases h1 : 1 ≤ j5
    · have := M_anti (by norm_num : 1 ≤ 1260) h1; omega
    · have := M_anti (by norm_num : 1 ≤ 1260) (show 1 ≤ j7 by omega); omega
  have hrest_prime : ∀ j, 1 ≤ j → j < (M 1260).primeFactors.card → ((M 1260).factorization (p j) + 1).Prime := by
    intro j hj1 hjs; by_contra hnp
    obtain ⟨u, v, _, hv2, hvu, huv, hsplit⟩ := M_cs (by norm_num) hjs hnp
    have h3u : 3 ^ u ≤ 17 := le_trans (Nat.pow_le_pow_left (by rw [← p1]; exact pSM.monotone hj1) u) (le_trans hsplit hps_le)
    have hu_le2 : u ≤ 2 := by
      by_contra hgt; have : 3 ^ 3 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
    by_cases hj2 : 2 ≤ j
    · have h52 : 5 ^ 2 ≤ p j ^ u := le_trans (Nat.pow_le_pow_left (by rw [← p2_]; exact pSM.monotone hj2) 2)
        (Nat.pow_le_pow_right (pPos j) (by omega))
      norm_num at h52; omega
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1; nlinarith
  have hall_prime : ∀ j < (M 1260).primeFactors.card, ((M 1260).factorization (p j) + 1).Prime := by
    intro j hjs; by_cases hj1 : 1 ≤ j; · exact hrest_prime j hj1 hjs
    have hj0 : j = 0 := by omega
    subst hj0
    by_contra hnp
    obtain ⟨u, v, hvp, hv2, hvu, huv, hsplit⟩ := M_cs (by norm_num) hjs hnp
    rw [p0] at hsplit
    have hu4 : u ≤ 4 := by
      by_contra hgt; have : 2 ^ 5 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
    have hcdvd : (M 1260).factorization (p 0) + 1 ∣ 1260 := by
      conv_rhs => rw [← M_ps (by norm_num : 1 ≤ 1260)]
      exact dvd_prod_of_mem (fun j => (M 1260).factorization (p j) + 1) (mem_range.mpr hjs)
    have hvne4 : v ≠ 4 := fun h => by rw [h] at hvp; norm_num at hvp
    have hc9 : (M 1260).factorization (p 0) + 1 = 9 := by
      have : (u = 3 ∧ v = 3) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) := by interval_cases u <;> interval_cases v <;> omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · rw [huv] at hcdvd; norm_num at hcdvd
      · have h12 : (M 1260).factorization (p 0) + 1 = 12 := huv
        have h2 : 2 ∣ (M 1260).factorization (p 0) + 1 := by omega
        have := Nat.minFac_le_of_dvd (by norm_num) h2
        have h2' : 2 ^ 6 ≤ p (M 1260).primeFactors.card := by
          have := M_split (by norm_num : 1 ≤ 1260) hjs (by norm_num : 2 ≤ 6) (by norm_num : 2 ≤ 2) (by omega : (M 1260).factorization (p 0) + 1 = 6 * 2)
          rw [p0] at this; exact this
        norm_num at h2'; omega
    have hm9 := M_oneC (D := 1260) (c := 9) (by norm_num) (by norm_num)
      (L := [9, 7, 5, 2, 2]) (by decide)
      (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
      rfl (by decide) hc9 hrest_prime
    have hle := M_le (bn_pos 6 (fun i => [6, 4, 2, 2, 1, 1].getD i 0))
      (by show (bn 6 (fun i => [6, 4, 2, 2, 1, 1].getD i 0)).divisors.card = 1260; rw [bn_dc]; simp [prod_range_succ])
    rw [hm9] at hle; unfold bn at hle
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, prod_range_succ,
      range_zero, prod_empty, one_mul, p0, p1, p2_, p3, p4, p5] at hle
    norm_num at hle
  have hres := M_allP (D := 1260) (by norm_num) (L := [7, 5, 3, 3, 2, 2]) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num) (by decide) hall_prime
  rw [hres]; unfold bn; simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  refine prod_congr rfl fun i hi => ?_; have hi' := mem_range.mp hi; interval_cases i <;> rfl

lemma a_five : a 5 = bn 6 (fun i => [6, 4, 2, 2, 1, 1].getD i 0) := by
  have hdvd : 1260 ∣ M 1260 := by
    have h1260 : bn 4 (fun i => [2, 2, 1, 1].getD i 0) = 1260 := by
      unfold bn; simp [prod_range_succ, p0, p1, p2_, p3]
    rw [M_1260, ← h1260]
    exact bn_dvd (by norm_num) fun i hi => by interval_cases i <;> decide
  have h := a_succ_eq_M (n := 4) (by norm_num) (by rw [a_four]; norm_num) (by rw [a_four]; exact hdvd)
  rw [a_four, M_1260] at h; exact h

private def L6 : List ℕ := [12, 10, 6, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]
private noncomputable def A5 : ℕ := bn 6 (fun i => [6, 4, 2, 2, 1, 1].getD i 0)
private noncomputable def A6 : ℕ := bn 16 (fun i => L6.getD i 0)

lemma A5_pos : 0 < A5 := bn_pos _ _
lemma A6_pos : 0 < A6 := bn_pos _ _

lemma M_A5_unmerged :
    13 ≤ (M A5).factorization (p 0) + 1 ∧
    11 ≤ (M A5).factorization (p 1) + 1 ∧
    7 ≤ (M A5).factorization (p 2) + 1 ∧
    7 ≤ (M A5).factorization (p 3) + 1 ∧
    (M A5).primeFactors.card ≤ 16 ∧
    p (M A5).primeFactors.card ≤ 59 := by
  have hom : omega A5 = 16 := by
    unfold A5; rw [om_bn]; simp [sum_range_succ]
  have hs_le : (M A5).primeFactors.card ≤ 16 := by
    have := M_so A5_pos; omega
  have hps_le : p (M A5).primeFactors.card ≤ 59 := by
    calc p (M A5).primeFactors.card ≤ p 16 := pSM.monotone hs_le
      _ = 59 := p16
  have hpf_mem : ∀ i < 6, p i ∈ A5.primeFactors := by
    intro i hi
    rw [Nat.mem_primeFactors]
    refine ⟨pP i, ?_, A5_pos.ne'⟩
    have hpos : 0 < A5.factorization (p i) := by
      unfold A5; rw [bn_fp]; simp [hi]
      interval_cases i <;> norm_num
    exact Nat.Prime.dvd_iff_one_le_factorization (pP i) A5_pos.ne' |>.mpr hpos
  have hfac : ∀ i < 6, A5.factorization (p i) = [6, 4, 2, 2, 1, 1].getD i 0 := by
    intro i hi; unfold A5; rw [bn_fp]; simp [hi]
  have hK13 : 1 ≤ ∑ q ∈ A5.primeFactors.filter (fun q => 13 ≤ q), A5.factorization q := by
    have hmem : p 5 ∈ A5.primeFactors.filter (fun q => 13 ≤ q) := by
      rw [mem_filter]; exact ⟨hpf_mem 5 (by omega), by rw [p5]⟩
    calc 1 = A5.factorization (p 5) := by rw [hfac 5 (by omega)]; rfl
      _ ≤ _ := single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hK11 : 2 ≤ ∑ q ∈ A5.primeFactors.filter (fun q => 11 ≤ q), A5.factorization q := by
    have hsub : ({p 4, p 5} : Finset ℕ) ⊆ A5.primeFactors.filter (fun q => 11 ≤ q) := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rw [mem_filter]
      rcases hq with rfl | rfl
      · exact ⟨hpf_mem 4 (by omega), by rw [p4]⟩
      · exact ⟨hpf_mem 5 (by omega), by rw [p5]; omega⟩
    have hne : p 4 ≠ p 5 := (pSM (by omega : 4 < 5)).ne
    calc 2 = A5.factorization (p 4) + A5.factorization (p 5) := by
          rw [hfac 4 (by omega), hfac 5 (by omega)]; rfl
      _ = ∑ q ∈ ({p 4, p 5} : Finset ℕ), A5.factorization q := by rw [sum_pair hne]
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hK7 : 4 ≤ ∑ q ∈ A5.primeFactors.filter (fun q => 7 ≤ q), A5.factorization q := by
    have hsub : ({p 3, p 4, p 5} : Finset ℕ) ⊆ A5.primeFactors.filter (fun q => 7 ≤ q) := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rw [mem_filter]
      rcases hq with rfl | rfl | rfl
      · exact ⟨hpf_mem 3 (by omega), by rw [p3]⟩
      · exact ⟨hpf_mem 4 (by omega), by rw [p4]; omega⟩
      · exact ⟨hpf_mem 5 (by omega), by rw [p5]; omega⟩
    have hsum3 : ∑ q ∈ ({p 3, p 4, p 5} : Finset ℕ), A5.factorization q = 4 := by
      rw [sum_insert (by simp [p3, p4, p5]),
        sum_pair (by simp [p4, p5]),
        hfac 3 (by omega), hfac 4 (by omega), hfac 5 (by omega)]
      rfl
    calc 4 = ∑ q ∈ ({p 3, p 4, p 5} : Finset ℕ), A5.factorization q := hsum3.symm
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hb13 := M_unmB A5_pos (by norm_num) (by omega : p (M A5).primeFactors.card < 2 ^ 13)
  have hb11 := M_unmB A5_pos (by norm_num) (by omega : p (M A5).primeFactors.card < 2 ^ 11)
  have hb7 := M_unmB A5_pos (by norm_num) (by omega : p (M A5).primeFactors.card < 2 ^ 7)
  refine ⟨?_, ?_, ?_, ?_, hs_le, hps_le⟩
  · have := hb13.2 0 (by omega); omega
  · have := hb11.2 1 (by omega); omega
  · have := hb7.2 2 (by omega); omega
  · have := hb7.2 3 (by omega); omega

lemma M_A5_rest_prime :
    ∀ j, 1 ≤ j → j < (M A5).primeFactors.card → ((M A5).factorization (p j) + 1).Prime := by
  obtain ⟨_, he1, he2, he3, _, hps_le⟩ := M_A5_unmerged
  intro j hj1 hjs; by_contra hnp
  obtain ⟨u, v, _, hv2, hvu, huv, hsplit⟩ := M_cs A5_pos hjs hnp
  by_cases hj4 : 4 ≤ j
  · have h11 : 11 ^ 2 ≤ p j ^ u := le_trans (Nat.pow_le_pow_left (by rw [← p4]; exact pSM.monotone hj4) 2)
      (Nat.pow_le_pow_right (pPos j) (by omega))
    norm_num at h11; omega
  · by_cases hj2 : 2 ≤ j
    · have h5u : 5 ^ u ≤ 59 := le_trans (Nat.pow_le_pow_left (by rw [← p2_]; exact pSM.monotone hj2) u) (le_trans hsplit hps_le)
      have hu2 : u ≤ 2 := by
        by_contra hgt; have : 5 ^ 3 ≤ 5 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
      have : j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl <;> nlinarith
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      rw [p1] at hsplit
      have hu3 : u ≤ 3 := by
        by_contra hgt; have : 3 ^ 4 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
      nlinarith

lemma M_A5_eq_A6 : M A5 = A6 := by
  obtain ⟨he0, _, _, _, _, hps_le⟩ := M_A5_unmerged
  have hA5_val : A5 = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 := by
    unfold A5 bn; simp [prod_range_succ, p0, p1, p2_, p3, p4, p5]
  have hleA6 : M A5 ≤ A6 := M_le A6_pos (by unfold A6; rw [bn_dc, hA5_val]; simp [L6, prod_range_succ])
  have hall_prime : ∀ j < (M A5).primeFactors.card, ((M A5).factorization (p j) + 1).Prime := by
    intro j hjs; by_cases hj1 : 1 ≤ j; · exact M_A5_rest_prime j hj1 hjs
    have hj0 : j = 0 := by omega
    subst hj0
    by_contra hnp
    obtain ⟨u, v, hvp, hv2, hvu, huv, hsplit⟩ := M_cs A5_pos hjs hnp
    rw [p0] at hsplit
    have hu5 : u ≤ 5 := by
      by_contra hgt; have : 2 ^ 6 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
    have hvne4 : v ≠ 4 := fun h => by rw [h] at hvp; norm_num at hvp
    have hcases : (u = 5 ∧ v = 3) ∨ (u = 5 ∧ v = 5) := by interval_cases u <;> interval_cases v <;> omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hm15 := M_oneC (D := A5) (c := 15) A5_pos (by norm_num)
        (L := [15, 13, 11, 7, 7, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (by decide)
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
        rfl (by rw [hA5_val]; norm_num) huv M_A5_rest_prime
      rw [hm15] at hleA6; unfold A6 bn at hleA6
      simp only [L6, List.length_cons, List.length_nil, Nat.reduceAdd, prod_range_succ,
        range_zero, prod_empty, one_mul, p0, p1, p2_, p3, p4,
        p5, p6, p7, p8, p9, p10, p11, p12, p13,
        p14, p15] at hleA6
      norm_num at hleA6
    · have hm25 := M_oneC (D := A5) (c := 25) A5_pos (by norm_num)
        (L := [25, 13, 11, 7, 7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (by decide)
        (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
        rfl (by rw [hA5_val]; norm_num) huv M_A5_rest_prime
      rw [hm25] at hleA6; unfold A6 bn at hleA6
      simp only [L6, List.length_cons, List.length_nil, Nat.reduceAdd, prod_range_succ,
        range_zero, prod_empty, one_mul, p0, p1, p2_, p3, p4,
        p5, p6, p7, p8, p9, p10, p11, p12, p13,
        p14, p15] at hleA6
      norm_num at hleA6
  have hres := M_allP (D := A5) A5_pos
    (L := [13, 11, 7, 7, 5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2]) (by decide)
    (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rw [hA5_val]; norm_num) hall_prime
  rw [hres]; unfold A6 bn; simp only [L6, List.length_cons, List.length_nil, Nat.reduceAdd]
  refine prod_congr rfl fun i hi => ?_; have hi' := mem_range.mp hi; interval_cases i <;> rfl

lemma a_six : a 6 = A6 := by
  have hdvd : A5 ∣ M A5 := by
    rw [M_A5_eq_A6]; exact bn_dvd (by norm_num) fun i hi => by interval_cases i <;> decide
  have h := a_succ_eq_M (n := 5) (by norm_num) (by rw [a_five]; exact A5_pos) (by rw [a_five]; exact hdvd)
  rw [a_five] at h; exact h.trans M_A5_eq_A6

lemma A6_fp (i : ℕ) (hi : i < 16) : A6.factorization (p i) = L6.getD i 0 := by
  unfold A6; rw [bn_fp]; simp [hi]

lemma A6_pf : A6.primeFactors = (range 16).image p := by
  ext q; rw [Nat.mem_primeFactors, mem_image]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    have hpos : 0 < A6.factorization q := (Nat.Prime.dvd_iff_one_le_factorization hq A6_pos.ne').mp hdvd
    unfold A6 at hpos; rw [bn_f] at hpos
    by_contra hnot
    have hzero : ∑ i ∈ range 16, (if q = p i then L6.getD i 0 else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [show q ≠ p i from fun heq => hnot ⟨i, hi, heq.symm⟩]
    omega
  · rintro ⟨i, hi, rfl⟩
    have hi' := mem_range.mp hi
    refine ⟨pP i, ?_, A6_pos.ne'⟩
    rw [Nat.Prime.dvd_iff_one_le_factorization (pP i) A6_pos.ne', A6_fp i hi']
    interval_cases i <;> decide

lemma A6_sf (k : ℕ) :
    ∑ q ∈ A6.primeFactors.filter (fun q => p k ≤ q), A6.factorization q =
      ∑ i ∈ Ico k 16, L6.getD i 0 := by
  have hfilt : A6.primeFactors.filter (fun q => p k ≤ q) = (Ico k 16).image p := by
    rw [A6_pf]
    ext q; simp only [mem_filter, mem_image, mem_range, mem_Ico]
    exact ⟨fun ⟨⟨i, hi, h⟩, hle⟩ => ⟨i, ⟨pSM.le_iff_le.mp (h ▸ hle), hi⟩, h⟩,
      fun ⟨i, ⟨hki, hi⟩, h⟩ => ⟨⟨i, hi, h⟩, h ▸ pSM.monotone hki⟩⟩
  rw [hfilt, sum_image (fun a _ b _ h => pSM.injective h)]
  exact sum_congr rfl fun i hi => A6_fp i (mem_Ico.mp hi).2

/-- Properties of `a 7 = M A6`. -/
lemma a_seven_props :
    a 7 = M A6 ∧
    22 ≤ (M A6).primeFactors.card ∧
    (M A6).primeFactors.card ≤ 56 ∧
    (M A6).factorization (p 0) ≤ 52 ∧
    (∀ j < 22, 10 ≤ (M A6).factorization (p j)) ∧
    (∀ j < 18, 12 ≤ (M A6).factorization (p j)) ∧
    (∀ j < 14, 16 ≤ (M A6).factorization (p j)) ∧
    (∀ j < 12, 18 ≤ (M A6).factorization (p j)) ∧
    (∀ j < 10, 22 ≤ (M A6).factorization (p j)) ∧
    (∀ j < 8, 28 ≤ (M A6).factorization (p j)) ∧
    omega (M A6) ≤ 974 := by
  have hom6 : omega A6 = 56 := by unfold A6; rw [om_bn]; simp [L6, sum_range_succ]
  have hs_le : (M A6).primeFactors.card ≤ 56 := by have := M_so A6_pos; omega
  have hps_le : p (M A6).primeFactors.card ≤ 269 := le_trans (pSM.monotone hs_le) p_56_le
  have hsmall : ∀ k, 4 ≤ k → p (M A6).primeFactors.card < 2 ^ p k := fun k hk => by
    have hpow : 2 ^ 11 ≤ 2 ^ p k := Nat.pow_le_pow_right (by norm_num) (by rw [← p4]; exact pSM.monotone hk)
    norm_num at hpow; omega
  have hb4 := M_unmB A6_pos (pP 4).two_le (hsmall 4 (by omega))
  have hb5 := M_unmB A6_pos (pP 5).two_le (hsmall 5 (by omega))
  have hb6 := M_unmB A6_pos (pP 6).two_le (hsmall 6 (by omega))
  have hb7 := M_unmB A6_pos (pP 7).two_le (hsmall 7 (by omega))
  have hb8 := M_unmB A6_pos (pP 8).two_le (hsmall 8 (by omega))
  have hb9 := M_unmB A6_pos (pP 9).two_le (hsmall 9 (by omega))
  rw [A6_sf 4, show ∑ i ∈ Ico 4 16, L6.getD i 0 = 22 by decide, p4] at hb4
  rw [A6_sf 5, show ∑ i ∈ Ico 5 16, L6.getD i 0 = 18 by decide, p5] at hb5
  rw [A6_sf 6, show ∑ i ∈ Ico 6 16, L6.getD i 0 = 14 by decide, p6] at hb6
  rw [A6_sf 7, show ∑ i ∈ Ico 7 16, L6.getD i 0 = 12 by decide, p7] at hb7
  rw [A6_sf 8, show ∑ i ∈ Ico 8 16, L6.getD i 0 = 10 by decide, p8] at hb8
  rw [A6_sf 9, show ∑ i ∈ Ico 9 16, L6.getD i 0 = 8 by decide, p9] at hb9
  have hdvd : A6 ∣ M A6 := by
    rw [← Nat.factorization_le_iff_dvd A6_pos.ne' (M_pos A6_pos).ne']
    intro q; by_cases hq : q ∈ A6.primeFactors
    · rw [A6_pf, mem_image] at hq; rcases hq with ⟨i, hi, rfl⟩
      have hi' := mem_range.mp hi; rw [A6_fp i hi']
      have h12 : 12 ≤ (M A6).factorization (p i) := hb5.2 i (by omega)
      have hle12 : L6.getD i 0 ≤ 12 := by interval_cases i <;> decide
      omega
    · rw [← Nat.support_factorization] at hq; rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
  have ha7 : a 7 = M A6 := by
    have h := a_succ_eq_M (n := 6) (by norm_num) (by rw [a_six]; exact A6_pos) (by rw [a_six]; exact hdvd)
    rw [a_six] at h; exact h
  have he0_le : (M A6).factorization (p 0) ≤ 52 := by
    by_cases hp : ((M A6).factorization (p 0) + 1).Prime
    · have hdvd0 : (M A6).factorization (p 0) + 1 ∣ A6 := by
        conv_rhs => rw [← M_ps A6_pos]
        exact dvd_prod_of_mem (fun j => (M A6).factorization (p j) + 1)
          (mem_range.mpr (by have := hb4.1; omega))
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdvd0, A6_pos.ne'⟩
      rw [A6_pf, mem_image] at hmem; rcases hmem with ⟨i, hi, hiq⟩
      have hle53 : p i ≤ 53 := by rw [← p15]; exact pSM.monotone (by have := mem_range.mp hi; omega)
      omega
    · obtain ⟨u, v, hvp, hv2, hvu, huv, hsplit⟩ := M_cs A6_pos (by have := hb4.1; omega) hp
      rw [p0] at hsplit
      have hu8 : u ≤ 8 := by
        by_contra hgt; have : 2 ^ 9 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
      by_cases hu8' : u = 8
      · have h2' : 2 ^ (4 * v) ≤ p (M A6).primeFactors.card := by
          have := M_split A6_pos (by have := hb4.1; omega : 0 < (M A6).primeFactors.card) (by omega : 2 ≤ 4 * v) (by norm_num : 2 ≤ 2) (by rw [huv, hu8']; ring)
          rw [p0] at this; exact this
        have hv_eq2 : v = 2 := by
          by_contra hne; have : 2 ^ 12 ≤ 2 ^ (4 * v) := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
        rw [hu8', hv_eq2] at huv; omega
      · have : u ≤ 7 := by omega
        nlinarith
  -- Upper bound on omega (M A6) ≤ 974
  have hom7 : omega (M A6) ≤ 974 := by
    have hanti : ∀ i j, i ≤ j → (M A6).factorization (p j) ≤ (M A6).factorization (p i) :=
      fun _ _ h => M_anti A6_pos h
    have hom_eq : omega (M A6) = ∑ j ∈ range (M A6).primeFactors.card, (M A6).factorization (p j) := by
      unfold omega
      conv_lhs => rw [anti_pf hanti]
      rw [sum_image (fun a _ b _ h => pSM.injective h)]
    rw [hom_eq]
    let S := range (M A6).primeFactors.card
    let S_big := S.filter (fun j => ((M A6).factorization (p j) + 1).Prime ∧ 11 ≤ (M A6).factorization (p j) + 1)
    let S_small := S.filter (fun j => ((M A6).factorization (p j) + 1).Prime ∧ (M A6).factorization (p j) + 1 < 11)
    let S_comp := S.filter (fun j => ¬ ((M A6).factorization (p j) + 1).Prime)
    have hcover : S ⊆ S_big ∪ (S_small ∪ S_comp) := by
      intro j hj
      simp only [mem_union, S_big, S_small, S_comp, mem_filter]
      by_cases hp : ((M A6).factorization (p j) + 1).Prime
      · by_cases h11 : 11 ≤ (M A6).factorization (p j) + 1
        · exact Or.inl ⟨hj, hp, h11⟩
        · exact Or.inr (Or.inl ⟨hj, hp, by omega⟩)
      · exact Or.inr (Or.inr ⟨hj, hp⟩)
    have hle_sum : ∑ j ∈ S, (M A6).factorization (p j) ≤
        (∑ j ∈ S_big, (M A6).factorization (p j)) +
        (∑ j ∈ S_small, (M A6).factorization (p j)) +
        (∑ j ∈ S_comp, (M A6).factorization (p j)) := by
      have h1 := sum_le_sum_of_subset (f := fun j => (M A6).factorization (p j)) hcover
      have h2 := sum_union_inter (s₁ := S_big) (s₂ := S_small ∪ S_comp) (f := fun j => (M A6).factorization (p j))
      have h3 := sum_union_inter (s₁ := S_small) (s₂ := S_comp) (f := fun j => (M A6).factorization (p j))
      omega
    -- Bound S_big ≤ 502
    have hbig : ∑ j ∈ S_big, (M A6).factorization (p j) ≤ 502 := by
      let Q := (Ico 4 16).image p
      have hsub : S_big ⊆ Q.biUnion (fun q => S.filter (fun j => (M A6).factorization (p j) + 1 = q)) := by
        intro j hj
        simp only [S_big, mem_filter] at hj
        rw [mem_biUnion]
        have hdvdj : (M A6).factorization (p j) + 1 ∣ A6 := by
          conv_rhs => rw [← M_ps A6_pos]
          exact dvd_prod_of_mem (fun j => (M A6).factorization (p j) + 1) hj.1
        have hmem : (M A6).factorization (p j) + 1 ∈ A6.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hj.2.1, hdvdj, A6_pos.ne'⟩
        rw [A6_pf, mem_image] at hmem
        rcases hmem with ⟨i, hi, hiq⟩
        have hi4 : 4 ≤ i := by
          by_contra hlt
          have : p i ≤ p 3 := pSM.monotone (by omega)
          rw [p3] at this; omega
        refine ⟨p i, mem_image.mpr ⟨i, mem_Ico.mpr ⟨hi4, mem_range.mp hi⟩, rfl⟩, ?_⟩
        rw [mem_filter]; exact ⟨hj.1, hiq.symm⟩
      have hdisj : Set.PairwiseDisjoint (Q : Set ℕ)
          (fun q => S.filter (fun j => (M A6).factorization (p j) + 1 = q)) := by
        intro q1 _ q2 _ hne; change Disjoint _ _; rw [disjoint_left]
        intro j h1 h2; rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      calc ∑ j ∈ S_big, (M A6).factorization (p j)
          ≤ ∑ j ∈ Q.biUnion (fun q => S.filter (fun j => (M A6).factorization (p j) + 1 = q)),
              (M A6).factorization (p j) := sum_le_sum_of_subset hsub
        _ = ∑ q ∈ Q, ∑ j ∈ S.filter (fun j => (M A6).factorization (p j) + 1 = q),
              (M A6).factorization (p j) := sum_biUnion hdisj
        _ = ∑ q ∈ Q, (S.filter (fun j => (M A6).factorization (p j) + 1 = q)).card * (q - 1) := by
            refine sum_congr rfl fun q _ => ?_
            have hcongr : ∑ j ∈ S.filter (fun j => (M A6).factorization (p j) + 1 = q),
                (M A6).factorization (p j) =
                ∑ _j ∈ S.filter (fun j => (M A6).factorization (p j) + 1 = q), (q - 1) :=
              sum_congr rfl fun j hj => by rw [mem_filter] at hj; omega
            rw [hcongr, sum_const, smul_eq_mul]
        _ = ∑ i ∈ Ico 4 16,
              (S.filter (fun j => (M A6).factorization (p j) + 1 = p i)).card * (p i - 1) := by
            rw [sum_image (fun a _ b _ h => pSM.injective h)]
        _ = ∑ i ∈ Ico 4 16, A6.factorization (p i) * (p i - 1) := by
            refine sum_congr rfl fun i hi => ?_
            rw [M_unm A6_pos (pP i) (hsmall i (mem_Ico.mp hi).1)]
        _ = ∑ i ∈ Ico 4 16, L6.getD i 0 * (p i - 1) := by
            refine sum_congr rfl fun i hi => ?_
            rw [A6_fp i (mem_Ico.mp hi).2]
        _ = 502 := by
            have hIco : Ico 4 16 = {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
            rw [hIco]
            simp only [L6, sum_insert, mem_insert, mem_singleton, sum_singleton,
              Nat.reduceEqDiff, or_self, not_false_eq_true, p4, p5, p6, p7, p8,
              p9, p10, p11, p12, p13, p14, p15]
            decide
    -- Bound S_small ≤ 336
    have hsmall_sum : ∑ j ∈ S_small, (M A6).factorization (p j) ≤ 336 := by
      calc ∑ j ∈ S_small, (M A6).factorization (p j)
          ≤ ∑ _j ∈ S_small, 6 := sum_le_sum fun j hj => by
            simp only [S_small, mem_filter] at hj
            have hle7 : (M A6).factorization (p j) + 1 ≤ 7 := by
              by_contra hgt
              have : (M A6).factorization (p j) + 1 = 8 ∨ (M A6).factorization (p j) + 1 = 9 ∨
                  (M A6).factorization (p j) + 1 = 10 := by omega
              rcases this with h | h | h <;> (rw [h] at hj; norm_num at hj)
            omega
        _ = S_small.card * 6 := by rw [sum_const, smul_eq_mul]
        _ ≤ 56 * 6 := Nat.mul_le_mul_right 6 (le_trans (card_filter_le _ _) (by rw [card_range]; exact hs_le))
        _ = 336 := by norm_num
    -- Bound S_comp ≤ 136
    have hcomp_sum : ∑ j ∈ S_comp, (M A6).factorization (p j) ≤ 136 := by
      have hsub6 : S_comp ⊆ range 6 := by
        intro j hj; simp only [S_comp, mem_filter, S, mem_range] at hj; rw [mem_range]
        by_contra hge6
        obtain ⟨u, v, _, hv2, hvu, _, hsplit⟩ := M_cs A6_pos hj.1 hj.2
        have h17 : 17 ^ 2 ≤ p j ^ u := le_trans (Nat.pow_le_pow_left (by rw [← p6]; exact pSM.monotone (by omega)) 2)
          (Nat.pow_le_pow_right (pPos j) (by omega))
        norm_num at h17; omega
      have hterm : ∀ j ∈ S_comp, (M A6).factorization (p j) ≤ if j < 2 then 52 else 8 := by
        intro j hj; simp only [S_comp, mem_filter, S, mem_range] at hj
        split_ifs with hlt2
        · exact le_trans (hanti 0 j (Nat.zero_le j)) he0_le
        · obtain ⟨u, v, _, hv2, hvu, huv, hsplit⟩ := M_cs A6_pos hj.1 hj.2
          have h5u : 5 ^ u ≤ 269 := le_trans (Nat.pow_le_pow_left (by rw [← p2_]; exact pSM.monotone (by omega)) u) (le_trans hsplit hps_le)
          have hu3 : u ≤ 3 := by
            by_contra hgt; have : 5 ^ 4 ≤ 5 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega); norm_num at this; omega
          nlinarith
      calc ∑ j ∈ S_comp, (M A6).factorization (p j)
          ≤ ∑ j ∈ S_comp, (if j < 2 then 52 else 8) := sum_le_sum hterm
        _ ≤ ∑ j ∈ range 6, (if j < 2 then 52 else 8) := sum_le_sum_of_subset hsub6
        _ = 136 := by decide
    change ∑ j ∈ S, (M A6).factorization (p j) ≤ 974
    omega
  exact ⟨ha7, hb4.1, hs_le, he0_le, hb4.2, hb5.2, hb6.2, hb7.2, hb8.2, hb9.2, hom7⟩

/-- Lower bound `197 ≤ p 55`: there are at most `54` primes `< 197`. -/
lemma p_55_ge : 197 ≤ p 55 := by
  let S := (range 197).filter (fun n => n = 2 ∨ n = 3 ∨ n = 5 ∨
    (2 ≤ n ∧ n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0))
  have hScard : S.card = 54 := by decide
  have hsub : (range 197).filter Nat.Prime ⊆ S := by
    intro q hq
    rw [mem_filter] at hq
    simp only [S, mem_filter]
    refine ⟨hq.1, ?_⟩
    by_cases h2 : q = 2; · exact Or.inl h2
    by_cases h3 : q = 3; · exact Or.inr (Or.inl h3)
    by_cases h5 : q = 5; · exact Or.inr (Or.inr (Or.inl h5))
    right; right; right
    refine ⟨hq.2.two_le, ?_, ?_, ?_⟩
    · intro hmod; have : 2 ∣ q := Nat.dvd_of_mod_eq_zero hmod
      exact h2 ((hq.2.eq_one_or_self_of_dvd 2 this).resolve_left (by norm_num)).symm
    · intro hmod; have : 3 ∣ q := Nat.dvd_of_mod_eq_zero hmod
      exact h3 ((hq.2.eq_one_or_self_of_dvd 3 this).resolve_left (by norm_num)).symm
    · intro hmod; have : 5 ∣ q := Nat.dvd_of_mod_eq_zero hmod
      exact h5 ((hq.2.eq_one_or_self_of_dvd 5 this).resolve_left (by norm_num)).symm
  have hcount : Nat.count Nat.Prime 197 ≤ 54 := by
    rw [Nat.count_eq_card_filter_range]
    calc ((range 197).filter Nat.Prime).card ≤ S.card := card_le_card hsub
      _ = 54 := hScard
  by_contra hlt
  have hle : p 55 ≤ 197 := by omega
  have h55 : Nat.count Nat.Prime (p 55) = 55 := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 55
  have hmono : Nat.count Nat.Prime (p 55) ≤ Nat.count Nat.Prime 197 := Nat.count_monotone Nat.Prime hle
  omega

/-- Base case for the invariant: `a 8 = M (a 7)` and `Inv (a 8)` (with `t = 55`). -/
lemma a_eight_inv : a 8 = M (a 7) ∧ Inv (a 8) := by
  obtain ⟨ha7, hs7_ge, hs7_le, he0_7, he7_22, he7_18, he7_14, he7_12, he7_10, he7_8, hom7⟩ := a_seven_props
  have hD7_pos : 0 < M A6 := M_pos A6_pos
  have hanti7 : ∀ i j, i ≤ j → (M A6).factorization (p j) ≤ (M A6).factorization (p i) :=
    fun _ _ h => M_anti A6_pos h
  have hs8_le : (M (M A6)).primeFactors.card ≤ 974 := le_trans (M_so hD7_pos) hom7
  have hps8_le : p (M (M A6)).primeFactors.card ≤ 25324 := by
    have h1 : p (M (M A6)).primeFactors.card ≤ p 974 := pSM.monotone hs8_le
    have h2 : p 974 ≤ 2 * 974 * (Nat.log 2 974 + 4) := p_le_chebyshev 974 (by norm_num)
    have hlog : Nat.log 2 974 ≤ 9 := by
      have : Nat.log 2 974 < 10 := (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
      omega
    omega
  -- Unmerged primes ≥ p 15 = 53 in M A6
  have hK53 : 76 ≤ ∑ q ∈ (M A6).primeFactors.filter (fun q => p 15 ≤ q), (M A6).factorization q := by
    have hsub : (Ico 15 22).image p ⊆ (M A6).primeFactors.filter (fun q => p 15 ≤ q) := by
      intro q hq
      rw [mem_image] at hq
      rcases hq with ⟨i, hi, rfl⟩
      rw [mem_Ico] at hi
      rw [mem_filter, anti_pf hanti7]
      exact ⟨mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩, pSM.monotone hi.1⟩
    calc 76 = ∑ i ∈ Ico 15 22, (if i < 18 then 12 else 10) := by decide
      _ ≤ ∑ i ∈ Ico 15 22, (M A6).factorization (p i) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_Ico] at hi
          split_ifs with h18
          · exact he7_18 i h18
          · exact he7_22 i hi.2
      _ = ∑ q ∈ (Ico 15 22).image p, (M A6).factorization q :=
          (sum_image (fun a _ b _ h => pSM.injective h)).symm
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hb53 := M_unmB hD7_pos (pP 15).two_le (by rw [p15]; omega : p (M (M A6)).primeFactors.card < 2 ^ p 15)
  rw [p15] at hb53 hK53
  -- Unmerged primes ≥ p 6 = 17 in M A6
  have hK17 : 256 ≤ ∑ q ∈ (M A6).primeFactors.filter (fun q => p 6 ≤ q), (M A6).factorization q := by
    have hsub : (Ico 6 22).image p ⊆ (M A6).primeFactors.filter (fun q => p 6 ≤ q) := by
      intro q hq
      rw [mem_image] at hq
      rcases hq with ⟨i, hi, rfl⟩
      rw [mem_Ico] at hi
      rw [mem_filter, anti_pf hanti7]
      exact ⟨mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩, pSM.monotone hi.1⟩
    calc 256 = ∑ i ∈ Ico 6 22,
          (if i < 8 then 28 else if i < 10 then 22 else if i < 12 then 18 else
            if i < 14 then 16 else if i < 18 then 12 else 10) := by decide
      _ ≤ ∑ i ∈ Ico 6 22, (M A6).factorization (p i) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_Ico] at hi
          split_ifs with h8 h10 h12 h14 h18
          · exact he7_8 i h8
          · exact he7_10 i h10
          · exact he7_12 i h12
          · exact he7_14 i h14
          · exact he7_18 i h18
          · exact he7_22 i hi.2
      _ = ∑ q ∈ (Ico 6 22).image p, (M A6).factorization q :=
          (sum_image (fun a _ b _ h => pSM.injective h)).symm
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hb17 := M_unmB hD7_pos (pP 6).two_le (by rw [p6]; omega : p (M (M A6)).primeFactors.card < 2 ^ p 6)
  rw [p6] at hb17 hK17
  -- M A6 ∣ M (M A6)
  have hdvd7 : M A6 ∣ M (M A6) := by
    rw [← Nat.factorization_le_iff_dvd hD7_pos.ne' (M_pos hD7_pos).ne']
    intro q
    by_cases hq : q ∈ (M A6).primeFactors
    · rw [anti_pf hanti7, mem_image] at hq
      rcases hq with ⟨i, hi, rfl⟩
      have hi' := mem_range.mp hi
      have hle52 : (M A6).factorization (p i) ≤ 52 := le_trans (hanti7 0 i (Nat.zero_le i)) he0_7
      have hge52 : 52 ≤ (M (M A6)).factorization (p i) := hb53.2 i (by omega)
      omega
    · rw [← Nat.support_factorization] at hq
      rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
  have ha8 : a 8 = M (a 7) := by
    have h := a_succ_eq_M (n := 7) (by norm_num) (by rw [ha7]; exact hD7_pos) (by rw [ha7]; exact hdvd7)
    exact h
  -- e0(M (M A6)) < p 55
  have hD7_ge2 : 2 ≤ M A6 := by
    have h1 : 1 ≤ (M A6).factorization (p 0) := by have := he7_22 0 (by omega); omega
    have h2 : p 0 ∣ M A6 := (Nat.Prime.dvd_iff_one_le_factorization (pP 0) hD7_pos.ne').mpr h1
    have h3 : p 0 ≤ M A6 := Nat.le_of_dvd hD7_pos h2
    rw [p0] at h3; omega
  have he0_8 : (M (M A6)).factorization (p 0) < p 55 := by
    rcases M_e0_le hD7_ge2 with ⟨hp, hdvd⟩ | ⟨u, hu2, h2u, hsq⟩
    · have hmem : (M (M A6)).factorization (p 0) + 1 ∈ (M A6).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, hD7_pos.ne'⟩
      rw [anti_pf hanti7, mem_image] at hmem
      rcases hmem with ⟨i, hi, hiq⟩
      have hi' := mem_range.mp hi
      have hle : p i ≤ p 55 := pSM.monotone (by omega)
      omega
    · have hu14 : u ≤ 14 := by
        by_contra hgt
        have : 2 ^ 15 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at this; omega
      have h196 : (M (M A6)).factorization (p 0) + 1 ≤ 196 := by nlinarith
      have hp55 := p_55_ge
      omega
  -- Inv (M (M A6)) with t = 55
  have hinv8 : Inv (M (M A6)) := by
    refine ⟨M_pos hD7_pos, fun _ _ h => M_anti hD7_pos h, by omega, 55, by omega, by omega,
      by have := p_55_ge; omega, he0_8, ?_, ?_⟩
    · -- 2 * omega (M (M A6)) * (Nat.log 2 (omega (M (M A6))) + 4) < 2 ^ p 55
      have hom8 : omega (M (M A6)) ≤ 974 * 263 := by
        have hanti8 : ∀ i j, i ≤ j → (M (M A6)).factorization (p j) ≤ (M (M A6)).factorization (p i) :=
          fun _ _ h => M_anti hD7_pos h
        unfold omega
        rw [anti_pf hanti8,
          sum_image (fun a _ b _ h => pSM.injective h)]
        calc ∑ i ∈ range (M (M A6)).primeFactors.card, (M (M A6)).factorization (p i)
            ≤ ∑ _i ∈ range (M (M A6)).primeFactors.card, 263 := by
              refine sum_le_sum fun i _ => ?_
              have := hanti8 0 i (Nat.zero_le i)
              have := p_55_le
              omega
          _ = (M (M A6)).primeFactors.card * 263 := by rw [sum_const, card_range, smul_eq_mul]
          _ ≤ 974 * 263 := Nat.mul_le_mul_right 263 hs8_le
      have hlog8 : Nat.log 2 (omega (M (M A6))) ≤ 18 := by
        by_cases h0 : omega (M (M A6)) = 0
        · rw [h0]; simp
        · have : Nat.log 2 (omega (M (M A6))) < 19 :=
            (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr (by omega)
          omega
      have hpow55 : 2 ^ 197 ≤ 2 ^ p 55 := Nat.pow_le_pow_right (by norm_num) p_55_ge
      have h24 : 2 * (974 * 263) * (18 + 4) < 2 ^ 197 := by norm_num
      have hmul : 2 * omega (M (M A6)) * (Nat.log 2 (omega (M (M A6))) + 4) ≤ 2 * (974 * 263) * (18 + 4) := by
        nlinarith
      omega
    · -- 4 * s8 ≤ ∑ i ∈ Ico 55 s8, e_i
      have hsub : Ico 55 256 ⊆ Ico 55 (M (M A6)).primeFactors.card :=
        Ico_subset_Ico_right (by omega)
      have hsplit_sum : ∑ i ∈ Ico 55 256, (M (M A6)).factorization (p i) =
          (∑ i ∈ Ico 55 76, (M (M A6)).factorization (p i)) +
          (∑ i ∈ Ico 76 256, (M (M A6)).factorization (p i)) :=
        (sum_Ico_consecutive _ (by norm_num) (by norm_num)).symm
      have hpart1 : 21 * 52 ≤ ∑ i ∈ Ico 55 76, (M (M A6)).factorization (p i) := by
        calc 21 * 52 = ∑ _i ∈ Ico 55 76, 52 := by simp
          _ ≤ ∑ i ∈ Ico 55 76, (M (M A6)).factorization (p i) :=
              sum_le_sum fun i hi => hb53.2 i (by rw [mem_Ico] at hi; omega)
      have hpart2 : 180 * 16 ≤ ∑ i ∈ Ico 76 256, (M (M A6)).factorization (p i) := by
        calc 180 * 16 = ∑ _i ∈ Ico 76 256, 16 := by simp
          _ ≤ ∑ i ∈ Ico 76 256, (M (M A6)).factorization (p i) :=
              sum_le_sum fun i hi => hb17.2 i (by rw [mem_Ico] at hi; omega)
      have htotal : 3972 ≤ ∑ i ∈ Ico 55 (M (M A6)).primeFactors.card, (M (M A6)).factorization (p i) := by
        calc 3972 = 21 * 52 + 180 * 16 := by norm_num
          _ ≤ ∑ i ∈ Ico 55 256, (M (M A6)).factorization (p i) := by omega
          _ ≤ _ := sum_le_sum_of_subset hsub
      omega
  rw [ha8, ha7] at *
  exact ⟨rfl, hinv8⟩

/-- Induction for all `n ≥ 8`: `Inv (a n)` and `a (n + 1) = M (a n)`. -/
lemma a_ge_eight (k : ℕ) : Inv (a (8 + k)) ∧
    a (8 + k + 1) = M (a (8 + k)) := by
  induction k with
  | zero =>
    have hinv8 := a_eight_inv.2
    have hstep := Inv_step hinv8
    have ha9 : a 9 = M (a 8) :=
      a_succ_eq_M (n := 8) (by norm_num) hinv8.1 hstep.1
    exact ⟨hinv8, ha9⟩
  | succ k ih =>
    have hstep := Inv_step ih.1
    have hinv_next : Inv (a (8 + (k + 1))) := by
      have : 8 + (k + 1) = 8 + k + 1 := by omega
      rw [this, ih.2]
      exact hstep.2
    have hstep_next := Inv_step hinv_next
    have ha_next : a (8 + (k + 1) + 1) = M (a (8 + (k + 1))) :=
      a_succ_eq_M (n := 8 + (k + 1)) (by omega) hinv_next.1 hstep_next.1
    exact ⟨hinv_next, ha_next⟩

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a076964.main := by
  refine ⟨P.a_two, fun n hn => ?_⟩
  change OMA.S_oeis_a076964.a (n + 1) = P.M (OMA.S_oeis_a076964.a n)
  by_cases h8 : 8 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = 8 + k := ⟨n - 8, by omega⟩
    exact (P.a_ge_eight k).2
  · interval_cases n
    · rw [P.a_three, P.a_two, P.M_nine]
    · rw [P.a_four, P.a_three, P.M_36]
    · rw [P.a_five, P.a_four, P.M_1260]
    · rw [P.a_six, P.a_five]; exact P.M_A5_eq_A6.symm
    · rw [P.a_seven_props.1, P.a_six]
    · exact P.a_eight_inv.1
