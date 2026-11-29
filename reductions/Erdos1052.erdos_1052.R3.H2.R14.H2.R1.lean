import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14

/-!
# Reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R1

Step `H2` of `Erdos1052.erdos_1052.R3.H2.R14` asks for a uniform bound on `a = padicValNat 2 n`
over unitary perfect numbers `n` whose largest prime factor `P` divides `2 ^ a + 1`.

Because `R3` does not export the unitary product identity, we first establish
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` and
`∏ p ∈ n.primeFactors, p ^ n.factorization p = n`, then prove four unconditional results:
1. **Complete unconditional settlement of `P ≤ 3` (`a ≤ 1`)**:
   if `P ≤ 3` and `2 ≤ a`, oddness of `2 ^ a + 1` forces `P = 3` and `n.primeFactors = {2, 3}`,
   whence `(1 + 2 ^ a) * (1 + 3 ^ b) = 2 ^ (a + 1) * 3 ^ b` forces `8 ∣ 1 + 3 ^ b`, impossible
   since `(1 + 3 ^ b) % 8 ∈ {2, 4}` for all `b`. Thus `P ≤ 3 → a ≤ 1` (realized uniquely by `n = 6`).
2. **Quadratic reciprocity & odd-order exclusions (`5 ≤ P → 2 ≤ a`, `P % 8 ≠ 7`, `P ∉ {73, 89, 233, 337}`)**:
   `P ∣ 2 ^ a + 1` with `5 ≤ P` forces `2 ≤ a`, `2 ^ a + 1 ∣ n`, `P % 8 ≠ 7` via
   `ZMod.exists_sq_eq_two_iff` (`2` is a square mod `P` while `(P - 1) / 2` is odd), and excludes
   `{73, 89, 233, 337}` via odd multiplicative orders `{9, 11, 29, 21}`.
3. **Strict `< P`-smoothness of `1 + P ^ v_P(n)`**:
   every prime `q ∣ 1 + P ^ n.factorization P` (`q = 2` included) belongs to `n.primeFactors` and
   satisfies `q < P`.
4. **Anti-Mersenne barrier & forced odd prime descendant (`∀ c, 1 + P ≠ 2 ^ c`)**:
   because `5 ≤ P` and `P % 8 ≠ 7`, `1 + P` can never be a power of `2` (for `c ≥ 3`,
   `1 + P = 2 ^ c` would give `P % 8 = 7`). Consequently:
   - When `n.factorization P = 1` (`H1`, covering all squarefree-odd-part unitary perfect numbers
     above `6`), `1 + P` has an odd prime factor `q ∈ n.primeFactors` with `3 ≤ q` and
     `2 * q ≤ P + 1`.
   - When `2 ≤ n.factorization P` (`H2`), `1 + P ^ n.factorization P` still admits an odd prime
     divisor `q ∈ n.primeFactors` with `3 ≤ q < P` (from `1 + P ∣ 1 + P ^ v_P` when `Odd v_P`,
     and from `(1 + P ^ v_P) % 4 = 2` when `Even v_P`).

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @Salofe and @Hankyone's
reductions `Erdos1052.erdos_1052.R3` and `Erdos1052.erdos_1052.R3.H2.R14`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1

open scoped BigOperators

-- Unitary divisor product infrastructure (self-contained on top of R3).

private theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

private theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hn0), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn0))
    (fun S hS => ppart_mem_udiv hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

-- 1. Unconditional settlement of P ≤ 3.

private theorem not_eight_dvd_one_add_three_pow (b : ℕ) : ¬ 8 ∣ 1 + 3 ^ b := by
  rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (1 + 3 ^ (m + m)) % 8 = 2 := by
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    rw [Nat.dvd_iff_mod_eq_zero, hm]
    decide
  · have hm : (1 + 3 ^ (2 * m + 1)) % 8 = 4 := by
      rw [pow_add, pow_mul, pow_one, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [Nat.dvd_iff_mod_eq_zero, hm]
    decide

private theorem le_one_of_max_prime_le_three {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P)
    (hPseed : P ∣ 2 ^ padicValNat 2 n + 1) (hPle3 : P ≤ 3) :
    padicValNat 2 n ≤ 1 := by
  by_contra! ha2
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hseed_odd : Odd (1 + 2 ^ a) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have hexp : a = (a - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    ring
  have hP_ne2 : P ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hseed_odd
    obtain ⟨m, hm⟩ := hPseed
    omega
  have hP3 : P = 3 := by have := hP_pr.two_le; omega
  subst P
  have hpf_eq : n.primeFactors = {2, 3} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hqle := hmax q hq
      have := hq_pr.two_le
      omega
    · rintro (rfl | rfl)
      · exact h2mem
      · exact hP
  have hself := prod_primeFactors_pow_self hn0
  have hprod := prod_eq_two_mul hn
  rw [hpf_eq, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), hfac2] at hself hprod
  have h8_rhs : 8 ∣ (1 + 2 ^ a) * (1 + 3 ^ n.factorization 3) := by
    rw [hprod, ← hself]
    have hpow : 2 * (2 ^ a * 3 ^ n.factorization 3) = 2 ^ (a + 1) * 3 ^ n.factorization 3 := by ring
    rw [hpow]
    exact ((show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega : 3 ≤ a + 1)).trans
      (dvd_mul_right _ _)
  have hcop8 : Nat.Coprime 8 (1 + 2 ^ a) :=
    (show 8 = 2 ^ 3 by decide) ▸ hseed_odd.coprime_two_right.symm.pow_left 3
  exact not_eight_dvd_one_add_three_pow (n.factorization 3) (hcop8.dvd_of_dvd_mul_left h8_rhs)

-- 2. Quadratic reciprocity, smoothness, and anti-Mersenne descent for 5 ≤ P.

private theorem no_odd_period {a q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd_odd : Odd d) (hper : (2 : ZMod q) ^ d = 1) (hdvd : q ∣ 2 ^ a + 1) : False := by
  have hneg : (2 : ZMod q) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have heq : (1 : ZMod q) = -1 := calc
    (1 : ZMod q) = ((2 : ZMod q) ^ d) ^ a := by rw [hper, one_pow]
    _ = ((2 : ZMod q) ^ a) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (-1 : ZMod q) ^ d := by rw [hneg]
    _ = -1 := hd_odd.neg_one_pow
  have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination heq
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))

private theorem mod_eight_ne_seven {a P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2)
    (hd1 : P ∣ 2 ^ a + 1) : P % 8 ≠ 7 := by
  intro h7
  have : Fact P.Prime := ⟨hP⟩
  have hsq : IsSquare (2 : ZMod P) := (ZMod.exists_sq_eq_two_iff hP2).mpr (Or.inr h7)
  obtain ⟨x, hx⟩ := hsq
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hx
    have hz2 : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast hx
    exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 P).mp hz2))
  have hpow : (2 : ZMod P) ^ ((P - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, show 2 * ((P - 1) / 2) = P - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hd_odd : Odd ((P - 1) / 2) := Nat.odd_iff.mpr (by omega)
  exact no_odd_period hP hP2 hd_odd hpow hd1

private theorem not_in_odd_order_1mod8 {a P : ℕ} (hP : P.Prime) (hP2 : P ≠ 2)
    (hd1 : P ∣ 2 ^ a + 1) : P ∉ ({73, 89, 233, 337} : Finset ℕ) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact no_odd_period (d := 9) hP hP2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 11) hP hP2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 29) hP hP2 (by decide) (by decide) hd1
  · exact no_odd_period (d := 21) hP hP2 (by decide) (by decide) hd1

private theorem exists_odd_prime_dvd_of_not_pow_two {m : ℕ} (hm0 : m ≠ 0)
    (hnot2 : ∀ c : ℕ, m ≠ 2 ^ c) : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ m := by
  have hne1 : m / 2 ^ padicValNat 2 m ≠ 1 := by
    intro heq1
    have hmul : 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) = m :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    rw [heq1, mul_one] at hmul
    exact hnot2 (padicValNat 2 m) hmul.symm
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hq_dvd
    have hpow : 2 ^ (padicValNat 2 m + 1) ∣ m := by
      refine ⟨k, ?_⟩
      have hmul : m = 2 ^ padicValNat 2 m * (m / 2 ^ padicValNat 2 m) :=
        (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [hk] at hmul
      calc m = 2 ^ padicValNat 2 m * (2 * k) := hmul
        _ = 2 ^ (padicValNat 2 m + 1) * k := by ring
    have hle := (padicValNat_dvd_iff_le hm0).mp hpow
    omega
  exact ⟨q, hq_pr, hq_ne2, hq_dvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)⟩

private theorem seed_max_prime_laws {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P)
    (hPseed : P ∣ 2 ^ padicValNat 2 n + 1) (hP5 : 5 ≤ P) :
    let a := padicValNat 2 n
    2 ≤ a ∧ 2 ^ a + 1 ∣ n ∧ P % 8 ≠ 7 ∧ P ∉ ({73, 89, 233, 337} : Finset ℕ) ∧
    (∀ c : ℕ, 1 + P ≠ 2 ^ c) ∧
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) ∧
    (n.factorization P = 1 →
      ∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ 1 + P) ∧
    (2 ≤ n.factorization P →
      ∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP2 : P ≠ 2 := by omega
  have ha2 : 2 ≤ a := by
    have hle : P ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hPseed
    by_contra! hlt
    interval_cases a <;> omega
  have hprod := prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hdvd_2n : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  have hseed_odd : Odd (2 ^ a + 1) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have hexp : a = (a - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hseed_n : 2 ^ a + 1 ∣ n :=
    hseed_odd.coprime_two_right.dvd_of_dvd_mul_left (by simpa [add_comm] using hdvd_2n)
  have hmod8 : P % 8 ≠ 7 := mod_eight_ne_seven hP_pr hP2 hPseed
  have hno_1mod8 : P ∉ ({73, 89, 233, 337} : Finset ℕ) := not_in_odd_order_1mod8 hP_pr hP2 hPseed
  have hnot_mers : ∀ c : ℕ, 1 + P ≠ 2 ^ c := by
    intro c hc
    by_cases hc3 : 3 ≤ c
    · have h8 : 8 ∣ 2 ^ c := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 hc3
      rw [← hc] at h8
      omega
    · interval_cases c <;> omega
  have hvP1 : 1 ≤ n.factorization P :=
    hP_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hP)
  have hPfac_2n : 1 + P ^ n.factorization P ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hP
  have hsmooth : ∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P →
      q ∈ n.primeFactors ∧ q < P := by
    intro q hq_pr hq_dvd
    by_cases hq2 : q = 2
    · subst q
      exact ⟨h2mem, by omega⟩
    · have hqn : q ∣ n :=
        (hq_pr.odd_of_ne_two hq2).coprime_two_right.dvd_of_dvd_mul_left (hq_dvd.trans hPfac_2n)
      have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hqn, hn0⟩
      have hq_le : q ≤ P := hmax q hq_mem
      have hq_neP : q ≠ P := by
        rintro rfl
        have hPpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        exact hq_pr.not_dvd_one ((Nat.dvd_add_iff_left hPpow).mpr hq_dvd)
      exact ⟨hq_mem, by omega⟩
  refine ⟨ha2, hseed_n, hmod8, hno_1mod8, hnot_mers, hsmooth, fun hv1 => ?_, fun hv2 => ?_⟩
  · obtain ⟨q, hq_pr, hq2, hq_dvd⟩ :=
      exists_odd_prime_dvd_of_not_pow_two (by positivity : 1 + P ≠ 0) hnot_mers
    have hq_dvd_fac : q ∣ 1 + P ^ n.factorization P := by simpa [hv1] using hq_dvd
    obtain ⟨hq_mem, _⟩ := hsmooth q hq_pr hq_dvd_fac
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
    have h2_dvd_1P : 2 ∣ 1 + P := by
      rw [add_comm, ← even_iff_two_dvd]
      exact (hP_pr.odd_of_ne_two hP2).add_one
    have h2q_dvd : 2 * q ∣ 1 + P :=
      (hq_pr.odd_of_ne_two hq2).coprime_two_right.symm.mul_dvd_of_dvd_of_dvd h2_dvd_1P hq_dvd
    have h2q_le : 2 * q ≤ P + 1 := by
      have hle := Nat.le_of_dvd (by positivity) h2q_dvd
      omega
    exact ⟨q, hq_mem, hq3, h2q_le, hq_dvd⟩
  · rcases Nat.even_or_odd (n.factorization P) with hev | hod
    · have hnot2_pow : ∀ c : ℕ, 1 + P ^ n.factorization P ≠ 2 ^ c := by
        intro c hc
        obtain ⟨m, hm⟩ := hev
        have hP_odd : Odd P := hP_pr.odd_of_ne_two hP2
        obtain ⟨t, ht⟩ := hP_odd
        have hsq4 : ((2 * t + 1) ^ 2) % 4 = 1 := by
          have hring : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
          omega
        have hm4 : (1 + P ^ n.factorization P) % 4 = 2 := by
          rw [hm, ← two_mul, pow_mul, ht, Nat.add_mod, Nat.pow_mod, hsq4, one_pow]
          decide
        have hge26 : 26 ≤ 1 + P ^ n.factorization P := by
          have hpow : 5 ^ 2 ≤ P ^ n.factorization P :=
            le_trans (Nat.pow_le_pow_left hP5 2) (Nat.pow_le_pow_right (by omega) hv2)
          omega
        by_cases hc2 : 2 ≤ c
        · have h4 : 4 ∣ 2 ^ c := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 hc2
          rw [← hc] at h4
          omega
        · interval_cases c <;> omega
      obtain ⟨q, hq_pr, hq2, hq_dvd⟩ :=
        exists_odd_prime_dvd_of_not_pow_two (by positivity) hnot2_pow
      obtain ⟨hq_mem, hq_lt⟩ := hsmooth q hq_pr hq_dvd
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      exact ⟨q, hq_mem, hq3, hq_lt, hq_dvd⟩
    · obtain ⟨q, hq_pr, hq2, hq_dvd1⟩ :=
        exists_odd_prime_dvd_of_not_pow_two (by positivity : 1 + P ≠ 0) hnot_mers
      have h1P_dvd : 1 + P ∣ 1 + P ^ n.factorization P := by
        rw [add_comm 1 P, add_comm 1 (P ^ _)]
        have hd := Odd.nat_add_dvd_pow_add_pow P 1 (n := n.factorization P) hod
        rwa [one_pow] at hd
      have hq_dvd : q ∣ 1 + P ^ n.factorization P := hq_dvd1.trans h1P_dvd
      obtain ⟨hq_mem, hq_lt⟩ := hsmooth q hq_pr hq_dvd
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      exact ⟨q, hq_mem, hq3, hq_lt, hq_dvd⟩

/-- Simple largest prime dividing `2 ^ a + 1` (`5 ≤ P`, `v_P(n) = 1`, `P % 8 ≠ 7`, non-Mersenne `1 + P`, `< P`-smooth `1 + P`, and odd descendant `q ≤ (P + 1) / 2`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ a + 1 → 2 ≤ a → 2 ^ a + 1 ∣ n →
    P % 8 ≠ 7 → P ∉ ({73, 89, 233, 337} : Finset ℕ) →
    (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ 1 + P) →
    a ≤ A₁

/-- Repeated largest prime dividing `2 ^ a + 1` (`5 ≤ P`, `2 ≤ v_P(n)`, `P % 8 ≠ 7`, `< P`-smooth `1 + P ^ v_P(n)`, and odd prime descendant `q < P`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    2 ≤ n.factorization P → P ∣ 2 ^ a + 1 → 2 ≤ a → 2 ^ a + 1 ∣ n →
    P % 8 ≠ 7 → P ∉ ({73, 89, 233, 337} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    a ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H2 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max 1 (max A₁ A₂), fun n P hn hP hmax hPseed => ?_⟩
  by_cases hPle3 : P ≤ 3
  · exact (le_one_of_max_prime_le_three hn hP hmax hPseed hPle3).trans (le_max_left _ _)
  · have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
    have hP_ne4 : P ≠ 4 := by rintro rfl; exact absurd hP_pr (by decide)
    have hP5 : 5 ≤ P := by omega
    obtain ⟨ha2, hseed_n, hmod8, hno1mod8, hnot_mers, hsmooth, hdesc1, hdesc2⟩ :=
      seed_max_prime_laws hn hP hmax hPseed hP5
    have hvP_pos : 1 ≤ n.factorization P :=
      hP_pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hP)
    by_cases hv1 : n.factorization P = 1
    · have hsmooth1 : ∀ q : ℕ, q.Prime → q ∣ 1 + P → q ∈ n.primeFactors ∧ q < P := by
        intro q hq hqd
        exact hsmooth q hq (by simpa [hv1] using hqd)
      exact (hA₁ n P hn hP hP5 hmax hv1 hPseed ha2 hseed_n hmod8 hno1mod8 hnot_mers
        hsmooth1 (hdesc1 hv1)).trans ((le_max_left A₁ A₂).trans (le_max_right _ _))
    · have hv2 : 2 ≤ n.factorization P := by omega
      exact (hA₂ n P hn hP hP5 hmax hv2 hPseed ha2 hseed_n hmod8 hno1mod8 hsmooth
        (hdesc2 hv2)).trans ((le_max_right A₁ A₂).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1
