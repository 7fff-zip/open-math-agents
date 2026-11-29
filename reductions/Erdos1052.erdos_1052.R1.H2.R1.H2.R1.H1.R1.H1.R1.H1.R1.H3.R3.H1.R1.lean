import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3

-- uses note #228466

/-!
# Elimination of Fermat strata F_7, F_10..F_13 and all small seed primes z < 50010 in the two-prime thick kernel

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1` (two-prime thick
kernel `S = {z, w}` in the `223, 607` family with `128 ∣ padicValNat 2 n`, building on note #228466
by `@thematthewdunlop-cpu`).

Because `S = {z, w}` has cardinality `2` with `z < 50010 ∨ w < 50010`, at most one repeated odd prime
of `n` can be `>= 50010`, while the simple primes `5, 19, 223` already occupy the unique simple
shift-parents of `3, 5, 7`. Using Lucas primality certificates and unitary divisor balance, we prove
unconditionally:
1. Dual-prime Fermat elimination (`not_mod_256_128`, `not_mod_2048_1024`, `not_mod_4096_2048`,
   `not_mod_8192_4096`, `not_mod_16384_8192`):
   - `a % 256 != 128` (`F_7`: `59649589127497217` and `5704689200685129054721` both forced into `S`),
   - `a % 2048 != 1024` (`F_10`: `45592577` and `6487031809` both forced into `S`),
   - `a % 4096 != 2048` (`F_11`: `319489` and `974849` both forced into `S`),
   - `a % 8192 != 4096` (`F_12`: `114689` and `26017793` both forced into `S`),
   - `a % 16384 != 8192` (`F_13`: `2710954639361` and `2663848877152141313` both forced into `S`).
2. Complete elimination of `z < 50010` (`seed_ge_50010`):
   since `256 ∣ a`, all three named small pairs `(13313, 39937)`, `(17921, 10753)`, `(19457, 136193)`
   and all five primes in `[25000, 50010)` with `z % 1536 = 1025` (`25601, 36353, 37889, 40961, 45569`)
   are impossible, forcing `50010 <= z` and `2626 <= w < 50010`.
3. Exact pinning of the surviving dyadic strata into three disjoint hypotheses:
   - `H1` (`a % 512 = 256`, `F_8`): pins `z = 1238926361552897` with `z ^ 8 ∣ n`,
     `n.factorization z % 32 != 16`, `n.factorization z % 64 != 32`, and `2626 <= w <= 25000`.
   - `H2` (`a % 1024 = 512`, `F_9`): pins `z = 2424833` with `z ^ 4 ∣ n`,
     `n.factorization z % 16 != 8`, and `2626 <= w <= 25260`.
   - `H3` (`16384 ∣ a`, deep dyadic stratum): forces `z % 98304 = 65537`, `65537 <= z`, and
     `2626 <= w <= 40421`.

Credit: @dguera
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (one_le_prod_one_add)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17 (neg_one_of_dvd neg_one_ne_one)

/-- Pinned `F_8` stratum (`padicValNat 2 n % 512 = 256`): `S = {1238926361552897, w}` with
`1238926361552897 ^ 8 ∣ n` and `2626 <= w <= 25000`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 512 = 256 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ w : ℕ, S = {1238926361552897, w} → 2626 ≤ w → w ≤ 25000 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    padicValNat 2 n ≤ A

/-- Pinned `F_9` stratum (`padicValNat 2 n % 1024 = 512`): `S = {2424833, w}` with
`2424833 ^ 4 ∣ n` and `2626 <= w <= 25260`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 1024 = 512 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ w : ℕ, S = {2424833, w} → 2626 ≤ w → w ≤ 25260 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    padicValNat 2 n ≤ A

/-- Deep dyadic stratum (`16384 ∣ padicValNat 2 n`): `S = {z, w}` with `z % 98304 = 65537`,
`65537 <= z`, and `2626 <= w <= 40421`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 16384 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∀ z w : ℕ, S = {z, w} → z ≠ w →
    z ∣ 2 ^ padicValNat 2 n + 1 → z % 98304 = 65537 → Even (n.factorization z) →
    65537 ≤ z → 2626 ≤ w → w ≤ 40421 →
    padicValNat 2 n ≤ A

theorem natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2 * d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

theorem component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

theorem required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2 * d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

theorem excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2 * d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

theorem excluded_residue_pair {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ x ∈ S, 2100 ≤ x)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 2100) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2100)
    (hqr : q ∣ r + 1) (hqp : q ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpM : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  have hrM : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => by
    have := hge r ((hS r).mpr ⟨hr, hr2, hsq⟩)
    omega
  have hrfac : n.factorization r = 1 := by
    have h1 : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hpos.ne' hrn
    have hlt2 : n.factorization r < 2 := by
      by_contra hge2
      exact hrnsq ((Nat.pow_dvd_pow r (by omega)).trans (Nat.ordProj_dvd n r))
    omega
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpM
    · exact hrM
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hpr, hs] at h1
    exact h1
  have hdp : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hqp.trans (odd_multiple_factor he)
  have hdr : q ∣ 1 + r ^ n.factorization r := by
    rw [hrfac, pow_one, add_comm]
    exact hqr
  have hq2dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hdp hdr).trans hprod_dvd
  have hcop : (q ^ 2).Coprime 2 :=
    (hq.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2dvd
  have := hge q ((hS q).mpr ⟨hq, hq2, hqn2⟩)
  omega

theorem lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n :=
  Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

theorem dvd_pow_add_one_of_eq {q b k : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

theorem dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

theorem forced_in_S {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ x ∈ S, 2100 ≤ x)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % (2 * d) = d)
    (hp : p.Prime) (hpbig : 2100 ≤ p) (hpd : p ∣ 2 ^ d + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 2100)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2100)
    (hqr : q ∣ r + 1) (hqp : q ∣ p + 1) : p ∈ S := by
  have he : n.factorization 2 % (2 * d) = d := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hpn : p ∣ n := required_divisor hn Nat.prime_two h2 (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega) hpd he
  have hnot1 : n.factorization p % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge hp hpn hr hr2 hrn hrlt (by omega) hq hq2 hqlt hqr
      (by simpa [pow_one] using hqp)
  have hpos : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn
  have hge2 : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (Nat.pow_dvd_pow p hge2).trans (Nat.ordProj_dvd n p)
  exact (hS p).mpr ⟨hp, by omega, hsq⟩

theorem two_large_in_pair_false {z w p₁ p₂ : ℕ} {S : Finset ℕ}
    (hSw : S = {z, w}) (hsm : z < 50010 ∨ w < 50010)
    (hne : p₁ ≠ p₂) (hb₁ : 50010 ≤ p₁) (hb₂ : 50010 ≤ p₂)
    (hm₁ : p₁ ∈ S) (hm₂ : p₂ ∈ S) : False := by
  rw [hSw] at hm₁ hm₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with h | h <;> omega

theorem no_div_mod {z a c r t : ℕ} (hz : 2 < z) (ht : Odd t)
    (hr : (2 : ZMod z) ^ c = ((r : ℕ) : ZMod z))
    (h1 : ((r : ℕ) : ZMod z) ^ t = 1) (hc : c ∣ a) (hd : z ∣ 2 ^ a + 1) : False := by
  obtain ⟨k, rfl⟩ := hc
  have e1 := neg_one_of_dvd hd
  have e3 : ((2 : ZMod z) ^ (c * k)) ^ t = -1 := by rw [e1, ht.neg_one_pow]
  have e4 : ((2 : ZMod z) ^ (c * k)) ^ t = 1 := by
    calc ((2 : ZMod z) ^ (c * k)) ^ t = ((2 : ZMod z) ^ c) ^ (k * t) := by rw [pow_mul, pow_mul]
      _ = (((r : ℕ) : ZMod z) ^ t) ^ k := by rw [hr, mul_comm k t, pow_mul]
      _ = 1 := by rw [h1, one_pow]
  exact neg_one_ne_one hz (e3.symm.trans e4)

theorem mod_two_pow {z a k : ℕ} (hzp : z.Prime) (hz : 2 < z)
    (hk : 2 ^ k ∣ a) (hd : z ∣ 2 ^ a + 1) :
    2 ^ (k + 1) ∣ z - 1 := by
  have : Fact z.Prime := ⟨hzp⟩
  obtain ⟨m, rfl⟩ := hk
  have e1 := neg_one_of_dvd hd
  have hxk : ((2 : ZMod z) ^ m) ^ (2 ^ k) = -1 := by rw [← pow_mul, mul_comm]; exact e1
  have hord : orderOf ((2 : ZMod z) ^ m) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := k)
      (by rw [hxk]; exact neg_one_ne_one hz)
      (by rw [pow_succ, pow_mul, hxk]; norm_num)
  have hx0 : (2 : ZMod z) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by positivity)] at hxk
    exact one_ne_zero (neg_eq_zero.mp hxk.symm)
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hx0

theorem pair_lower_2626 {z w : ℕ} {S : Finset ℕ} (hSw : S = {z, w}) (hzw : z ≠ w)
    (hadm1 : ∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q)
    (hadm2 : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2626 ≤ z ∧ 2626 ≤ w := by
  have hcard : S.card = 2 := by rw [hSw, Finset.card_pair hzw]
  rw [hcard, hSw, Finset.prod_pair hzw] at hadm2
  have hz5 : (5 : ℚ) ≤ z := by
    have h := (hadm1 z (by rw [hSw]; simp)).2; rw [hcard] at h; exact_mod_cast h
  have hw5 : (5 : ℚ) ≤ w := by
    have h := (hadm1 w (by rw [hSw]; simp)).2; rw [hcard] at h; exact_mod_cast h
  have hz1 : 1 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (2 : ℕ)) := by
    push_cast; rw [one_le_div (by linarith)]; linarith
  have hw1 : 1 ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (2 : ℕ)) := by
    push_cast; rw [one_le_div (by linarith)]; linarith
  have hzl : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (2 : ℕ)) ≤ 2101 / 2097 := by
    nlinarith [mul_le_mul_of_nonneg_left hw1 (show (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (2 : ℕ)) by linarith)]
  have hwl : ((w : ℚ) + 1) / ((w : ℚ) - 2 - (2 : ℕ)) ≤ 2101 / 2097 := by
    nlinarith [mul_le_mul_of_nonneg_right hz1 (show (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (2 : ℕ)) by linarith)]
  push_cast at hzl hwl
  rw [div_le_iff₀ (by linarith)] at hzl
  rw [div_le_iff₀ (by linarith)] at hwl
  have hzn : 2625 < z := by exact_mod_cast (show (2625 : ℚ) < z by linarith)
  have hwn : 2625 < w := by exact_mod_cast (show (2625 : ℚ) < w by linarith)
  exact ⟨by omega, by omega⟩

theorem w_le_of_thick {z w Z W : ℕ} {S : Finset ℕ} (hSw : S = {z, w}) (hzw : z ≠ w)
    (hthick : 5001 / 5000 < ∏ q ∈ S, (1 + 5 / (q : ℚ)))
    (hZpos : 0 < Z) (hz : Z ≤ z)
    (hcap : 5000 * (Z + 5) * (W + 6) ≤ 5001 * Z * (W + 1)) :
    w ≤ W := by
  by_contra hgt
  have hw1 : (W : ℚ) + 1 ≤ w := by exact_mod_cast (show W + 1 ≤ w by omega)
  have hzq : (Z : ℚ) ≤ z := by exact_mod_cast hz
  have hZ0 : (0 : ℚ) < Z := by exact_mod_cast hZpos
  have hW0 : (0 : ℚ) < (W : ℚ) + 1 := by positivity
  have hw0 : (0 : ℚ) < w := by linarith
  have hz0 : (0 : ℚ) < z := by linarith
  rw [hSw, Finset.prod_pair hzw] at hthick
  have h1 : 1 + 5 / (z : ℚ) ≤ 1 + 5 / (Z : ℚ) :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) hZ0 hzq) 1
  have h2 : 1 + 5 / (w : ℚ) ≤ 1 + 5 / ((W : ℚ) + 1) :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) hW0 hw1) 1
  have hm1 : (1 + 5 / (z : ℚ)) * (1 + 5 / (w : ℚ)) ≤ (1 + 5 / (Z : ℚ)) * (1 + 5 / (w : ℚ)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have hm2 : (1 + 5 / (Z : ℚ)) * (1 + 5 / (w : ℚ)) ≤ (1 + 5 / (Z : ℚ)) * (1 + 5 / ((W : ℚ) + 1)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcapq : (5000 : ℚ) * ((Z : ℚ) + 5) * ((W : ℚ) + 6) ≤ 5001 * (Z : ℚ) * ((W : ℚ) + 1) := by
    exact_mod_cast hcap
  have hcap' : (1 + 5 / (Z : ℚ)) * (1 + 5 / ((W : ℚ) + 1)) ≤ 5001 / 5000 := by
    have hZW0 : (0 : ℚ) < (Z : ℚ) * ((W : ℚ) + 1) := mul_pos hZ0 hW0
    have heq : (1 + 5 / (Z : ℚ)) * (1 + 5 / ((W : ℚ) + 1)) =
        (((Z : ℚ) + 5) * ((W : ℚ) + 6)) / ((Z : ℚ) * ((W : ℚ) + 1)) := by
      field_simp [hZ0.ne', hW0.ne']; ring
    rw [heq, div_le_div_iff₀ hZW0 (by norm_num)]
    linarith
  linarith

theorem mod_98304_of_32768 {z : ℕ} (hz768 : z % 768 = 257) (h32768 : 32768 ∣ z - 1) :
    z % 98304 = 65537 ∧ 65537 ≤ z := by
  obtain ⟨k, hk⟩ := h32768
  omega

-- Lucas primality certificates for F_7, F_8, F_9, F_10, F_11, F_12, F_13 factors.

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · rw [show 1896229 - 1 = 1896228 from by norm_num]; reduce_mod_char
  · have e : 1896229 - 1 = [2 ^ 2, 3 ^ 2, 52673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 2 = 948114 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 948114 = ((1896228 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 3 = 632076 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 632076 = ((1634291 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 52673 = 36 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 36 = ((137776 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]; reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_1 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]; reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_2 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]; reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F8_1 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]; reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F9_1 : Nat.Prime 2424833 := by norm_num

theorem prime_F10_1 : Nat.Prime 45592577 := by
  refine lucas_primality 45592577 (3 : ZMod 45592577) ?_ (fun q hq hd => ?_)
  · rw [show 45592577 - 1 = 45592576 from by norm_num]; reduce_mod_char
  · have e : 45592577 - 1 = [2 ^ 12, 11131 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (45592577 - 1) / 2 = 22796288 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 22796288 = ((45592576 : ℕ) : ZMod 45592577) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (45592577 - 1) / 11131 = 4096 from by norm_num]
      have h2 : (3 : ZMod 45592577) ^ 4096 = ((6181419 : ℕ) : ZMod 45592577) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F10_2 : Nat.Prime 6487031809 := by
  refine lucas_primality 6487031809 (7 : ZMod 6487031809) ?_ (fun q hq hd => ?_)
  · rw [show 6487031809 - 1 = 6487031808 from by norm_num]; reduce_mod_char
  · have e : 6487031809 - 1 = [2 ^ 14, 3 ^ 2, 29 ^ 1, 37 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6487031809 - 1) / 2 = 3243515904 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 3243515904 = ((6487031808 : ℕ) : ZMod 6487031809) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6487031809 - 1) / 3 = 2162343936 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 2162343936 = ((370700344 : ℕ) : ZMod 6487031809) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6487031809 - 1) / 29 = 223690752 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 223690752 = ((1706837087 : ℕ) : ZMod 6487031809) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6487031809 - 1) / 37 = 175325184 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 175325184 = ((2803872759 : ℕ) : ZMod 6487031809) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6487031809 - 1) / 41 = 158220288 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 158220288 = ((2843121849 : ℕ) : ZMod 6487031809) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F11_1 : Nat.Prime 319489 := by norm_num
theorem prime_F11_2 : Nat.Prime 974849 := by norm_num
theorem prime_F12_1 : Nat.Prime 114689 := by norm_num

theorem prime_F12_2 : Nat.Prime 26017793 := by
  refine lucas_primality 26017793 (3 : ZMod 26017793) ?_ (fun q hq hd => ?_)
  · rw [show 26017793 - 1 = 26017792 from by norm_num]; reduce_mod_char
  · have e : 26017793 - 1 = [2 ^ 16, 397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (26017793 - 1) / 2 = 13008896 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 13008896 = ((26017792 : ℕ) : ZMod 26017793) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (26017793 - 1) / 397 = 65536 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 65536 = ((6782830 : ℕ) : ZMod 26017793) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F13_1 : Nat.Prime 2710954639361 := by
  refine lucas_primality 2710954639361 (3 : ZMod 2710954639361) ?_ (fun q hq hd => ?_)
  · rw [show 2710954639361 - 1 = 2710954639360 from by norm_num]; reduce_mod_char
  · have e : 2710954639361 - 1 = [2 ^ 16, 5 ^ 1, 11 ^ 1, 752107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2710954639361 - 1) / 2 = 1355477319680 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 1355477319680 = ((2710954639360 : ℕ) : ZMod 2710954639361) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2710954639361 - 1) / 5 = 542190927872 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 542190927872 = ((578004030706 : ℕ) : ZMod 2710954639361) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2710954639361 - 1) / 11 = 246450421760 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 246450421760 = ((1306675758872 : ℕ) : ZMod 2710954639361) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2710954639361 - 1) / 752107 = 3604480 from by norm_num]
      have h2 : (3 : ZMod 2710954639361) ^ 3604480 = ((213065350207 : ℕ) : ZMod 2710954639361) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  refine lucas_primality 1069660739759 (17 : ZMod 1069660739759) ?_ (fun q hq hd => ?_)
  · rw [show 1069660739759 - 1 = 1069660739758 from by norm_num]; reduce_mod_char
  · have e : 1069660739759 - 1 = [2 ^ 1, 13 ^ 1, 73 ^ 1, 563 ^ 1, 1001017 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1069660739759 - 1) / 2 = 534830369879 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 534830369879 = ((1069660739758 : ℕ) : ZMod 1069660739759) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1069660739759 - 1) / 13 = 82281595366 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 82281595366 = ((1144950070 : ℕ) : ZMod 1069660739759) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1069660739759 - 1) / 73 = 14652886846 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 14652886846 = ((1061627935906 : ℕ) : ZMod 1069660739759) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1069660739759 - 1) / 563 = 1899930266 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1899930266 = ((368040485674 : ℕ) : ZMod 1069660739759) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1069660739759 - 1) / 1001017 = 1068574 from by norm_num]
      have h2 : (17 : ZMod 1069660739759) ^ 1068574 = ((50491089679 : ℕ) : ZMod 1069660739759) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F13_2 : Nat.Prime 2663848877152141313 := by
  refine lucas_primality 2663848877152141313 (3 : ZMod 2663848877152141313) ?_ (fun q hq hd => ?_)
  · rw [show 2663848877152141313 - 1 = 2663848877152141312 from by norm_num]; reduce_mod_char
  · have e : 2663848877152141313 - 1 = [2 ^ 17, 19 ^ 1, 1069660739759 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2663848877152141313 - 1) / 2 = 1331924438576070656 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 1331924438576070656 = ((2663848877152141312 : ℕ) : ZMod 2663848877152141313) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2663848877152141313 - 1) / 19 = 140202572481691648 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 140202572481691648 = ((1712054958658763820 : ℕ) : ZMod 2663848877152141313) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1069660739759).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (2663848877152141313 - 1) / 1069660739759 = 2490368 from by norm_num]
      have h2 : (3 : ZMod 2663848877152141313) ^ 2490368 = ((2177351900160986599 : ℕ) : ZMod 2663848877152141313) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

-- Elimination of F_7, F_10, F_11, F_12, F_13 in S = {z, w}.

theorem kill_fermat_strata {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ x ∈ S, 2100 ≤ x)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hSw : S = {z, w}) (hsm : z < 50010 ∨ w < 50010) :
    padicValNat 2 n % 256 ≠ 128 ∧
    padicValNat 2 n % 2048 ≠ 1024 ∧
    padicValNat 2 n % 4096 ≠ 2048 ∧
    padicValNat 2 n % 8192 ≠ 4096 ∧
    padicValNat 2 n % 16384 ≠ 8192 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ha
    have m1 := forced_in_S (d := 128) hn hS hge h2 ha prime_F7_1 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m2 := forced_in_S (d := 128) hn hS hge h2 ha prime_F7_2 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 223) (q := 7) (by norm_num) (by norm_num) h223 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact two_large_in_pair_false hSw hsm (by norm_num) (by norm_num) (by norm_num) m1 m2
  · intro ha
    have m1 := forced_in_S (d := 1024) hn hS hge h2 ha prime_F10_1 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m2 := forced_in_S (d := 1024) hn hS hge h2 ha prime_F10_2 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact two_large_in_pair_false hSw hsm (by norm_num) (by norm_num) (by norm_num) m1 m2
  · intro ha
    have m1 := forced_in_S (d := 2048) hn hS hge h2 ha prime_F11_1 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m2 := forced_in_S (d := 2048) hn hS hge h2 ha prime_F11_2 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact two_large_in_pair_false hSw hsm (by norm_num) (by norm_num) (by norm_num) m1 m2
  · intro ha
    have m1 := forced_in_S (d := 4096) hn hS hge h2 ha prime_F12_1 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m2 := forced_in_S (d := 4096) hn hS hge h2 ha prime_F12_2 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact two_large_in_pair_false hSw hsm (by norm_num) (by norm_num) (by norm_num) m1 m2
  · intro ha
    have m1 := forced_in_S (d := 8192) hn hS hge h2 ha prime_F13_1 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m2 := forced_in_S (d := 8192) hn hS hge h2 ha prime_F13_2 (by norm_num)
      (dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char))
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact two_large_in_pair_false hSw hsm (by norm_num) (by norm_num) (by norm_num) m1 m2

theorem fermat8_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ x ∈ S, 2100 ≤ x)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (ha : padicValNat 2 n % 512 = 256)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    1238926361552897 ∈ S ∧ 1238926361552897 ^ 8 ∣ n ∧
    n.factorization 1238926361552897 % 32 ≠ 16 ∧
    n.factorization 1238926361552897 % 64 ≠ 32 := by
  have he : n.factorization 2 % (2 * 256) = 256 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 1238926361552897 ∣ 2 ^ 256 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 1238926361552897 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_3 : n.factorization 1238926361552897 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_5 : n.factorization 1238926361552897 % (2 * 2) ≠ 2 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h4_17 : n.factorization 1238926361552897 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by simp))
  have h16_929 : n.factorization 1238926361552897 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 656) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 929 (by norm_num) (by norm_num) (by simp))
  have h32_257 : n.factorization 1238926361552897 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 44) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by simp))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_3
  have hx4 := lift_power_of_two (by decide) hx2 h2_5
  have hx8 := lift_power_of_two (by decide) hx4 h4_17
  have hp8 := power_divides hn prime_F8_1 hFn hx8
  have hp2 : 1238926361552897 ^ 2 ∣ n :=
    (Nat.pow_dvd_pow 1238926361552897 (by decide : 2 ≤ 8)).trans hp8
  exact ⟨(hS _).mpr ⟨prime_F8_1, by norm_num, hp2⟩, hp8, h16_929, h32_257⟩

theorem fermat9_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 1024 = 512)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    2424833 ∈ S ∧ 2424833 ^ 4 ∣ n ∧ n.factorization 2424833 % 16 ≠ 8 := by
  have he : n.factorization 2 % (2 * 512) = 512 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 2424833 ∣ 2 ^ 512 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 2424833 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_107 : n.factorization 2424833 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 106) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 107 (by norm_num) (by norm_num) (by simp))
  have h2_13 : n.factorization 2424833 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by simp))
  have h8_97 : n.factorization 2424833 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 27) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by simp))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_107
  have hx4 := lift_power_of_two (by decide) hx2 h2_13
  have hp4 := power_divides hn prime_F9_1 hFn hx4
  have hp2 : 2424833 ^ 2 ∣ n := (Nat.pow_dvd_pow 2424833 (by decide : 2 ≤ 4)).trans hp4
  exact ⟨(hS _).mpr ⟨prime_F9_1, by norm_num, hp2⟩, hp4, h8_97⟩

theorem z_list_1536 {z : ℕ} (hzp : z.Prime) (hm : z % 1536 = 1025)
    (hlo : 25000 ≤ z) (hhi : z < 50010) :
    z = 25601 ∨ z = 36353 ∨ z = 37889 ∨ z = 40961 ∨ z = 45569 := by
  have hj : z = 1536 * (z / 1536) + 1025 := by omega
  generalize z / 1536 = j at hj
  subst hj
  have h16 : 16 ≤ j := by omega
  have h31 : j ≤ 31 := by omega
  interval_cases j <;> first | (norm_num at hzp; done) | norm_num

theorem seed_ge_50010 {a z w : ℕ} {S : Finset ℕ}
    (hzp : z.Prime) (hSw : S = {z, w}) (hzw : z ≠ w)
    (hthick : 5001 / 5000 < ∏ q ∈ S, (1 + 5 / (q : ℚ)))
    (h256 : 256 ∣ a)
    (hnot10 : a % 2048 ≠ 1024)
    (hF8 : a % 512 = 256 → 1238926361552897 ∈ S)
    (hF9 : a % 1024 = 512 → 2424833 ∈ S)
    (hzd : z ∣ 2 ^ a + 1) (hz768 : z % 768 = 257)
    (hor : 25000 ≤ z ∨ (z = 13313 ∧ w = 39937) ∨ (z = 17921 ∧ w = 10753) ∨
      (z = 19457 ∧ w = 136193)) :
    50010 ≤ z := by
  by_contra hlt
  have hzlt : z < 50010 := by omega
  rcases hor with h25 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h512 : 512 ∣ z - 1 := by
      simpa using mod_two_pow hzp (by omega) (show 2 ^ 8 ∣ a by simpa using h256) hzd
    have hz1536 : z % 1536 = 1025 := by obtain ⟨k, hk⟩ := h512; omega
    rcases z_list_1536 hzp hz1536 h25 hzlt with rfl | rfl | rfl | rfl | rfl
    · exact no_div_mod (r := 10703) (t := 25) (by norm_num) ⟨12, rfl⟩
        (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h256 hzd
    · exact no_div_mod (r := 29658) (t := 71) (by norm_num) ⟨35, rfl⟩
        (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h256 hzd
    · by_cases h512a : 512 ∣ a
      · exact no_div_mod (r := 26416) (t := 37) (by norm_num) ⟨18, rfl⟩
          (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h512a hzd
      · have ha8 : a % 512 = 256 := by obtain ⟨k, rfl⟩ := h256; omega
        have hm := hF8 ha8; rw [hSw] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hw_eq : w = 1238926361552897 := by omega
        subst hw_eq
        rw [hSw, Finset.prod_pair hzw] at hthick
        norm_num at hthick
    · by_cases h512a : 512 ∣ a
      · by_cases h1024a : 1024 ∣ a
        · by_cases h2048a : 2048 ∣ a
          · exact no_div_mod (r := 5114) (t := 5) (by norm_num) ⟨2, rfl⟩
              (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h2048a hzd
          · exact hnot10 (by obtain ⟨k, rfl⟩ := h1024a; omega)
        · have ha9 : a % 1024 = 512 := by obtain ⟨k, rfl⟩ := h512a; omega
          have hm := hF9 ha9; rw [hSw] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          have hw_eq : w = 2424833 := by omega
          subst hw_eq
          rw [hSw, Finset.prod_pair hzw] at hthick
          norm_num at hthick
      · have ha8 : a % 512 = 256 := by obtain ⟨k, rfl⟩ := h256; omega
        have hm := hF8 ha8; rw [hSw] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hw_eq : w = 1238926361552897 := by omega
        subst hw_eq
        rw [hSw, Finset.prod_pair hzw] at hthick
        norm_num at hthick
    · exact no_div_mod (r := 39881) (t := 89) (by norm_num) ⟨44, rfl⟩
        (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h256 hzd
  · by_cases h512a : 512 ∣ a
    · exact no_div_mod (r := 7744) (t := 13) (by norm_num) ⟨6, rfl⟩
        (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h512a hzd
    · have ha8 : a % 512 = 256 := by obtain ⟨k, rfl⟩ := h256; omega
      have hm := hF8 ha8; rw [hSw] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
  · exact no_div_mod (r := 400) (t := 35) (by norm_num) ⟨17, rfl⟩
      (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h256 hzd
  · exact no_div_mod (r := 13260) (t := 19) (by norm_num) ⟨9, rfl⟩
      (by push_cast; reduce_mod_char) (by push_cast; reduce_mod_char) h256 hzd

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn hnsq S hS hadm1 hadm2 d3 d5 d7 d19 d31 d223 d607 hres hwl h48 h128 hthick
    z w hSw hzw hzd hz768 hzeven hz2100 hw2100 hsm hor
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  have hge2100 : ∀ x ∈ S, 2100 ≤ x := by
    intro x hx; rw [hSw] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n := by
    intro q hqp hqlt hqnot hqn
    rcases hwl q hqp hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hqnot (by simp)
  obtain ⟨hnot7, hnot10, hnot11, hnot12, hnot13⟩ :=
    kill_fermat_strata hn hS hge2100 h2n d5 d19 d223 hSw hsm
  have h256 : 256 ∣ padicValNat 2 n := lift_power_of_two (by decide) h128 hnot7
  have hzp : z.Prime := ((hS z).mp (by rw [hSw]; simp)).1
  have ⟨hz2626, hw2626⟩ := pair_lower_2626 hSw hzw hadm1 hadm2
  have hz50010 : 50010 ≤ z := seed_ge_50010 hzp hSw hzw hthick h256 hnot10
    (fun ha8 => (fermat8_powers hn hS hge2100 h2n d5 d19 ha8 hforb).1)
    (fun ha9 => (fermat9_powers hn hS h2n ha9 hforb).1)
    hzd hz768 hor
  have hw_lt : w < 50010 := hsm.resolve_left (not_lt.mpr hz50010)
  by_cases ha8 : padicValNat 2 n % 512 = 256
  · obtain ⟨hm8, hp8, h16, h32⟩ := fermat8_powers hn hS hge2100 h2n d5 d19 ha8 hforb
    rw [hSw] at hm8; simp only [Finset.mem_insert, Finset.mem_singleton] at hm8
    have hz_eq : z = 1238926361552897 :=
      hm8.elim Eq.symm (fun hw_eq => absurd (hw_eq.symm ▸ hw_lt) (by norm_num))
    subst hz_eq
    have hw25000 : w ≤ 25000 :=
      w_le_of_thick (Z := 1238926361552897) (W := 25000) hSw hzw hthick
        (by norm_num) (le_refl _) (by norm_num)
    exact (hA1 n hn hnsq S hS hadm1 hadm2 d3 d5 d7 d19 d31 d223 d607 hres hwl
      h48 ha8 hthick w hSw hw2626 hw25000 hp8 h16 h32).trans
      ((le_max_left A1 A2).trans (le_max_left _ A3))
  · have h512 : 512 ∣ padicValNat 2 n := lift_power_of_two (by decide) h256 ha8
    by_cases ha9 : padicValNat 2 n % 1024 = 512
    · obtain ⟨hm9, hp4, h8⟩ := fermat9_powers hn hS h2n ha9 hforb
      rw [hSw] at hm9; simp only [Finset.mem_insert, Finset.mem_singleton] at hm9
      have hz_eq : z = 2424833 :=
        hm9.elim Eq.symm (fun hw_eq => absurd (hw_eq.symm ▸ hw_lt) (by norm_num))
      subst hz_eq
      have hw25260 : w ≤ 25260 :=
        w_le_of_thick (Z := 2424833) (W := 25260) hSw hzw hthick
          (by norm_num) (le_refl _) (by norm_num)
      exact (hA2 n hn hnsq S hS hadm1 hadm2 d3 d5 d7 d19 d31 d223 d607 hres hwl
        h48 ha9 hthick w hSw hw2626 hw25260 hp4 h8).trans
        ((le_max_right A1 A2).trans (le_max_left _ A3))
    · have h1024 : 1024 ∣ padicValNat 2 n := lift_power_of_two (by decide) h512 ha9
      have h2048 : 2048 ∣ padicValNat 2 n := lift_power_of_two (by decide) h1024 hnot10
      have h4096 : 4096 ∣ padicValNat 2 n := lift_power_of_two (by decide) h2048 hnot11
      have h8192 : 8192 ∣ padicValNat 2 n := lift_power_of_two (by decide) h4096 hnot12
      have h16384 : 16384 ∣ padicValNat 2 n := lift_power_of_two (by decide) h8192 hnot13
      have h32768 : 32768 ∣ z - 1 := by
        simpa using mod_two_pow hzp ((by norm_num : 2 < 50010).trans_le hz50010)
          (show 2 ^ 14 ∣ padicValNat 2 n by simpa using h16384) hzd
      obtain ⟨hz98304, hz65537⟩ := mod_98304_of_32768 hz768 h32768
      have hw40421 : w ≤ 40421 :=
        w_le_of_thick (Z := 65537) (W := 40421) hSw hzw hthick
          (by norm_num) hz65537 (by norm_num)
      exact (hA3 n hn hnsq S hS hadm1 hadm2 d3 d5 d7 d19 d31 d223 d607 hres hwl
        h48 h16384 hthick z w hSw hzw hzd hz98304 hzeven hz65537 hw2626 hw40421).trans
        (le_max_right _ A3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H1_R1
