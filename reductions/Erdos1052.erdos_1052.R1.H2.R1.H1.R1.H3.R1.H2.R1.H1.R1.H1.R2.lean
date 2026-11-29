import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R2`.

Complements the merged valuation-ledger reduction `R1` (PR 51672) by decomposing
exhaustively along the four admissible residue classes `r % 24 ∈ {1, 11, 17, 19}`
of the seed prime `r ∈ (2 ^ a + 1).primeFactors` with `orderOf (-2 : ZMod r) = p ^ (j + 1)`,
while unconditionally proving (for `19 ≤ p ^ (j + 1)`):
1. A sharpened Graham odd-`a` quadratic sparse-kernel exclusion using `β 3 = 4 / 3`,
   `β 7 = (8 / 7) * (14 / 13) * (104 / 102)`, and `β 13 = (14 / 13) * (104 / 102)`:
   `¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧ ∏ z ∈ S, (z^2 + 1) / (z * (z - 2 - S.card)) ≤ 11 / 10)`,
   which drops `128 ≤ z` and immediately forces `3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83`.
2. Exact order and divisibility laws: `orderOf (2 : ZMod r) = 2 * m`, `m ∣ a`, `m ∣ r - 1`,
   `r ∣ 2 ^ m + 1`, `¬ 3 ∣ a`, `¬ r ∣ m`, and `r ∈ n.primeFactors`.
3. Sharp mod-24 arithmetic in each branch:
   - `H1` (`r % 24 = 1`): `r ∈ S`, `24 * m ∣ r - 1`, `457 ≤ r`, `(1 + r^e) % 4 = 2`,
     and a forced odd prime factor `s ∈ n.primeFactors` (`s ≠ 2, 3, r`) of `1 + r^e`.
   - `H2` (`r % 24 = 11`): `r ∈ S`, `2 ∣ n.factorization r`, `∃ k, k % 6 = 5 ∧ r - 1 = 2 * m * k`,
     `191 ≤ r`, `(1 + r^e) % 4 = 2`, and a forced odd prime factor `s ≠ 2, 3, r` of `1 + r^e`.
   - `H3` (`r % 24 = 17`): `r ∈ S`, `2 ∣ n.factorization r`, `∃ k, k % 3 = 2 ∧ r - 1 = 8 * m * k`,
     `305 ≤ r`, `(1 + r^e) % 4 = 2`, and a forced odd prime factor `s ≠ 2, 3, r` of `1 + r^e`.
   - `H4` (`r % 24 = 19`): `∃ k, Odd k ∧ r - 1 = 6 * m * k`, `115 ≤ r`, and either `r ∈ S`
     or `n.factorization r = 1 ∧ ¬ r ^ 2 ∣ 2 ^ m + 1 ∧ ¬ r ∣ a` with
     `∃ z ∈ S, z % 3 = 2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w % 6 = 1 ∧ r + 1 = 4 * z * w`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (kernel_balance path_bound nleaf_bound mersenne_bound exists_child
   facts B_step B_anti one_add_le_B two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src two_src le_fact_of_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (odd_seed_residues)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    19 ≤ p ^ (j + 1) →
    p ^ (j + 1) ∣ padicValNat 2 n → r ∣ 2 ^ (p ^ (j + 1)) + 1 →
    orderOf (2 : ZMod r) = 2 * p ^ (j + 1) →
    r % 24 = 1 → r ∈ S → 24 * p ^ (j + 1) ∣ r - 1 → 457 ≤ r →
    (1 + r ^ n.factorization r) % 4 = 2 →
    (∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ∣ 1 + r ^ n.factorization r) →
    p ^ (j + 1) ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    19 ≤ p ^ (j + 1) →
    p ^ (j + 1) ∣ padicValNat 2 n → r ∣ 2 ^ (p ^ (j + 1)) + 1 →
    orderOf (2 : ZMod r) = 2 * p ^ (j + 1) →
    r % 24 = 11 → r ∈ S → 2 ∣ n.factorization r →
    (∃ k, k % 6 = 5 ∧ r - 1 = 2 * p ^ (j + 1) * k) → 191 ≤ r →
    (1 + r ^ n.factorization r) % 4 = 2 →
    (∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ∣ 1 + r ^ n.factorization r) →
    p ^ (j + 1) ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    19 ≤ p ^ (j + 1) →
    p ^ (j + 1) ∣ padicValNat 2 n → r ∣ 2 ^ (p ^ (j + 1)) + 1 →
    orderOf (2 : ZMod r) = 2 * p ^ (j + 1) →
    r % 24 = 17 → r ∈ S → 2 ∣ n.factorization r →
    (∃ k, k % 3 = 2 ∧ r - 1 = 8 * p ^ (j + 1) * k) → 305 ≤ r →
    (1 + r ^ n.factorization r) % 4 = 2 →
    (∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ∣ 1 + r ^ n.factorization r) →
    p ^ (j + 1) ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    (3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → ¬ 3 ∣ padicValNat 2 n →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    19 ≤ p ^ (j + 1) →
    p ^ (j + 1) ∣ padicValNat 2 n → r ∣ 2 ^ (p ^ (j + 1)) + 1 →
    orderOf (2 : ZMod r) = 2 * p ^ (j + 1) →
    r % 24 = 19 → (∃ k, Odd k ∧ r - 1 = 6 * p ^ (j + 1) * k) → 115 ≤ r →
    (r ∈ S ∨ (n.factorization r = 1 ∧ ¬ r ^ 2 ∣ 2 ^ (p ^ (j + 1)) + 1 ∧ ¬ r ∣ padicValNat 2 n ∧
      ∃ z ∈ S, z % 3 = 2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w % 6 = 1 ∧ r + 1 = 4 * z * w)) →
    p ^ (j + 1) ≤ A

-- Section 1. Sharpened Graham odd-a quadratic sparse-kernel exclusion.

lemma child_7_ge_139 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h49 : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 13) : 139 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 14 ∣ p + 1 := by omega
  have hj10 : j < 10 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

lemma child_13_ge_103 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    103 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 26 ∣ p + 1 := by omega
  have hj4 : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

lemma odd_three_sparse_sq {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha_odd : padicValNat 2 n % 2 = 1)
    (ha19 : 19 ≤ padicValNat 2 n) :
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10) := by
  rintro ⟨hsize, hprod⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm19 : 19 ≤ n.factorization 2 := by rw [hfac2]; exact ha19
  have h2 : 2 ∣ n := two_dvd_of_isUnitaryPerfect h
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have h3src : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [add_comm, hfac2]
    exact three_dvd_two_pow_add_one ha_odd
  have hno3child : ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ 3 ∣ 1 + q ^ n.factorization q := by
    intro q hq hq2 hd
    have := le_fact_of_sq hn0 Nat.prime_three (by norm_num) (two_src h h2pf hq (Ne.symm hq2) h3src hd)
    omega
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := fact_pos hr
    have hnot2 : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) with hPdef
  set M := (n.primeFactors.erase 2).filter (fun r => r ∈ S) with hMdef
  set K := ∏ z ∈ M, z ^ n.factorization z with hKdef
  set K' := ∏ z ∈ M, (1 + z ^ n.factorization z) with hK'def
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hPno3 : ∀ p ∈ P, ¬ 3 ∣ p + 1 := fun p hp hd => by
    obtain ⟨h1, hpS⟩ := Finset.mem_filter.mp hp
    have hpf := Finset.mem_of_mem_erase h1
    have hp2 := Finset.ne_of_mem_erase h1
    have hp1 := hs p hpf hp2 hpS
    apply hno3child p hpf hp2
    rw [hp1, pow_one, add_comm]
    exact hd
  have hMmem : ∀ z ∈ M, z.Prime ∧ z ∈ S ∧ 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨_, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hzS
    exact ⟨hzp, hzS, (hzp.pow_dvd_iff_le_factorization hn0).mp hzsq⟩
  have hK0 : 0 < K := Finset.prod_pos fun z hz => pow_pos (hMmem z hz).1.pos _
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzS, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzS
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child S
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 4 / 3
    else if p = 7 then (8 / 7) * ((14 / 13) * (104 / 102))
    else if p = 13 then (14 / 13) * (104 / 102)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    dsimp only [β]
    split_ifs with e3 e7 e13
    · subst e3; norm_num
    · subst e7; norm_num
    · subst e13; norm_num
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have hdiv : g p ∣ p + 1 := (hg p).1
      by_cases e3 : g p = 3
      · exfalso
        exact hPno3 p hp (e3 ▸ hdiv)
      by_cases e7 : g p = 7
      · rw [e7] at hdiv ⊢
        have h7notS : 7 ∉ S := e7 ▸ hc.2.2
        have h49 : ¬ 7 * 7 ∣ p + 1 := S4b 7 (by norm_num) (by norm_num) h7notS p hp
        have hb7 : β 7 = (8 / 7) * ((14 / 13) * (104 / 102)) := by dsimp only [β]; norm_num
        rw [hb7]
        by_cases ep13 : p = 13
        · subst ep13
          have hb13 : β 13 = (14 / 13) * (104 / 102) := by dsimp only [β]; norm_num
          rw [hb13]
          norm_num
        · have hp139 : 139 ≤ p := child_7_ge_139 (hP p hp).1 hdiv (hPno3 p hp) h49 ep13
          have hbp : β p ≤ ((139 : ℕ) + 1 : ℚ) / ((139 : ℕ) - 1 : ℚ) :=
            (hB p hp).2.trans (B_anti (by norm_num) hp139)
          norm_num at hbp ⊢
          linarith
      by_cases e13 : g p = 13
      · rw [e13] at hdiv ⊢
        have hp103 : 103 ≤ p := child_13_ge_103 (hP p hp).1 hdiv (hPno3 p hp)
        have hbp : β p ≤ ((103 : ℕ) + 1 : ℚ) / ((103 : ℕ) - 1 : ℚ) :=
          (hB p hp).2.trans (B_anti (by norm_num) hp103)
        have hb13 : β 13 = (14 / 13) * (104 / 102) := by dsimp only [β]; norm_num
        rw [hb13]
        norm_num at hbp ⊢
        linarith
      · have hbg : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1) := by
          dsimp only [β]
          rw [if_neg e3, if_neg e7, if_neg e13]
        rw [hbg]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1)))
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ S := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h1 : g q = 1
    · exact (hg q).2.1 h1
    · exact absurd (hgP q hqP h1) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_bound (fun z hz => ⟨((hS z).mp hz).1, hsize z hz⟩) _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    refine ⟨?_, hne, hleaf q hqL⟩
    rcases hqP.1.eq_two_or_odd with h2q | hodd
    · exact absurd h2q hqP.2
    · omega
  have hβ1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    dsimp only [β]
    norm_num
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) hβ1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hSq : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by exact_mod_cast hsize z hz
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have := hSq z hz
      exact div_nonneg (by linarith) (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le) hΛ0
  have hratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
    dsimp only [K', K]
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity)))
    obtain ⟨hzp, _, he⟩ := hMmem z hz
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
    have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
    rw [div_le_iff₀ (by positivity)]
    have hge1 : 1 ≤ (1 / (z : ℚ) ^ 2) * (z : ℚ) ^ n.factorization z := by
      rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact hpow
    nlinarith
  have hK2 : (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 11 / 10 := by
    calc (K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))
        ≤ (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          mul_le_mul_of_nonneg_right hratio hΛ0
      _ = ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun z hz => ?_
          have := hSq z hz
          have hzpos : (z : ℚ) ≠ 0 := by linarith
          have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
          field_simp
      _ ≤ 11 / 10 := hprod
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) *
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ n.factorization 2 + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (n.factorization 2 + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h' := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h'
      exact h'
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 + 1 / (2 : ℚ) ^ 19 := by
    have hpow : (2 : ℚ) ^ 19 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) hm19
    have := one_div_le_one_div_of_le (by positivity) hpow
    linarith
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    dsimp only [β]
    norm_num
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hfinal : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 19) * (11 / 10) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ((K' : ℚ) / K) *
            ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ (1 + 1 / (2 : ℚ) ^ 19) * ((K' : ℚ) / K) *
            ((∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
              ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT hKr0) (hpath.trans hprodL)
            (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hKr0)
      _ = (1 + 1 / (2 : ℚ) ^ 19) *
            (((K' : ℚ) / K * ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ)))) *
              ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by ring
      _ ≤ (1 + 1 / (2 : ℚ) ^ 19) * ((11 / 10) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hM0) (by norm_num)
      _ = (1 + 1 / (2 : ℚ) ^ 19) * (11 / 10) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by ring
  have hlt : (1 + 1 / (2 : ℚ) ^ 19) * (11 / 10) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) < 2 := by
    dsimp only [β]
    norm_num
  linarith

lemma card_two_le_83 {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 11 / 10)) :
    3 ≤ S.card ∨ ∃ z ∈ S, z ≤ 83 := by
  by_cases h3 : 3 ≤ S.card
  · exact Or.inl h3
  right
  have hc2 : S.card = 2 := by omega
  by_contra hno
  have hall : ∀ z ∈ S, 89 ≤ z := by
    intro z hz
    have hgt : 83 < z := by
      by_contra hle
      exact hno ⟨z, hz, by omega⟩
    have hzp := ((hS z).mp hz).1
    by_contra hlt89
    have : z = 84 ∨ z = 85 ∨ z = 86 ∨ z = 87 ∨ z = 88 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hzp
  apply hnot
  refine ⟨fun z hz => by have := hall z hz; omega, ?_⟩
  rw [hc2]
  have hterm : ∀ z ∈ S,
      (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (2 : ℕ)))) ≤ 7922 / 7565 := by
    intro z hz
    have hzq : (89 : ℚ) ≤ z := by exact_mod_cast hall z hz
    have hden : (z : ℚ) - 2 - (2 : ℕ) = (z : ℚ) - 4 := by push_cast; ring
    rw [hden, div_le_iff₀ (by nlinarith)]
    have hfac : 0 ≤ ((z : ℚ) - 89) * (357 * (z : ℚ) + 85) := by nlinarith
    nlinarith
  have hprod : ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (2 : ℕ)))) ≤
      ∏ _z ∈ S, (7922 / 7565 : ℚ) :=
    Finset.prod_le_prod (fun z hz => by
      have hzq : (89 : ℚ) ≤ z := by exact_mod_cast hall z hz
      have hden : (z : ℚ) - 2 - (2 : ℕ) = (z : ℚ) - 4 := by push_cast; ring
      rw [hden]
      exact div_nonneg (by positivity) (by nlinarith)) hterm
  rw [Finset.prod_const, hc2] at hprod
  norm_num at hprod ⊢
  linarith

-- Section 2. Exact multiplicative order of 2 and -2, and mod-24 arithmetic.

lemma order_two_and_div {r a m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : Odd a) (hm : Odd m)
    (hd : r ∣ 2 ^ a + 1) (ho : orderOf (-2 : ZMod r) = m) :
    m ∣ a ∧ m ∣ r - 1 ∧ r ∣ 2 ^ m + 1 ∧ ¬ r ∣ m ∧ orderOf (2 : ZMod r) = 2 * m := by
  let : Fact r.Prime := ⟨hr⟩
  have hn2 : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hnz : (-2 : ZMod r) ≠ 0 := by
    intro e
    have h20 : ((2 : ℕ) : ZMod r) = 0 := by simpa using neg_eq_zero.mp e
    exact hn2 ((ZMod.natCast_eq_zero_iff 2 r).mp h20)
  have hc : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hc
  have hoa : (-2 : ZMod r) ^ a = 1 := by rw [ha.neg_pow]; linear_combination -hc
  have hma : m ∣ a := ho ▸ orderOf_dvd_of_pow_eq_one hoa
  have hmr : m ∣ r - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have hpowm := pow_orderOf_eq_one (-2 : ZMod r)
  rw [ho, hm.neg_pow] at hpowm
  have h2m : (2 : ZMod r) ^ m = -1 := by linear_combination -hpowm
  have hmd : r ∣ 2 ^ m + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination h2m
  have hr1 : 1 < r := hr.one_lt
  have hml : m ≤ r - 1 := Nat.le_of_dvd (by omega) hmr
  have hnm : ¬ r ∣ m := fun h => (by omega : ¬ r ≤ m) (Nat.le_of_dvd hm.pos h)
  have ho2 : orderOf (2 : ZMod r) = 2 * m := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, h2m, neg_one_sq]
    · set d := orderOf (2 : ZMod r)
      have h2d : (2 : ZMod r) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod r)
      have hneg1_ne : (-1 : ZMod r) ≠ 1 := by
        intro hbad
        have h2z : ((2 : ℕ) : ZMod r) = 0 := by
          calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
            _ = (1 : ZMod r) + (-1 : ZMod r) := congrArg ((1 : ZMod r) + ·) hbad.symm
            _ = 0 := by ring
        exact hn2 ((ZMod.natCast_eq_zero_iff 2 r).mp h2z)
      have h2sq : (-2 : ZMod r) ^ (2 * d) = 1 := by
        rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, h2d, one_pow]
      have hmd2 : m ∣ 2 * d := ho ▸ orderOf_dvd_of_pow_eq_one h2sq
      have hcop : m.Coprime 2 := Nat.coprime_two_right.mpr hm
      have hmd' : m ∣ d := hcop.dvd_of_dvd_mul_left hmd2
      have hdeven : 2 ∣ d := by
        by_contra hodd
        have hdo : Odd d := Nat.odd_iff.mpr (by omega)
        obtain ⟨k, hk⟩ := hmd'
        have hko : Odd k := (Nat.odd_mul.mp (hk ▸ hdo)).2
        have hbad : (2 : ZMod r) ^ d = -1 := by
          rw [hk, pow_mul, h2m, hko.neg_one_pow]
        exact hneg1_ne (hbad.symm.trans h2d)
      exact (Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd hdeven hmd'
  exact ⟨hma, hmr, hmd, hnm, ho2⟩

lemma odd_prime_factor_of_one_add_pow {n r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hrpf : r ∈ n.primeFactors) (hr3 : 3 ≤ r)
    (hmod4 : (1 + r ^ n.factorization r) % 4 = 2) :
    ∃ s ∈ n.primeFactors, s ≠ 2 ∧ s ≠ 3 ∧ s ≠ r ∧ s ∣ 1 + r ^ n.factorization r := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrpf
  have hepos : 1 ≤ n.factorization r := fact_pos hrpf
  set M := (1 + r ^ n.factorization r) / 2
  have h2M : 2 * M = 1 + r ^ n.factorization r := by omega
  have hModd : M % 2 = 1 := by omega
  have hMgt1 : 1 < M := by
    have : r ^ 1 ≤ r ^ n.factorization r := Nat.pow_le_pow_right (by omega) hepos
    rw [pow_one] at this
    omega
  set s := M.minFac
  have hsp : s.Prime := Nat.minFac_prime (by omega)
  have hsM : s ∣ M := Nat.minFac_dvd M
  have hs2 : s ≠ 2 := fun h2s => by have : 2 ∣ M := h2s ▸ hsM; omega
  have hsd : s ∣ 1 + r ^ n.factorization r := hsM.trans ⟨2, by rw [mul_comm, h2M]⟩
  have hsr : s ≠ r := fun hrs => by
    have hpow : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    exact hrp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr (hrs ▸ hsd))
  have hsn : s ∣ n := dvd_of_dvd_two_mul (cop2 hsp hs2) (dvd_two_mul_of_src h hrpf hsd)
  have hspf : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hsp, hsn, hn0⟩
  have hs3 : s ≠ 3 := by
    intro h3s
    have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn0⟩
    have h3src : 3 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [add_comm, fact2_eq]; exact three_dvd_two_pow_add_one ha
    have hr2 : r ≠ 2 := by omega
    have := le_fact_of_sq hn0 Nat.prime_three (by norm_num)
      (two_src h h2pf hrpf (Ne.symm hr2) h3src (h3s ▸ hsd))
    omega
  exact ⟨s, hspf, hs2, hs3, hsr, hsd⟩

lemma not_dvd_a_of_simple_seed {n r m : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : Odd (padicValNat 2 n)) (hma : m ∣ padicValNat 2 n)
    (hrm : ¬ r ∣ m) (hmd : r ∣ 2 ^ m + 1) (hfr : n.factorization r = 1) :
    ¬ r ∣ padicValNat 2 n := by
  intro hra
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := hma
  have hko : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
  have hrk : r ∣ k := (hr.coprime_iff_not_dvd.mpr hrm).dvd_of_dvd_mul_left (hk ▸ hra)
  have hn2 : ¬ r ∣ 2 := fun h' => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h')
  have hlte := padicValNat.pow_add_pow (x := 2 ^ m) (y := 1)
    (hr.odd_of_ne_two hr2) hmd (fun h' => hn2 (hr.dvd_of_dvd_pow h')) hko
  rw [one_pow, ← pow_mul, ← hk] at hlte
  have hv1 : 1 ≤ padicValNat r (2 ^ m + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp (by simpa using hmd)
  have hvk : 1 ≤ padicValNat r k :=
    (padicValNat_dvd_iff_le hko.pos.ne').mp (by simpa using hrk)
  have hne_a : 2 ^ padicValNat 2 n + 1 ≠ 0 := by positivity
  have hsq : r ^ 2 ∣ 2 ^ padicValNat 2 n + 1 :=
    (padicValNat_dvd_iff_le hne_a).mpr (by omega)
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have h2n : r * r ∣ 2 * n := by
    rw [← pow_two]
    exact dvd_two_mul_of_src h h2pf (by rwa [fact2_eq, add_comm])
  have := le_fact_of_sq h.2.ne' hr hr2 h2n
  omega

lemma mod24_of_mod8_mod3 {r : ℕ} (h8 : r % 8 = 1 ∨ r % 8 = 3) (h3 : r % 3 = 1 ∨ r % 3 = 2) :
    r % 24 = 1 ∨ r % 24 = 11 ∨ r % 24 = 17 ∨ r % 24 = 19 := by omega

-- Section 3. Main theorem splitting exhaustively on r % 24 ∈ {1, 11, 17, 19}.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max (max A1 A2) (max A3 A4)) 18, ?_⟩
  intro n h S hS hCard _ h3fac ha r hrpf2 hsup p j hp hp3 ho
  by_cases hm19 : 19 ≤ p ^ (j + 1)
  swap
  · exact (by omega : p ^ (j + 1) ≤ 18).trans (le_max_right _ _)
  have hn0 : n ≠ 0 := h.2.ne'
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrpf2
  have hrd2a : r ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hrpf2
  have hao : Odd (padicValNat 2 n) := Nat.odd_iff.mpr ha
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hmo : Odd (p ^ (j + 1)) := (hp.odd_of_ne_two hp2).pow
  have h8 := odd_seed_residues hrp hao hrd2a
  have hr2 : r ≠ 2 := by omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have h1o : orderOf (-2 : ZMod 3) = 1 := by
      have : (-2 : ZMod 3) = 1 := by decide
      rw [this, orderOf_one]
    rw [h1o] at ho
    omega
  obtain ⟨hma, hmr, hmd, hrm, ho2⟩ := order_two_and_div hrp hr2 hao hmo hrd2a ho
  have ha19 : 19 ≤ padicValNat 2 n := hm19.trans (Nat.le_of_dvd hao.pos hma)
  obtain ⟨ha3, hsimple, heven, _⟩ := branch_odd h hS h3fac ha
  have hno3a : ¬ 3 ∣ padicValNat 2 n := fun h' => ha3 (Nat.mod_eq_zero_of_dvd h')
  have hsp := odd_three_sparse_sq h hS h3fac ha ha19
  have hsmallS := card_two_le_83 hS hCard hsp
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn0⟩
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2)
    (dvd_two_mul_of_src h h2pf (by rwa [fact2_eq, add_comm]))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
  have hr_mod3 : r % 3 = 1 ∨ r % 3 = 2 := by
    have : r % 3 ≠ 0 := fun h0 =>
      hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  have hm_mod6 : p ^ (j + 1) % 6 = 1 := by
    have hpm6 : p % 6 = 1 := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    rw [Nat.pow_mod, hpm6, one_pow]
    norm_num
  have hcop3 : (3 : ℕ).Coprime (p ^ (j + 1)) := by
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
    intro hd3
    have : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hd3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
    omega
  have hm_cop6 : (p ^ (j + 1)).Coprime 6 := by
    have hcop2 : (p ^ (j + 1)).Coprime 2 := Nat.coprime_two_right.mpr hmo
    exact hcop2.mul_right hcop3.symm
  have hcop24 : (p ^ (j + 1)).Coprime 24 := by
    have hcop8 : (p ^ (j + 1)).Coprime 8 := (Nat.coprime_two_right.mpr hmo).pow_right 3
    simpa [show (24 : ℕ) = 8 * 3 by norm_num] using hcop8.mul_right hcop3.symm
  have h24cases := mod24_of_mod8_mod3 h8 hr_mod3
  rcases h24cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: r % 24 = 1
    have hrS : r ∈ S := hsup.resolve_right (fun h' => by omega)
    have h24m : 24 * p ^ (j + 1) ∣ r - 1 :=
      hcop24.symm.mul_dvd_of_dvd_of_dvd (by omega : 24 ∣ r - 1) hmr
    have hr457 : 457 ≤ r := by
      have hpos : 0 < r - 1 := by have := hrp.two_le; omega
      have hle := Nat.le_of_dvd hpos h24m
      omega
    have hmod4 : (1 + r ^ n.factorization r) % 4 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod, show r % 4 = 1 by omega, one_pow]
      norm_num
    have hodd_s := odd_prime_factor_of_one_add_pow h h3fac ha hrpf (by omega) hmod4
    exact (h1 n h S hS hsmallS hsp h3fac ha hno3a r hrpf2 p j hp hp3 ho hm19 hma hmd ho2
      hc1 hrS h24m hr457 hmod4 hodd_s).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · -- Branch H2: r % 24 = 11
    have hrS : r ∈ S := by
      have hpos := fact_pos hrpf
      by_contra hrnS
      have h1r : n.factorization r = 1 := by
        by_contra hne1
        exact hrnS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
      exact hsimple r hrpf hr2 h1r (by omega)
    have hev : 2 ∣ n.factorization r := Nat.dvd_of_mod_eq_zero (heven r hrS (by omega))
    have h2m : 2 * p ^ (j + 1) ∣ r - 1 :=
      (Nat.coprime_two_left.mpr hmo).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ r - 1) hmr
    obtain ⟨k, hk⟩ := h2m
    have hk6 : k % 6 = 5 := by
      have hrmod12 : (r - 1) % 12 = 10 := by omega
      rw [hk, mul_assoc, Nat.mul_mod] at hrmod12
      have hkm : (p ^ (j + 1) * k) % 6 = k % 6 := by
        rw [Nat.mul_mod, hm_mod6, one_mul, Nat.mod_mod]
      omega
    have hr191 : 191 ≤ r := by
      have hk5 : 5 ≤ k := by omega
      have : 2 * 19 * 5 ≤ 2 * p ^ (j + 1) * k := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm19) hk5
      omega
    have hmod4 : (1 + r ^ n.factorization r) % 4 = 2 := by
      obtain ⟨u, hu⟩ := hev
      rw [hu, pow_mul, Nat.add_mod, Nat.pow_mod, show r ^ 2 % 4 = 1 by
        rw [Nat.pow_mod, show r % 4 = 3 by omega], one_pow]
      norm_num
    have hodd_s := odd_prime_factor_of_one_add_pow h h3fac ha hrpf (by omega) hmod4
    exact (h2 n h S hS hsmallS hsp h3fac ha hno3a r hrpf2 p j hp hp3 ho hm19 hma hmd ho2
      hc2 hrS hev ⟨k, hk6, hk⟩ hr191 hmod4 hodd_s).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · -- Branch H3: r % 24 = 17
    have hrS : r ∈ S := hsup.resolve_right (fun h' => by omega)
    have hev : 2 ∣ n.factorization r := Nat.dvd_of_mod_eq_zero (heven r hrS (by omega))
    have h8m : 8 * p ^ (j + 1) ∣ r - 1 :=
      ((Nat.coprime_two_left.mpr hmo).pow_left 3).mul_dvd_of_dvd_of_dvd (by omega : 8 ∣ r - 1) hmr
    obtain ⟨k, hk⟩ := h8m
    have hk3 : k % 3 = 2 := by
      have hrmod3 : (r - 1) % 3 = 1 := by omega
      have h8m3 : (8 * p ^ (j + 1)) % 3 = 2 := by
        rw [Nat.mul_mod, show p ^ (j + 1) % 3 = 1 by omega]
      rw [hk, Nat.mul_mod, h8m3] at hrmod3
      omega
    have hr305 : 305 ≤ r := by
      have hk2 : 2 ≤ k := by omega
      have : 8 * 19 * 2 ≤ 8 * p ^ (j + 1) * k := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hm19) hk2
      omega
    have hmod4 : (1 + r ^ n.factorization r) % 4 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod, show r % 4 = 1 by omega, one_pow]
      norm_num
    have hodd_s := odd_prime_factor_of_one_add_pow h h3fac ha hrpf (by omega) hmod4
    exact (h3 n h S hS hsmallS hsp h3fac ha hno3a r hrpf2 p j hp hp3 ho hm19 hma hmd ho2
      hc3 hrS hev ⟨k, hk3, hk⟩ hr305 hmod4 hodd_s).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  · -- Branch H4: r % 24 = 19
    have h6m : 6 * p ^ (j + 1) ∣ r - 1 :=
      hm_cop6.symm.mul_dvd_of_dvd_of_dvd (by omega : 6 ∣ r - 1) hmr
    obtain ⟨k, hk⟩ := h6m
    have hko : Odd k := by
      by_contra hnot_odd
      obtain ⟨v, hv⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
      have h12 : 12 ∣ r - 1 := ⟨p ^ (j + 1) * v, by rw [hk, hv]; ring⟩
      omega
    have hr115 : 115 ≤ r := by
      have hk1 : 1 ≤ k := hko.pos
      have : 6 * 19 * 1 ≤ 6 * p ^ (j + 1) * k := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hm19) hk1
      omega
    have hbranch : r ∈ S ∨ (n.factorization r = 1 ∧ ¬ r ^ 2 ∣ 2 ^ (p ^ (j + 1)) + 1 ∧
        ¬ r ∣ padicValNat 2 n ∧
        ∃ z ∈ S, z % 3 = 2 ∧ 2 ∣ n.factorization z ∧ ∃ w, w % 6 = 1 ∧ r + 1 = 4 * z * w) := by
      by_cases hrS : r ∈ S
      · exact Or.inl hrS
      right
      have hfr1 : n.factorization r = 1 := by
        have hpos := fact_pos hrpf
        by_contra hne1
        exact hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
      have hnot_sq : ¬ r ^ 2 ∣ 2 ^ (p ^ (j + 1)) + 1 := by
        intro hsq
        obtain ⟨u, hu⟩ := hma
        have huo : Odd u := (Nat.odd_mul.mp (hu ▸ hao)).2
        have hlift := huo.nat_add_dvd_pow_add_pow (2 ^ (p ^ (j + 1))) 1
        rw [one_pow, ← pow_mul, ← hu] at hlift
        have h2n : r * r ∣ 2 * n := by
          rw [← pow_two]
          exact dvd_two_mul_of_src h h2pf (by rw [fact2_eq, add_comm]; exact hsq.trans hlift)
        have := le_fact_of_sq hn0 hrp hr2 h2n
        omega
      have hnot_ra : ¬ r ∣ padicValNat 2 n :=
        not_dvd_a_of_simple_seed h hrp hr2 hao hma hrm hmd hfr1
      obtain ⟨_, z, hzS, hz3, hzd⟩ := hsup.resolve_left hrS
      obtain ⟨w, hw⟩ := hzd
      have hzp := ((hS z).mp hzS).1
      have hz2 := ((hS z).mp hzS).2.1
      have hzodd : z % 2 = 1 := Nat.odd_iff.mp (hzp.odd_of_ne_two hz2)
      have hz6 : z % 6 = 5 := by omega
      have hdiv6 : ((r + 1) / 4) % 6 = 5 := by omega
      rw [hw, Nat.mul_mod, hz6] at hdiv6
      have hw6 : w % 6 = 1 := by omega
      have hzev : 2 ∣ n.factorization z := Nat.dvd_of_mod_eq_zero (heven z hzS hz3)
      exact ⟨hfr1, hnot_sq, hnot_ra, z, hzS, hz3, hzev, w, hw6, by rw [mul_assoc, ← hw]; omega⟩
    exact (h4 n h S hS hsmallS hsp h3fac ha hno3a r hrpf2 p j hp hp3 ho hm19 hma hmd ho2
      hc4 ⟨k, hko, hk⟩ hr115 hbranch).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R2
