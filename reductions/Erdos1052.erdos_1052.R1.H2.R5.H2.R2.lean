import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R5.H2.R2

Step `H2` of `Erdos1052.erdos_1052.R1.H2.R5` bounds `a = padicValNat 2 n` over unitary perfect
numbers `n` with non-squarefree odd part whose smallest odd prime factor `p` divides `n` once
(`n.factorization p = 1`) and is a Mersenne prime (`p + 1 = 2 ^ c`).

We prove four unconditional structural laws before splitting into the `p = 3` (`c = 2`, `H1`)
and higher Mersenne (`3 ≤ c`, `7 ≤ p`, `H2`) regimes:
1. **Repeated odd witness & binary reserve (`2 ≤ c`, `∃ r > p` with `2 ≤ v_r(n)`, `c ≤ a`)**:
   non-squarefreeness of `n / 2 ^ a` supplies an odd prime `r ∈ n.primeFactors` with
   `2 ≤ n.factorization r`, hence `r ≠ p`, `p < r`, and `(1 + p) * (1 + r ^ v_r(n)) ∣ 2 * n`
   gives `2 ^ (c + 1) ∣ 2 * n`, forcing `c ≤ a` and `2 ^ a + 1 ∣ n`.
2. **Bottom `p = 3` (`c = 2`) `3`-adic conservation (`H1`)**:
   `n.factorization 3 = 1` forbids `9 ∣ n` and hence `¬ 9 ∣ 2 ^ a + 1`. Whenever `Odd a`,
   `¬ 3 ∣ a` (since `9 ∣ 2 ^ 3 + 1`), and `3 ∣ 2 ^ a + 1` exhausts the unique factor of `3` in
   `2 * n`, forcing `¬ 3 ∣ 1 + q ^ n.factorization q` for every odd prime `q ∈ n.primeFactors`
   (in particular `Even (n.factorization q)` whenever `q % 3 = 2`).
3. **Higher Mersenne bottom `3 ≤ c` (`7 ≤ p = 2 ^ c - 1`) forces `Odd c`, `4 ∣ a`, and `{3, 5}`-free
   unitary factors (`H2`)**:
   - Minimality of `p ≥ 7` excludes both `3` and `5` from `n.primeFactors` (`¬ 3 ∣ n`, `¬ 5 ∣ n`).
   - Primality of `2 ^ c - 1` with `3 ≤ c` forces `Odd c` (if `Even c`, `3 ∣ 2 ^ c - 1`).
   - Since `2 ^ a + 1 ∣ n`, `¬ 3 ∣ n` excludes `Odd a` and `¬ 5 ∣ n` excludes `a % 4 = 2`,
     forcing `4 ∣ a`.
   - Every `q ∈ n.primeFactors` satisfies `¬ 3 ∣ 1 + q ^ n.factorization q` and
     `¬ 5 ∣ 1 + q ^ n.factorization q`, forcing `q % 15 ∈ {1, 7, 13}` for every simple odd prime
     `q` of `n` and `Even (n.factorization q)` whenever `q % 3 = 2`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @Hankyone and
@adammcarter's reductions `Erdos1052.erdos_1052.R1` and `Erdos1052.erdos_1052.R1.H2.R5`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2

open scoped BigOperators

private theorem exists_repeated_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨r, hr_pr, hr2_dvd⟩ := hsq
  have hdvd_n : (r * r) ∣ n := hr2_dvd.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hr_n : r ∣ n := (dvd_mul_right r r).trans hdvd_n
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hr2_dvd
    have hpow : 2 ^ (padicValNat 2 n + 2) ∣ n := by
      refine ⟨k, ?_⟩
      have hmul : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
        (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
      rw [hk] at hmul
      calc n = 2 ^ padicValNat 2 n * (2 * 2 * k) := hmul
        _ = 2 ^ (padicValNat 2 n + 2) * k := by ring
    have hle := (padicValNat_dvd_iff_le hn0).mp hpow
    omega
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr_pr, hr_n, hn0⟩, hr2, ?_⟩
  exact (hr_pr.pow_dvd_iff_le_factorization hn0).mp (by simpa [sq] using hdvd_n)

private theorem c_bounds_and_seed {n p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n))
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q)
    (hvp : n.factorization p = 1) (hpc : p + 1 = 2 ^ c) :
    2 ≤ c ∧ c ≤ padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
  have hc2 : 2 ≤ c := by
    by_contra! hlt
    interval_cases c <;> omega
  obtain ⟨r, hr_mem, hr2, hvr2⟩ := exists_repeated_odd hn hsq
  have hr_ne_p : p ≠ r := by
    rintro rfl
    omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hfp_pr :
      ∏ x ∈ ({p, r} : Finset ℕ), (1 + x ^ n.factorization x) =
        (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) :=
    Finset.prod_pair hr_ne_p
  have hpair : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    rw [← hprod, ← hfp_pr]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [hvp, pow_one, add_comm 1 p, hpc] at hpair
  have hr_odd : Odd r := (Nat.prime_of_mem_primeFactors hr_mem).odd_of_ne_two hr2
  have h2_r : 2 ∣ 1 + r ^ n.factorization r := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hr_odd.pow).add_one
  have hpow_dvd : 2 ^ (c + 1) ∣ 2 * n := by
    have hmul : 2 ^ c * 2 ∣ 2 ^ c * (1 + r ^ n.factorization r) := mul_dvd_mul_left (2 ^ c) h2_r
    rw [← pow_succ] at hmul
    exact hmul.trans hpair
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_le : c + 1 ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hpow_dvd
  rw [padicValNat.mul (by decide) hn0, padicValNat_self] at hval_le
  have hca : c ≤ padicValNat 2 n := by omega
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have hdvd_seed_2n : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  have hseed_odd : Odd (2 ^ padicValNat 2 n + 1) := by
    refine ⟨2 ^ (padicValNat 2 n - 1), ?_⟩
    have hexp : padicValNat 2 n = (padicValNat 2 n - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ, mul_comm]
  have hseed_n : 2 ^ padicValNat 2 n + 1 ∣ n :=
    hseed_odd.coprime_two_right.dvd_of_dvd_mul_left (by simpa [add_comm] using hdvd_seed_2n)
  exact ⟨hc2, hca, hseed_n⟩

private theorem bottom_three_laws {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hv3 : n.factorization 3 = 1)
    (ha2 : 2 ≤ padicValNat 2 n) (hseed : 2 ^ padicValNat 2 n + 1 ∣ n) :
    ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
    (Odd (padicValNat 2 n) → ¬ 3 ∣ padicValNat 2 n ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ 3 ∣ 1 + q ^ n.factorization q) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnot9n : ¬ 9 ∣ n := by
    intro h9
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (show 3 ^ 2 ∣ n from h9)
    omega
  have hnot9seed : ¬ 9 ∣ 2 ^ a + 1 := fun h9 => hnot9n (h9.trans hseed)
  refine ⟨hnot9seed, fun ha_odd => ?_⟩
  have hno3a : ¬ 3 ∣ a := by
    intro h3a
    obtain ⟨k, hk⟩ := h3a
    have hk_odd : Odd k := by
      have ha_odd' : Odd (3 * k) := hk ▸ ha_odd
      exact Odd.of_dvd_nat ha_odd' ⟨3, mul_comm 3 k⟩
    have hd9 : 2 ^ 3 + 1 ∣ 2 ^ a + 1 := by
      rw [hk, pow_mul 2 3 k]
      have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1 (n := k) hk_odd
      rwa [one_pow] at hd
    exact hnot9seed (by simpa using hd9)
  refine ⟨hno3a, fun q hq hq2 hd3q => ?_⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]
    omega
  have h3seed : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [hfac2, add_comm]
    have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) ha_odd
    simpa using hd
  have hsub : ({2, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h2mem
    · rwa [Finset.mem_singleton.mp hx]
  have hfp_2q :
      ∏ x ∈ ({2, q} : Finset ℕ), (1 + x ^ n.factorization x) =
        (1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) :=
    Finset.prod_pair hq2.symm
  have hpair : (1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hprod, ← hfp_2q]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h9_2n : 9 ∣ 2 * n := (show 9 = 3 * 3 by decide) ▸ (mul_dvd_mul h3seed hd3q).trans hpair
  exact hnot9n ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9_2n)

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
  decide

private theorem higher_mersenne_laws {n p c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q)
    (hpc : p + 1 = 2 ^ c) (hc3 : 3 ≤ c) (hseed : 2 ^ padicValNat 2 n + 1 ∣ n) :
    7 ≤ p ∧ Odd c ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ∣ padicValNat 2 n ∧
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) := by
  set a := padicValNat 2 n
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h8 : 8 ≤ 2 ^ c :=
    (by decide : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hc3)
  have hp7 : 7 ≤ p := by omega
  have hno3n : ¬ 3 ∣ n := by
    intro h3n
    have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
    have := hmin 3 h3mem (by decide)
    omega
  have hno5n : ¬ 5 ∣ n := by
    intro h5n
    have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
    have := hmin 5 h5mem (by decide)
    omega
  have hc_odd : Odd c := by
    rcases Nat.even_or_odd c with hev | hod
    · exfalso
      obtain ⟨m, rfl⟩ := hev
      have hm1 : 1 ≤ m := by omega
      have hd3 : 3 ∣ 2 ^ (m + m) - 1 := by
        have hmod : (2 ^ (m + m)) % 3 = 1 := by
          rw [← two_mul, pow_mul, Nat.pow_mod]
          norm_num
        omega
      have hp_eq : p = 2 ^ (m + m) - 1 := by omega
      rw [← hp_eq] at hd3
      have heq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp hd3
      omega
    · exact hod
  have ha_ev : Even a := by
    rcases Nat.even_or_odd a with hev | hod
    · exact hev
    · exfalso
      have hd3 : 3 ∣ 2 ^ a + 1 := by
        have hd := Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) hod
        simpa using hd
      exact hno3n (hd3.trans hseed)
  have h4a : 4 ∣ a := by
    obtain ⟨k, hk⟩ := ha_ev
    by_contra hnot4
    have hm4 : a % 4 = 2 := by omega
    exact hno5n ((seed_five hm4).trans hseed)
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hno35_fac : ∀ q ∈ n.primeFactors,
      ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q := by
    intro q hq
    have hd_2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
    refine ⟨fun h3 => hno3n ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (h3.trans hd_2n)),
            fun h5 => hno5n ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5.trans hd_2n))⟩
  exact ⟨hp7, hc_odd, hno3n, hno5n, h4a, hno35_fac⟩

/-- Mersenne bottom `p = 3` (`c = 2`, `n.factorization 3 = 1`, `2 ≤ a`, `9 ∤ 2 ^ a + 1`, and `3`-budget conservation when `Odd a`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) →
    3 ∈ n.primeFactors → n.factorization 3 = 1 →
    2 ≤ a → 2 ^ a + 1 ∣ n → ¬ 9 ∣ 2 ^ a + 1 →
    (Odd a → ¬ 3 ∣ a ∧ ∀ q ∈ n.primeFactors, q ≠ 2 → ¬ 3 ∣ 1 + q ^ n.factorization q) →
    a ≤ A₁

/-- Higher Mersenne bottom `7 ≤ p = 2 ^ c - 1` (`3 ≤ c`, `Odd c`, `c ≤ a`, `4 ∣ a`, `3 ∤ n`, `5 ∤ n`, and `{3, 5}`-free unitary factors). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) →
    p ∈ n.primeFactors → 7 ≤ p →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
    n.factorization p = 1 → p + 1 = 2 ^ c →
    3 ≤ c → Odd c → c ≤ a → 4 ∣ a → ¬ 3 ∣ n → ¬ 5 ∣ n →
    (∀ q ∈ n.primeFactors, ¬ 3 ∣ 1 + q ^ n.factorization q ∧ ¬ 5 ∣ 1 + q ^ n.factorization q) →
    a ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H2 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, fun n p c hn hsq hp hp2 hmin hvp hpc => ?_⟩
  obtain ⟨hc2, hca, hseed⟩ := c_bounds_and_seed hn hsq hp hp2 hmin hvp hpc
  by_cases hc_eq2 : c = 2
  · subst c
    have hp3 : p = 3 := by omega
    subst p
    obtain ⟨hno9, hodd_law⟩ := bottom_three_laws hn hvp hca hseed
    exact (hA₁ n hn hsq hp hvp hca hseed hno9 hodd_law).trans (le_max_left _ _)
  · have hc3 : 3 ≤ c := by omega
    obtain ⟨hp7, hc_odd, hno3n, hno5n, h4a, hno35⟩ :=
      higher_mersenne_laws hn hp hmin hpc hc3 hseed
    exact (hA₂ n p c hn hsq hp hp7 hmin hvp hpc hc3 hc_odd hca h4a hno3n hno5n hno35).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2
