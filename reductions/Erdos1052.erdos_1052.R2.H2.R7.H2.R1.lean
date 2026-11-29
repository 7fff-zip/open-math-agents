import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
# Reduction Erdos1052.erdos_1052.R2.H2.R7.H2.R1

Step `H2` of `Erdos1052.erdos_1052.R2.H2.R7` asks for finiteness of the binary exponents
`a ≥ 5` admitting a squarefree odd completion `S` at every two-prime powerful core
`c = 19^k * 181^h` (`2 ≤ k`, `2 ≤ h`, `¬(k = 2 ∧ h = 2)`). We unconditionally eliminate:

1. **Every odd `181`-exponent `Odd h` (`= ∅` for all `k ≥ 2` and all `a ≥ 1`)**:
   `182 = 2 * 7 * 13 ∣ 1 + 181^h` forces both `7 ∈ S` and `13 ∈ S`, while `7 ∣ 13 + 1 = 14`
   yields `7^2 ∣ (1 + 181^h) * ∏_{p ∈ S} (p + 1)` against `v_7(RHS) = 1`.
2. **Every odd `19`-exponent `Odd k` (`= ∅` for all `h ≥ 2` and all `a ≥ 1`)**:
   `20 = 4 * 5 ∣ 1 + 19^k` forces `5 ∈ S` and hence `3 ∈ S` (`3 ∣ 5 + 1`). This collides
   with `3 ∣ 2^a + 1` when `Odd a`, with `5 ∣ 2^a + 1` when `a % 4 = 2`, and with a prime
   divisor `p ≡ 2 (mod 3)` of `2^a + 1` (`p ≠ 5` since `16^m + 1 ≡ 2 (mod 5)`) when `4 ∣ a`.
3. **Every odd binary exponent `Odd a` and every doubly-even binary exponent `4 ∣ a` with
   `15 ≤ a` across all `k ≥ 2, h ≥ 2`**:
   discarding at most one seed prime `I ⊆ S` (`∏_{p ∈ I} (1 + 1/p) ≤ 102/101`, `101 ≤ p` via
   `16`-periodicity modulo primes `p < 101` with `p % 3 = 2`), every residual prime `q ∈ R`
   satisfies `q % 3 = 1` and `62 ≤ q`. Splitting canonical roots of `R` into pure Mersenne
   roots (`T_pure`), `X`-charged roots (`X = S ∩ {7, 13, 31, 37, 61}`), and `{2, 19, 181}`-smooth
   roots (`q + 1 = 2^e * 19^i * 181^j ≥ 152`, bounded uniformly in `(k, h)` by a triple
   geometric series after excluding `{38, 76, 304, 362, 724}`), all `32` masks on `X` fall
   strictly below deficiency `2`.

This reduces the entire two-parameter family to `Even k`, `Even h`, `a % 4 = 2`, `18 ≤ a`,
split cleanly into:
- `H1`: `k = 2`, `Even h`, `4 ≤ h`, `a % 4 = 2`, `18 ≤ a` (where `1 + 19^2 = 2 * 181` cancels one `181`);
- `H2`: `Even k`, `4 ≤ k`, `Even h`, `2 ≤ h`, `a % 4 = 2`, `18 ≤ a`.

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Builds on @ubuwaits, @jakubkrcmar,
and @adammcarter's core-reflection and Mersenne-tail machinery in `Erdos1052.erdos_1052.R2.H2.R7`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

-- Section 1. Core evaluation and divisor-multiplicity lemmas for c = 19^k * 181^h.

private theorem core_sum_eq_gen {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) :
    (∏ q ∈ (19 ^ k * 181 ^ h : ℕ).primeFactors,
      (1 + q ^ (19 ^ k * 181 ^ h : ℕ).factorization q)) = (1 + 19 ^ k) * (1 + 181 ^ h) := by
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have hk0 : k ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have h19 : (19 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have h181 : (181 : ℕ) ^ h ≠ 0 := pow_ne_zero h (by decide)
  have hs : (19 ^ k * 181 ^ h : ℕ).primeFactors = ({19, 181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h19 h181, Nat.primeFactors_prime_pow hk0 p19,
      Nat.primeFactors_prime_pow hh0 p181, Finset.singleton_union]
  have hf : (19 ^ k * 181 ^ h : ℕ).factorization =
      Finsupp.single 19 k + Finsupp.single 181 h := by
    rw [Nat.factorization_mul h19 h181, p19.factorization_pow, p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19 : ℕ) ≠ 181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19 : ℕ) ≠ 181), if_neg (by decide : (181 : ℕ) ≠ 19), add_zero, zero_add]

private theorem core_support_gen {k h : ℕ} (p : ℕ) (hp : p.Prime)
    (hd : p ∣ 19 ^ k * 181 ^ h) : p ∈ ({19, 181} : Finset ℕ) := by
  rcases hp.dvd_mul.mp hd with hh1 | hh2
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hh1)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hh2))))

private theorem balance_of_test_gen {k h a : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (19 ^ k * 181 ^ h))
    (E : (∏ q ∈ (2 ^ a * (19 ^ k * 181 ^ h)).primeFactors,
        (1 + q ^ (2 ^ a * (19 ^ k * 181 ^ h)).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) ∧
    (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) := by
  have hc_odd : Odd (19 ^ k * 181 ^ h) :=
    ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have hc0 : 19 ^ k * 181 ^ h ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero h (by decide))
  have h2 : 2 ∣ 2 ^ a * (19 ^ k * 181 ^ h) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hS =>
    ⟨(hp p hS).1, fun he => (hp p hS).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ 19 ^ k * 181 ^ h := by
      rcases Finset.mem_insert.mp hx with rfl | hhx
      · exact (dvd_pow_self 19 (by omega : k ≠ 0)).mul_right _
      · rw [Finset.mem_singleton.mp hhx]
        exact (dvd_pow_self 181 (by omega : h ≠ 0)).mul_left _
    exact (hp p hm).2 (hd.mul_left _)
  rw [Core19181.sigma_power_two_times ha hc_odd hc0, core_sum_eq_gen hk hh] at E
  have eprod : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (p + 1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p) := E
    _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem facts_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left (2 ^ m + 1)
    rwa [← mul_assoc] at h

-- Section 2. Unconditional elimination of Odd h and Odd k.

private theorem odd_h_excluded {k h a : ℕ} {S : Finset ℕ}
    (hodd_h : Odd h)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) : False := by
  obtain ⟨_, _, _, _, _, cseed, cfree⟩ := facts_gen hp (@core_support_gen k h) E
  have h182 : 182 ∣ 1 + 181 ^ h := by
    have hd := Odd.nat_add_dvd_pow_add_pow 181 1 (n := h) hodd_h
    simpa [Nat.add_comm] using hd
  have h7K : 7 ∣ (1 + 19 ^ k) * (1 + 181 ^ h) :=
    ((by decide : 7 ∣ 182).trans h182).mul_left _
  have h13K : 13 ∣ (1 + 19 ^ k) * (1 + 181 ^ h) :=
    ((by decide : 13 ∣ 182).trans h182).mul_left _
  have h13S : 13 ∈ S := cseed 13 (by decide) (by decide) (by decide) h13K
  exact cfree 7 (by decide) (by decide) (by decide) h7K 13 h13S (by decide)

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨m, hm⟩ := hqd
      have hm2 : m % 3 = 2 := by
        have : (N.minFac * m) % 3 = 2 := by rw [← hm]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hmlt : m < N := by
        have := hq.two_le
        have hm0 : 0 < m := by omega
        calc m < N.minFac * m := by nlinarith
          _ = N := hm.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih m hmlt hm2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hm.symm), hp2⟩

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
  decide

private theorem odd_k_excluded {k h a : ℕ} {S : Finset ℕ}
    (ha0 : 0 < a) (hodd_k : Odd k)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p)) : False := by
  obtain ⟨_, seed2, uniq, noShift2, _, cseed, _⟩ := facts_gen hp (@core_support_gen k h) E
  have h20 : 20 ∣ 1 + 19 ^ k := by
    have hd := Odd.nat_add_dvd_pow_add_pow 19 1 (n := k) hodd_k
    simpa [Nat.add_comm] using hd
  have h5K : 5 ∣ (1 + 19 ^ k) * (1 + 181 ^ h) :=
    ((by decide : 5 ∣ 20).trans h20).mul_right _
  have h5S : 5 ∈ S := cseed 5 (by decide) (by decide) (by decide) h5K
  rcases Nat.even_or_odd a with hev | hodd_a
  · by_cases hm4 : a % 4 = 2
    · have h5a : 5 ∣ 2 ^ a + 1 := seed_five hm4
      apply S_sq hp (@core_support_gen k h) E (c := 5) (by decide) (by decide) (by decide)
      exact (mul_dvd_mul h5a h5K).mul_right _
    · have h4a : 4 ∣ a := by obtain ⟨r, hr⟩ := hev; omega
      have hm3 : (2 ^ a + 1) % 3 = 2 := by
        obtain ⟨m, rfl⟩ := h4a
        rw [show 4 * m = 2 * (2 * m) by ring, pow_mul, Nat.add_mod, Nat.pow_mod]
        norm_num
      obtain ⟨p, hpr, hpd, hpres⟩ := exists_prime_mod3 _ hm3
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0.ne'
        omega
      have hpout : p ∉ ({19, 181} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) <;> norm_num at hpres
      have hpS : p ∈ S := seed2 p hpr hp2 hpout hpd
      have hp5 : p ≠ 5 := by
        rintro rfl
        obtain ⟨m, rfl⟩ := h4a
        have hm5 : (2 ^ (4 * m) + 1) % 5 = 2 := by
          rw [pow_mul, Nat.add_mod, Nat.pow_mod]
          norm_num
        omega
      exact hp5 (uniq 3 (by decide) (by decide) (by decide) p hpS 5 h5S (by omega) (by decide))
  · have h3a : 3 ∣ 2 ^ a + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) hodd_a
    exact noShift2 3 (by decide) (by decide) (by decide) h3a 5 h5S (by decide)

-- Section 3. Uniform 32-mask exclusion of Odd a and 4 ∣ a for all k ≥ 2, h ≥ 2, a ≥ 15.

private theorem balance_ratio_gen {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * (∏ p ∈ S, p)) :
    (1 + 1 / (2 : ℚ) ^ a) * ((U : ℚ) / c) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = 2 := by
  have h : ((2 : ℚ) ^ a + 1) * (U : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 * ((2 : ℚ) ^ a * (c : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hp : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hpS => by exact_mod_cast hpos p hpS
  have hq : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ S, (1 + (p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hpS => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hpS).ne'
    field_simp [hn]
    ring
  rw [hq]
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha : (2 : ℚ) ^ a ≠ 0 := by positivity
  field_simp [hp.ne', hn, ha]
  linear_combination h

private theorem core_ratio_le {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) :
    ((((1 + 19 ^ k) * (1 + 181 ^ h) : ℕ) : ℚ) / ((19 ^ k * 181 ^ h : ℕ) : ℚ)) ≤
      (362 / 361 : ℚ) * (32762 / 32761 : ℚ) := by
  have h19pos : (0 : ℚ) < (19 : ℚ) ^ k := by positivity
  have h181pos : (0 : ℚ) < (181 : ℚ) ^ h := by positivity
  have h19ge : (361 : ℚ) ≤ (19 : ℚ) ^ k :=
    (by norm_num : (361 : ℚ) = (19 : ℚ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hk)
  have h181ge : (32761 : ℚ) ≤ (181 : ℚ) ^ h :=
    (by norm_num : (32761 : ℚ) = (181 : ℚ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hh)
  have h19le : (1 + (19 : ℚ) ^ k) / (19 : ℚ) ^ k ≤ 362 / 361 := by
    have eq1 : (1 + (19 : ℚ) ^ k) / (19 : ℚ) ^ k = 1 + 1 / (19 : ℚ) ^ k := by field_simp; ring
    have inv1 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 361) h19ge
    linarith
  have h181le : (1 + (181 : ℚ) ^ h) / (181 : ℚ) ^ h ≤ 32762 / 32761 := by
    have eq2 : (1 + (181 : ℚ) ^ h) / (181 : ℚ) ^ h = 1 + 1 / (181 : ℚ) ^ h := by field_simp; ring
    have inv2 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 32761) h181ge
    linarith
  push_cast
  rw [← div_mul_div_comm]
  exact mul_le_mul h19le h181le (by positivity) (by norm_num)

private def powMod16 (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | k + 1 => (16 * powMod16 p k) % p

private theorem powMod16_zmod (p : ℕ) : ∀ k : ℕ, ((powMod16 p k : ℕ) : ZMod p) = (16 : ZMod p) ^ k
  | 0 => by simp [powMod16]
  | k + 1 => by
    have ih := powMod16_zmod p k
    dsimp [powMod16]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ih, pow_succ, mul_comm]

private theorem small_periods : ∀ p : Fin 101, p.val.Prime → p.val % 3 = 2 → p.val ≠ 2 →
    p.val ≠ 17 → ∃ i : Fin 50, Odd i.val ∧ powMod16 p.val i.val = 1 := by decide +kernel

private theorem seed_large {a p : ℕ} (ha : 4 ∣ a) (hp : p.Prime) (hr : p % 3 = 2)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hd : p ∣ 2 ^ a + 1) : 101 ≤ p := by
  by_contra! hlt
  obtain ⟨i, hi, hper⟩ := small_periods ⟨p, hlt⟩ hp hr hp2 hp17
  rcases ha with ⟨m, rfl⟩
  rw [pow_mul] at hd
  change p ∣ 16 ^ m + 1 at hd
  have hneg := (ZMod.natCast_eq_zero_iff (16 ^ m + 1) p).mpr hd
  push_cast at hneg
  have hpow : (16 : ZMod p) ^ m = -1 := eq_neg_of_add_eq_zero_left hneg
  have hper' : (16 : ZMod p) ^ i.val = 1 := by
    have h := (powMod16_zmod p i.val).symm
    rw [hper] at h
    simpa using h
  have heq : (1 : ZMod p) = -1 := calc
    _ = ((16 : ZMod p) ^ i.val) ^ m := by rw [hper', one_pow]
    _ = ((16 : ZMod p) ^ m) ^ i.val := by rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val m]
    _ = -1 := by rw [hpow, hi.neg_one_pow]
  have hzero : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination heq
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))

private theorem remove_seed_gen {k h a : ℕ} {S : Finset ℕ}
    (ha0 : 0 < a) (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p))
    (ha : Odd a ∨ 4 ∣ a) :
    ∃ I : Finset ℕ, I ⊆ S ∧ 3 ∈ S ∧ (∏ p ∈ I, (1 + 1 / (p : ℚ))) ≤ 102 / 101 ∧
      (∀ p ∈ I, ∀ q ∈ S, ¬ p ∣ q + 1) ∧ (∀ q ∈ S, q ∉ I → ¬ 3 ∣ q + 1) := by
  obtain ⟨shift, seed, uniq, ex, square, _, _⟩ := facts_gen hp (@core_support_gen k h) E
  rcases ha with ho | hf
  · have h3 : 3 ∣ 2 ^ a + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n := a) ho
    refine ⟨∅, Finset.empty_subset _, seed 3 (by decide) (by decide) (by decide) h3,
      by norm_num, by simp, ?_⟩
    exact fun q hq _ => ex 3 (by decide) (by decide) (by decide) h3 q hq
  · have even : 2 ∣ a := (by decide : 2 ∣ 4).trans hf
    have hm : (2 ^ a + 1) % 3 = 2 := by
      obtain ⟨m, rfl⟩ := even
      rw [pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    obtain ⟨p, hpr, hd, hres⟩ := exists_prime_mod3 _ hm
    have hnp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0.ne'
      omega
    have hout : p ∉ ({19, 181} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl) <;> norm_num at hres
    have hmem := seed p hpr hnp2 hout hd
    have h17 : p ≠ 17 := by
      rintro rfl
      exact square 3 (by decide) (by decide) (by decide) 17 hmem (by decide)
    have h101 := seed_large hf hpr hres hnp2 h17 hd
    have h3 : 3 ∣ p + 1 := by omega
    refine ⟨{p}, Finset.singleton_subset_iff.mpr hmem,
      shift 3 (by decide) (by decide) (by decide) p hmem h3, ?_, ?_, ?_⟩
    · have hx : (101 : ℚ) ≤ p := by exact_mod_cast h101
      have hz := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 101) hx
      simp only [Finset.prod_singleton]
      linarith
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact ex p hpr hnp2 hout hd
    · intro q hq hn hq3
      exact hn (Finset.mem_singleton.mpr
        (uniq 3 (by decide) (by decide) (by decide) q hq p hmem hq3 h3))

private theorem pure_sum_gen (T : Finset ℕ) (hmin : ∀ q ∈ T, 62 ≤ q)
    (hp : ∀ q ∈ T, q.Prime) (hform : ∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) :
    (∑ q ∈ T, 2 / ((q : ℚ) - 1)) ≤ 2 / 126 + 2 / 8190 + 4 / 32766 := by
  have h := Core19181MersenneTail.mersenne_interval_tail T ({127, 8191} : Finset ℕ)
    (N := 62) (H := 16383) (j := 14)
    (by decide) (by decide) hmin hform (by decide) (by
      intro q hq hlo hhi
      obtain ⟨b, hb⟩ := hform q hq
      have h6 : 6 ≤ b := by
        by_contra! hlt6
        have hpow : (2 : ℕ) ^ b ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 5)
        omega
      have h14 : b ≤ 14 := by
        by_contra! hgt14
        have hpow : 32768 ≤ (2 : ℕ) ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hgt14
        omega
      have hqpr := hp q hq
      have heq : q = 2 ^ b - 1 := by omega
      rw [heq] at hqpr ⊢
      interval_cases b <;> norm_num at hqpr <;> decide)
  rw [Finset.sum_pair (by decide : (127 : ℕ) ≠ 8191)] at h
  convert h using 1
  norm_num

private def floorX (d : ℕ) : ℕ :=
  if d = 7 then 97 else if d = 13 then 103 else if d = 31 then 247 else if d = 37 then 73 else 487

private theorem donorX_data : ∀ d ∈ ({7, 13, 31, 37, 61} : Finset ℕ),
    d.Prime ∧ 1 < floorX d ∧ floorX d ≤ 487 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> dsimp [floorX] <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem screenX : ∀ q : Fin 487, 62 ≤ q.val → q.val % 3 = 1 → q.val.Prime →
    ∀ d ∈ ({7, 13, 31, 37, 61} : Finset ℕ), d ∣ q.val + 1 → floorX d ≤ q.val := by
  intro u hlo hmod hp d hd hdiv
  let q := u.val
  change 62 ≤ q at hlo
  change q % 3 = 1 at hmod
  change Nat.Prime q at hp
  change d ∣ q + 1 at hdiv
  have hodd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h121 : q ≠ 121 := fun h => (by norm_num : ¬ Nat.Prime 121) (h ▸ hp)
  have h361 : q ≠ 361 := fun h => (by norm_num : ¬ Nat.Prime 361) (h ▸ hp)
  obtain ⟨m, hm⟩ := hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    dsimp [floorX] <;> change _ ≤ q <;> omega

private theorem min_donorX {q d : ℕ} (hq : 62 ≤ q) (hr : q % 3 = 1) (hp : q.Prime)
    (hd : d ∈ ({7, 13, 31, 37, 61} : Finset ℕ)) (div : d ∣ q + 1) : floorX d ≤ q := by
  by_cases h : q < 487
  · exact screenX ⟨q, h⟩ hq hr hp d hd div
  · exact (donorX_data d hd).2.2.trans (by omega)

-- Geometric series bound for {2, 19, 181}-smooth successors.

private theorem geom_range_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, r ^ i) ≤ 1 / (1 - r) := by
  have hden : 0 < 1 - r := by linarith
  have hmul : (∑ i ∈ Finset.range N, r ^ i) * (1 - r) ≤ 1 := by
    have heq : (∑ i ∈ Finset.range N, r ^ i) * (r - 1) = r ^ N - 1 := geom_sum_mul r N
    have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
    nlinarith
  exact (le_div_iff₀ hden).mpr hmul

private theorem geom_ico_half_le (N : ℕ) :
    (∑ e ∈ Finset.Ico 1 N, (1 / 2 : ℚ) ^ e) ≤ 1 := by
  by_cases hN_le : N ≤ 1
  · have hemp : Finset.Ico 1 N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hN : 1 < N := by omega
    have hbij : (∑ e ∈ Finset.Ico 1 N, (1 / 2 : ℚ) ^ e) =
        (1 / 2 : ℚ) * ∑ i ∈ Finset.range (N - 1), (1 / 2 : ℚ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_Ico] at he
        rw [Finset.mem_range]
        omega
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_Ico] at he₁ he₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro e he
        rw [Finset.mem_Ico] at he
        conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
    rw [hbij]
    have hg := geom_range_le (r := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (N - 1)
    linarith

private theorem eq_pow_2_19_181 {n : ℕ} (hn : n ≠ 0)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ({2, 19, 181} : Finset ℕ)) :
    n = 2 ^ n.factorization 2 * 19 ^ n.factorization 19 * 181 ^ n.factorization 181 := by
  have hsub : n.factorization.support ⊆ ({2, 19, 181} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hsupp p hp.1 hp.2.1
  have hprod := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset n.factorization hsub (fun p k => p ^ k)
    (fun p _ => pow_zero p)] at hprod
  rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({19, 181} : Finset ℕ)),
      Finset.prod_pair (by decide : (19 : ℕ) ≠ 181), ← mul_assoc] at hprod
  exact hprod.symm

private def fiveBad : Finset (ℕ × (ℕ × ℕ)) :=
  {(1, (1, 0)), (2, (1, 0)), (4, (1, 0)), (1, (0, 1)), (2, (0, 1))}

private def gTerm (t : ℕ × (ℕ × ℕ)) : ℚ :=
  (1 / 2 : ℚ) ^ t.1 * ((1 / 19 : ℚ) ^ t.2.1 * (1 / 181 : ℚ) ^ t.2.2)

private theorem sum_fiveBad :
    (∑ t ∈ fiveBad, gTerm t) = 1 / 38 + 1 / 76 + 1 / 304 + 1 / 362 + 1 / 724 := by
  dsimp [fiveBad, gTerm]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

private theorem smooth_roots_mass_bound (M_core : Finset ℕ)
    (hmin : ∀ q ∈ M_core, 62 ≤ q)
    (hprime : ∀ q ∈ M_core, q.Prime ∧ q ≠ 2)
    (hodd_ne : ∀ q ∈ M_core, ordCompl[2] (q + 1) ≠ 1)
    (hsupp : ∀ q ∈ M_core, ∀ p : ℕ, p.Prime → p ∣ q + 1 → p ∈ ({2, 19, 181} : Finset ℕ)) :
    (∑ q ∈ M_core, 2 / ((q : ℚ) - 1)) ≤ 323417 / 10995750 := by
  let N : ℕ := max 5 (M_core.sup (fun q => q + 1) + 1)
  have hN5 : 5 ≤ N := le_max_left 5 _
  let IJ0 : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
  let IJ : Finset (ℕ × ℕ) := IJ0.filter (fun ij => ij.1 + ij.2 ≠ 0)
  let Box1 : Finset (ℕ × (ℕ × ℕ)) := Finset.Ico 1 N ×ˢ IJ
  let Box : Finset (ℕ × (ℕ × ℕ)) := Box1 \ fiveBad
  let triple (q : ℕ) : ℕ × (ℕ × ℕ) :=
    ((q + 1).factorization 2, ((q + 1).factorization 19, (q + 1).factorization 181))
  have hfac_eq (q : ℕ) (hq : q ∈ M_core) :
      q + 1 = 2 ^ (triple q).1 * 19 ^ (triple q).2.1 * 181 ^ (triple q).2.2 :=
    eq_pow_2_19_181 (by omega) (hsupp q hq)
  have hfac_lt {n p : ℕ} (hn : n ≠ 0) (hp : 2 ≤ p) (hlt : n < N) : n.factorization p < N := by
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hle2 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp _
    have hlt2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  have hmemBox1 (q : ℕ) (hq : q ∈ M_core) : triple q ∈ Box1 := by
    have hqp1_lt : q + 1 < N := by
      have hsup : q + 1 ≤ M_core.sup (fun x => x + 1) := Finset.le_sup (f := fun x => x + 1) hq
      dsimp [N]; omega
    have hodd_q := (hprime q hq).1.eq_two_or_odd.resolve_left (hprime q hq).2
    have he1 : 1 ≤ (q + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
    have hij_ne : (q + 1).factorization 19 + (q + 1).factorization 181 ≠ 0 := by
      intro hzero
      have hi0 : (q + 1).factorization 19 = 0 := by omega
      have hj0 : (q + 1).factorization 181 = 0 := by omega
      have heq := hfac_eq q hq
      dsimp [triple] at heq
      rw [hi0, hj0, pow_zero, pow_zero, mul_one, mul_one] at heq
      have hcompl : ordCompl[2] (q + 1) = 1 := by
        rw [heq, Nat.ordCompl_self_pow Nat.prime_two]
      exact hodd_ne q hq hcompl
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨he1, hfac_lt (by omega) (by decide) hqp1_lt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hfac_lt (by omega) (by decide) hqp1_lt),
         Finset.mem_range.mpr (hfac_lt (by omega) (by decide) hqp1_lt)⟩, hij_ne⟩⟩
  have hnotBad (q : ℕ) (hq : q ∈ M_core) : triple q ∉ fiveBad := by
    intro hbad
    have heq := hfac_eq q hq
    have hge := hmin q hq
    have hpr := (hprime q hq).1
    dsimp [fiveBad] at hbad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with hb | hb | hb | hb | hb <;> rw [hb] at heq <;> norm_num at heq
    · omega
    · exact (by norm_num : ¬ Nat.Prime 75) ((by omega : q = 75) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 303) ((by omega : q = 303) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 361) ((by omega : q = 361) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 723) ((by omega : q = 723) ▸ hpr)
  have hmemBox (q : ℕ) (hq : q ∈ M_core) : triple q ∈ Box :=
    Finset.mem_sdiff.mpr ⟨hmemBox1 q hq, hnotBad q hq⟩
  have h151 (q : ℕ) (hq : q ∈ M_core) : 151 ≤ q := by
    by_contra! hlt
    have heq := hfac_eq q hq
    have hb1 := hmemBox1 q hq
    obtain ⟨heIco, hijF⟩ := Finset.mem_product.mp hb1
    have he1 : 1 ≤ (triple q).1 := (Finset.mem_Ico.mp heIco).1
    have hij_ne : (triple q).2.1 + (triple q).2.2 ≠ 0 := (Finset.mem_filter.mp hijF).2
    have hj0 : (triple q).2.2 = 0 := by
      by_contra hjne
      have h181le : 181 ≤ 181 ^ (triple q).2.2 :=
        (by norm_num : 181 = 181 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2le : 2 ≤ 2 ^ (triple q).1 :=
        (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) he1)
      have h19pos : 1 ≤ 19 ^ (triple q).2.1 := Nat.one_le_pow _ 19 (by decide)
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul h2le h19pos) h181le]
    have hi1 : (triple q).2.1 = 1 := by
      have hipos : 1 ≤ (triple q).2.1 := by omega
      by_contra hine
      have h361le : 361 ≤ 19 ^ (triple q).2.1 :=
        (by norm_num : 361 = 19 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2le : 2 ≤ 2 ^ (triple q).1 :=
        (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) he1)
      have h181pos : 1 ≤ 181 ^ (triple q).2.2 := Nat.one_le_pow _ 181 (by decide)
      nlinarith [Nat.mul_le_mul (Nat.mul_le_mul h2le h361le) h181pos]
    have he_lt3 : (triple q).1 < 3 := by
      by_contra hge3
      have h8le : 8 ≤ 2 ^ (triple q).1 :=
        (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi1, hj0] at heq
      norm_num at heq
      omega
    have he12 : (triple q).1 = 1 ∨ (triple q).1 = 2 := by omega
    apply hnotBad q hq
    dsimp [fiveBad]
    rcases he12 with hev | hev
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hev (Prod.ext hi1 hj0)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inl (Prod.ext hev (Prod.ext hi1 hj0)))))
  have hterm_le (q : ℕ) (hq : q ∈ M_core) :
      2 / ((q : ℚ) - 1) ≤ (152 / 75 : ℚ) * gTerm (triple q) := by
    have hq151 : (151 : ℚ) ≤ q := by exact_mod_cast h151 q hq
    have hqp1 : ((q : ℚ) + 1) * gTerm (triple q) = 1 := by
      have heqQ : (q : ℚ) + 1 =
          (2 : ℚ) ^ (triple q).1 * (19 : ℚ) ^ (triple q).2.1 * (181 : ℚ) ^ (triple q).2.2 := by
        exact_mod_cast hfac_eq q hq
      rw [heqQ]
      dsimp [gTerm]
      rw [one_div_pow, one_div_pow, one_div_pow]
      field_simp
    have hg_eq : gTerm (triple q) = 1 / ((q : ℚ) + 1) := by
      apply eq_one_div_of_mul_eq_one_right
      linarith [hqp1]
    rw [hg_eq, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hinj : Set.InjOn triple M_core := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hfac_eq q₁ hq₁
    have h2 := hfac_eq q₂ hq₂
    rw [heq] at h1
    omega
  have hsum_img : (∑ q ∈ M_core, gTerm (triple q)) ≤ ∑ t ∈ Box, gTerm t := by
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => by dsimp [gTerm]; positivity)
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact hmemBox q hq
  have hfiveSub : fiveBad ⊆ Box1 := by
    intro t ht
    dsimp [fiveBad] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    { refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by decide⟩⟩
      · exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact Finset.mem_range.mpr (by dsimp only; omega)
      · exact Finset.mem_range.mpr (by dsimp only; omega) }
  have hIJ_le : (∑ ij ∈ IJ, (1 / 19 : ℚ) ^ ij.1 * (1 / 181 : ℚ) ^ ij.2) ≤ 199 / 3240 := by
    have h0mem : ((0, 0) : ℕ × ℕ) ∈ IJ0 :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hIJ_eq : IJ = IJ0.erase (0, 0) := by
      ext ⟨i, j⟩
      simp only [IJ, Finset.mem_filter, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, hne⟩
        exact ⟨by omega, hmem⟩
      · rintro ⟨hne, hmem⟩
        exact ⟨hmem, by omega⟩
    rw [hIJ_eq]
    have hadd := Finset.add_sum_erase IJ0 (fun ij : ℕ × ℕ => (1 / 19 : ℚ) ^ ij.1 * (1 / 181 : ℚ) ^ ij.2) h0mem
    dsimp only at hadd
    have hprod_sum : (∑ ij ∈ IJ0, (1 / 19 : ℚ) ^ ij.1 * (1 / 181 : ℚ) ^ ij.2) =
        (∑ i ∈ Finset.range N, (1 / 19 : ℚ) ^ i) * (∑ j ∈ Finset.range N, (1 / 181 : ℚ) ^ j) := by
      dsimp [IJ0]
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hg19 := geom_range_le (r := (1 / 19 : ℚ)) (by norm_num) (by norm_num) N
    have hg181 := geom_range_le (r := (1 / 181 : ℚ)) (by norm_num) (by norm_num) N
    have hmul_le : (∑ i ∈ Finset.range N, (1 / 19 : ℚ) ^ i) *
        (∑ j ∈ Finset.range N, (1 / 181 : ℚ) ^ j) ≤ (1 / (1 - 1 / 19 : ℚ)) * (1 / (1 - 1 / 181 : ℚ)) :=
      mul_le_mul hg19 hg181 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    have h0val : (1 / 19 : ℚ) ^ (0 : ℕ) * (1 / 181 : ℚ) ^ (0 : ℕ) = 1 := by norm_num
    linarith [hadd, hprod_sum, hmul_le, h0val]
  have hBox1_le : (∑ t ∈ Box1, gTerm t) ≤ 199 / 3240 := by
    have hprod : (∑ t ∈ Box1, gTerm t) =
        (∑ e ∈ Finset.Ico 1 N, (1 / 2 : ℚ) ^ e) *
        (∑ ij ∈ IJ, (1 / 19 : ℚ) ^ ij.1 * (1 / 181 : ℚ) ^ ij.2) := by
      dsimp [Box1, gTerm]
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod]
    have he_le := geom_ico_half_le N
    have hij_nonneg : 0 ≤ ∑ ij ∈ IJ, (1 / 19 : ℚ) ^ ij.1 * (1 / 181 : ℚ) ^ ij.2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [mul_le_mul he_le hIJ_le hij_nonneg (by norm_num)]
  have hBox_le : (∑ t ∈ Box, gTerm t) ≤
      199 / 3240 - (1 / 38 + 1 / 76 + 1 / 304 + 1 / 362 + 1 / 724) := by
    have hsdiff := Finset.sum_sdiff hfiveSub (f := gTerm)
    change (∑ t ∈ Box1 \ fiveBad, gTerm t) ≤ _
    linarith [hsdiff, hBox1_le, sum_fiveBad]
  calc
    (∑ q ∈ M_core, 2 / ((q : ℚ) - 1)) ≤ ∑ q ∈ M_core, (152 / 75 : ℚ) * gTerm (triple q) :=
      Finset.sum_le_sum hterm_le
    _ = (152 / 75 : ℚ) * ∑ q ∈ M_core, gTerm (triple q) := (Finset.mul_sum _ _ _).symm
    _ ≤ (152 / 75 : ℚ) * ∑ t ∈ Box, gTerm t :=
      mul_le_mul_of_nonneg_left hsum_img (by norm_num)
    _ ≤ 323417 / 10995750 := by linarith

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem masks_gen : ∀ X ∈ ({7, 13, 31, 37, 61} : Finset ℕ).powerset,
    let donorsX : Finset ℕ := X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q + 1)
    let cost : ℚ := 2 / 126 + 2 / 8190 + 4 / 32766 + 323417 / 10995750 +
      ∑ d ∈ donorsX, 2 / ((floorX d : ℚ) - 1)
    let weight : ℚ := (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)) *
      (102 / 101 : ℚ) * ∏ p ∈ ({3} : Finset ℕ) ∪ X, (1 + 1 / (p : ℚ))
    0 ≤ weight ∧ cost < 1 ∧ weight < 2 * (1 - cost) := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4000000 in
private theorem other_residues_excluded_gen {k h a : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (ha15 : 15 ≤ a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hout : ∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ))
    (E : (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p))
    (ha : Odd a ∨ 4 ∣ a) : False := by
  classical
  let base : Finset ℕ := ({3} : Finset ℕ)
  let small : Finset ℕ := ({7, 13, 31, 37, 61} : Finset ℕ)
  let roots (R : Finset ℕ) : Finset ℕ := R.filter (fun q => ∀ r ∈ R, ¬ r ∣ q + 1)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q + 1)
  let mass (q : ℕ) : ℚ := 2 / ((q : ℚ) - 1)
  let donorsX (X : Finset ℕ) : Finset ℕ := X.filter (fun p => ∀ q ∈ X, ¬ p ∣ q + 1)
  let totalCost (X : Finset ℕ) : ℚ :=
    2 / 126 + 2 / 8190 + 4 / 32766 + 323417 / 10995750 +
      ∑ d ∈ donorsX X, mass (floorX d)
  let abundance (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  let W (X : Finset ℕ) : ℚ :=
    (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)) *
      (102 / 101 : ℚ) * ∏ p ∈ base ∪ X, abundance p
  obtain ⟨shift, _, uniq, _, _, _, _⟩ := facts_gen hp (@core_support_gen k h) E
  obtain ⟨I, hI, h3, hIf, banI, ban3⟩ := remove_seed_gen (by omega : 0 < a) hp E ha
  have hbase : base ⊆ S := Finset.singleton_subset_iff.mpr h3
  let X := small ∩ S
  have hXs : X ⊆ small := Finset.inter_subset_left
  have hXS : X ⊆ S := Finset.inter_subset_right
  let F := (base ∪ X) ∪ I
  let R := S \ F
  have hF : F ⊆ S := Finset.union_subset (Finset.union_subset hbase hXS) hI
  have hRS : R ⊆ S := Finset.sdiff_subset
  have absent {p : ℕ} (hm : p ∈ R) : p ∉ F := (Finset.mem_sdiff.mp hm).2
  have hnon {p : ℕ} (hm : p ∈ R) : ¬ 3 ∣ p + 1 :=
    ban3 p (hRS hm) (fun hi => absent hm (Finset.mem_union_right _ hi))
  have hmod {p : ℕ} (hm : p ∈ R) : p % 3 = 1 := by
    have hn : ¬ 3 ∣ p := by
      intro hd
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (hRS hm)).1).mp hd
      apply absent hm
      rw [← eq]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 3))
    have := hnon hm
    omega
  have hmin {p : ℕ} (hm : p ∈ R) : 62 ≤ p := by
    by_contra! hlt
    have hc : p ∈ small ∨ p = 19 ∨ p = 43 :=
      (by decide +kernel : ∀ q : Fin 62, q.val.Prime → q.val % 3 = 1 →
        q.val ∈ ({7, 13, 31, 37, 61} : Finset ℕ) ∨ q.val = 19 ∨ q.val = 43)
        ⟨p, hlt⟩ (hp p (hRS hm)).1 (hmod hm)
    rcases hc with hhx | rfl | rfl
    · exact absent hm (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hhx, hRS hm⟩)))
    · exact hout 19 (hRS hm) (by decide)
    · have h11 := shift 11 (by decide) (by decide) (by decide) 43 (hRS hm) (by decide)
      have hnI : 11 ∉ I := fun hi => banI 11 hi 43 (hRS hm) (by decide)
      exact ban3 11 h11 hnI (by decide)
  have rootR {q : ℕ} (hq : q ∈ roots R) : q ∈ R := (Finset.mem_filter.mp hq).1
  let M := (roots R).filter (fun q => oddPart q ≠ 1)
  let T_pure := (roots R).filter (fun q => ¬ oddPart q ≠ 1)
  let M_X := M.filter (fun q => ∃ d ∈ donorsX X, d ∣ q + 1)
  let M_core := M.filter (fun q => ¬ ∃ d ∈ donorsX X, d ∣ q + 1)
  have hM : M ⊆ roots R := Finset.filter_subset _ _
  have hT : T_pure ⊆ roots R := Finset.filter_subset _ _
  have hMX : M_X ⊆ M := Finset.filter_subset _ _
  have hMcore : M_core ⊆ M := Finset.filter_subset _ _
  let pickX (q : ℕ) : ℕ := if hex : ∃ d ∈ donorsX X, d ∣ q + 1 then Classical.choose hex else 0
  have pickX_spec {q : ℕ} (hq : q ∈ M_X) : pickX q ∈ donorsX X ∧ pickX q ∣ q + 1 := by
    have hex := (Finset.mem_filter.mp hq).2
    simpa only [pickX, dif_pos hex] using Classical.choose_spec hex
  have donorX_sub : donorsX X ⊆ small := fun d hd => hXs (Finset.mem_filter.mp hd).1
  have hMX_bound : (∑ q ∈ M_X, mass q) ≤ ∑ d ∈ donorsX X, mass (floorX d) := by
    have hcb := Core19181Reflection.charge_bound M_X (donorsX X) pickX (fun _ => 1)
      (fun d => mass (floorX d))
      (fun q hq => (pickX_spec hq).1)
      (fun d hd => by
        apply Finset.card_le_one.mpr
        intro q₁ hq₁ q₂ hq₂
        obtain ⟨hq₁M, hd₁⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂M, hd₂⟩ := Finset.mem_filter.mp hq₂
        have hdq₁ : d ∣ q₁ + 1 := hd₁ ▸ (pickX_spec hq₁M).2
        have hdq₂ : d ∣ q₂ + 1 := hd₂ ▸ (pickX_spec hq₂M).2
        have hdS : d ∈ S := hXS (Finset.mem_filter.mp hd).1
        exact uniq d (hp d hdS).1 (hp d hdS).2 (hout d hdS)
          q₁ (hRS (rootR (hM (hMX hq₁M)))) q₂ (hRS (rootR (hM (hMX hq₂M)))) hdq₁ hdq₂)
      (fun d hd => by
        have h1 : (1 : ℚ) < floorX d := by exact_mod_cast (donorX_data d (donorX_sub hd)).2.1
        dsimp [mass]; exact div_nonneg (by norm_num) (by linarith))
      (fun q hq => by
        have hr := rootR (hM (hMX hq))
        have hfl := min_donorX (hmin hr) (hmod hr) (hp q (hRS hr)).1
          (donorX_sub (pickX_spec hq).1) (pickX_spec hq).2
        have h1 : (1 : ℚ) < floorX (pickX q) := by
          exact_mod_cast (donorX_data _ (donorX_sub (pickX_spec hq).1)).2.1
        have hcast : (floorX (pickX q) : ℚ) ≤ q := by exact_mod_cast hfl
        dsimp [mass]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
    simpa only [Nat.cast_one, one_mul] using hcb
  have hMcore_bound : (∑ q ∈ M_core, mass q) ≤ 323417 / 10995750 := by
    apply smooth_roots_mass_bound M_core
      (fun q hq => hmin (rootR (hM (hMcore hq))))
      (fun q hq => hp q (hRS (rootR (hM (hMcore hq)))))
      (fun q hq => (Finset.mem_filter.mp (hMcore hq)).2)
    intro q hq p hpr hpd
    by_cases hp2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl hp2)
    by_cases hp19_181 : p ∈ ({19, 181} : Finset ℕ)
    · exact Finset.mem_insert_of_mem hp19_181
    have hqR := rootR (hM (hMcore hq))
    have hpS : p ∈ S := shift p hpr hp2 hp19_181 q (hRS hqR) hpd
    have hpF : p ∈ F := by
      by_contra hnF
      exact (Finset.mem_filter.mp (hM (hMcore hq))).2 p (Finset.mem_sdiff.mpr ⟨hpS, hnF⟩) hpd
    rcases Finset.mem_union.mp hpF with hbx | hpI
    · rcases Finset.mem_union.mp hbx with hpB | hpX
      · rw [Finset.mem_singleton.mp hpB] at hpd
        exact (hnon hqR hpd).elim
      · exfalso
        apply (Finset.mem_filter.mp hq).2
        refine ⟨p, Finset.mem_filter.mpr ⟨hpX, ?_⟩, hpd⟩
        intro r hr hdr
        have eq := uniq p hpr hp2 hp19_181 q (hRS hqR) r (hXS hr) hpd hdr
        apply absent hqR
        rw [eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    · exact (banI p hpI q (hRS hqR) hpd).elim
  have hpure_bound : (∑ q ∈ T_pure, mass q) ≤ 2 / 126 + 2 / 8190 + 4 / 32766 :=
    pure_sum_gen T_pure (fun q hq => hmin (rootR (hT hq)))
      (fun q hq => (hp q (hRS (rootR (hT hq)))).1) (by
        intro q hq
        have he : oddPart q = 1 := not_not.mp (Finset.mem_filter.mp hq).2
        refine ⟨(q + 1).factorization 2, ?_⟩
        have hm : 2 ^ (q + 1).factorization 2 * oddPart q = q + 1 :=
          Nat.ordProj_mul_ordCompl_eq_self _ _
        simpa only [he, mul_one] using hm.symm)
  have mass_le : (∑ q ∈ roots R, mass q) ≤ totalCost X := by
    have split1 : (∑ q ∈ M, mass q) + (∑ q ∈ T_pure, mass q) = ∑ q ∈ roots R, mass q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have split2 : (∑ q ∈ M_X, mass q) + (∑ q ∈ M_core, mass q) = ∑ q ∈ M, mass q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    dsimp only [totalCost]
    linarith only [split1, split2, hMX_bound, hMcore_bound, hpure_bound]
  have hfpos (q : ℕ) : 0 ≤ abundance q := by dsimp [abundance]; positivity
  have hf1 (q : ℕ) : 1 ≤ abundance q := by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    dsimp [abundance]; linarith
  have hbF : base ∪ X ⊆ F := Finset.subset_union_left
  have hrest : F \ (base ∪ X) ⊆ I := by
    intro p hm
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hm
    exact (Finset.mem_union.mp h1).resolve_left h2
  have hfweight : (∏ q ∈ F, abundance q) ≤ (102 / 101 : ℚ) * ∏ q ∈ base ∪ X, abundance q := by
    rw [← Finset.prod_sdiff hbF]
    exact mul_le_mul_of_nonneg_right
      ((Finset.prod_le_prod_of_subset_of_one_le hrest (fun q _ => hfpos q)
        (fun q _ _ => hf1 q)).trans hIf)
      (Finset.prod_nonneg fun q _ => hfpos q)
  have hc0 : 19 ^ k * 181 ^ h ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero h (by decide))
  have hbal_norm : ((2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h))) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * (19 ^ k * 181 ^ h)) * (∏ p ∈ S, p) := by
    have eprod : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (p + 1) :=
      Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
    rw [eprod]
    calc _ = 2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) := E
      _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl
  have hrat := balance_ratio_gen hc0 (fun p hm => (hp p hm).1.pos) hbal_norm
  have hbin : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 15 := by
    have hle := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 2 ^ 15)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha15)
    linarith
  have hcore_le := core_ratio_le hk hh
  have hpref : (1 + 1 / (2 : ℚ) ^ a) *
      ((((1 + 19 ^ k) * (1 + 181 ^ h) : ℕ) : ℚ) / ((19 ^ k * 181 ^ h : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)) :=
    mul_le_mul hbin hcore_le (by positivity) (by positivity)
  have hS0 : 0 ≤ ∏ q ∈ S, abundance q := Finset.prod_nonneg fun q _ => hfpos q
  have hidx : (2 : ℚ) ≤
      (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)) *
        ∏ q ∈ S, abundance q :=
    hrat.symm.le.trans (mul_le_mul_of_nonneg_right hpref hS0)
  rw [← Finset.prod_sdiff hF] at hidx
  have hprod0 : 0 ≤ ∏ q ∈ R, abundance q := Finset.prod_nonneg fun q _ => hfpos q
  have hweight : (2 : ℚ) ≤ W X * ∏ q ∈ R, (1 + 1 / (q : ℚ)) := by
    have hscaled := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfweight hprod0)
      (by positivity : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)))
    change 2 ≤ (1 + 1 / (2 : ℚ) ^ 15) * ((362 / 361 : ℚ) * (32762 / 32761 : ℚ)) *
      ((∏ q ∈ R, abundance q) * (∏ q ∈ F, abundance q)) at hidx
    change 2 ≤ _ * ∏ q ∈ R, abundance q
    exact (hidx.trans hscaled).trans_eq (by dsimp only [W]; ring)
  have huniqR : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hpR q hqR
    exact uniq r (hp r (hRS hr)).1 (hp r (hRS hr)).2 (hout r (hRS hr)) p (hRS hpR) q (hRS hqR)
  obtain ⟨hW, hMlt, hchk⟩ := masks_gen X (Finset.mem_powerset.mpr hXs)
  exact Core19181Reflection.reject_node (fun q hq => hp q (hRS hq)) huniqR hW hweight mass_le hMlt hchk

-- Section 4. Sub-hypotheses and main reduction theorem.

/-- Remaining `k = 2`, higher even `181`-power cores (`Even h`, `4 ≤ h`) at `a % 4 = 2`, `18 ≤ a`. -/
def H1 : Prop :=
  ∀ h : ℕ, Even h → 4 ≤ h →
    let c := 19 ^ 2 * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 18 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Remaining higher even `19`-power cores (`Even k`, `4 ≤ k`, `Even h`, `2 ≤ h`) at `a % 4 = 2`, `18 ≤ a`. -/
def H2 : Prop :=
  ∀ k h : ℕ, Even k → 4 ≤ k → Even h → 2 ≤ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ |
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 4 = 2 ∧ 18 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H2 := by
  intro h1 h2 k h hk hh hnot22
  rcases Nat.even_or_odd h with hev_h | hodd_h
  · rcases Nat.even_or_odd k with hev_k | hodd_k
    · by_cases hk2 : k = 2
      · subst k
        have hh4 : 4 ≤ h := by
          obtain ⟨m, hm⟩ := hev_h
          have : h ≠ 2 := fun hh2 => hnot22 ⟨rfl, hh2⟩
          omega
        refine ((Set.finite_lt_nat 18).union (h1 h hev_h hh4)).subset ?_
        rintro a ⟨ha5, S, hScard, hSsub, hpS, E⟩
        by_cases ha18_lt : a < 18
        · exact Or.inl ha18_lt
        have ha18 : 18 ≤ a := by omega
        obtain ⟨hps, hout, heq⟩ := balance_of_test_gen (by decide) hh (by omega) hpS E
        by_cases hm4 : a % 4 = 2
        · exact Or.inr ⟨hm4, ha18, S, hScard, hSsub, hpS, E⟩
        · exfalso
          apply other_residues_excluded_gen (by decide) hh (by omega) hps hout heq
          rcases Nat.even_or_odd a with heva | hodda
          · exact Or.inr (by obtain ⟨r, hr⟩ := heva; omega)
          · exact Or.inl hodda
      · have hk4 : 4 ≤ k := by obtain ⟨m, hm⟩ := hev_k; omega
        refine ((Set.finite_lt_nat 18).union (h2 k h hev_k hk4 hev_h hh)).subset ?_
        rintro a ⟨ha5, S, hScard, hSsub, hpS, E⟩
        by_cases ha18_lt : a < 18
        · exact Or.inl ha18_lt
        have ha18 : 18 ≤ a := by omega
        obtain ⟨hps, hout, heq⟩ := balance_of_test_gen hk hh (by omega) hpS E
        by_cases hm4 : a % 4 = 2
        · exact Or.inr ⟨hm4, ha18, S, hScard, hSsub, hpS, E⟩
        · exfalso
          apply other_residues_excluded_gen hk hh (by omega) hps hout heq
          rcases Nat.even_or_odd a with heva | hodda
          · exact Or.inr (by obtain ⟨r, hr⟩ := heva; omega)
          · exact Or.inl hodda
    · refine Set.finite_empty.subset ?_
      rintro a ⟨ha5, S, _, _, hpS, E⟩
      obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk hh (by omega) hpS E
      exact odd_k_excluded (by omega) hodd_k hps heq
  · refine Set.finite_empty.subset ?_
    rintro a ⟨ha5, S, _, _, hpS, E⟩
    obtain ⟨hps, _, heq⟩ := balance_of_test_gen hk hh (by omega) hpS E
    exact odd_h_excluded hodd_h hps heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1
