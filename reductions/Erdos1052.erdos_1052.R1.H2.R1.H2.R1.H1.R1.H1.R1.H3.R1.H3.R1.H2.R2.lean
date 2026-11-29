import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.Fermat

/-! A large repeated Fermat divisor and the resulting bounds when exactly two odd primes repeat. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2
-- Credit: @BCtopics

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2

-- The Fermat membership proof adapts FermatKernel.mem_of_fermat_dvd from
-- the merged thin 8191/16381 branch, weakening its minimum-prime assumption.
theorem mem_of_fermat_dvd {n k t p : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hk : 4 ≤ k) (ha : padicValNat 2 n = 2 ^ k * t) (ht : Odd t)
    (hp : p.Prime) (hmod : p % 3 = 2) (hF : p ∣ Nat.fermatNumber k) : p ∈ S := by
  have hn : n ≠ 0 := hu.2.ne'
  have hp2 : p ≠ 2 := fun e => (Nat.odd_fermatNumber k).not_two_dvd_nat (e ▸ hF)
  have hp5 : p ≠ 5 := by
    rintro rfl
    have hc := Nat.coprime_fermatNumber_fermatNumber (show 1 ≠ k by omega)
    have h1 := Nat.eq_one_of_dvd_coprimes hc (show 5 ∣ Nat.fermatNumber 1 by decide) hF
    omega
  have hdiv : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm]
    exact hF.trans (by simpa [Nat.fermatNumber] using
      (Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1 ht))
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have balance : ∏ r ∈ n.primeFactors, f r = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have hpn : p ∣ n := by
    have hfg := Finset.dvd_prod_of_mem f (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩)
    rw [balance] at hfg
    exact (hp.dvd_mul.mp (hdiv.trans hfg)).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  by_contra hnot
  have hsimp (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
      n.factorization q = 1 := by
    have hpos := hq.factorization_pos_of_dvd hn hqn
    have hle : ¬ 2 ≤ n.factorization q := fun e =>
      hnotS ((hS q).mpr ⟨hq, hneq, (hq.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  have h5not : 5 ∉ S := fun h => by have := hge 5 h; omega
  have hf5 : f 5 = 6 := by
    simp [f, hsimp 5 (by decide) (by decide) h5 h5not]
  have hfp : f p = 1 + p := by
    simp [f, hsimp p hp hp2 hpn hnot]
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · rw [Finset.mem_singleton.mp hq]
      exact Nat.mem_primeFactors.mpr ⟨by decide, h5, hn⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f hsub
  rw [Finset.prod_pair hp5, hfp, hf5, balance] at hpair
  have h9 : 9 ∣ 2 * n := (mul_dvd_mul (show 3 ∣ 1 + p by omega) (show 3 ∣ 6 by decide)).trans hpair
  have h9n : 9 ∣ n := (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left h9
  have h3mem := (hS 3).mpr ⟨by decide, by decide, h9n⟩
  have := hge 3 h3mem
  omega


-- A prime factor of F_k has the form 1 + j * 2^(k+2).
-- The table covers all such integers up to the first new prime at 974849.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma small_factor_table :
    ∀ i : Fin 11, ∀ j : Fin (974848 / 2 ^ (i.val + 9) + 1),
      let k := i.val + 7
      let q := j.val * 2 ^ (i.val + 9) + 1
      2622 ≤ q → q ≤ 974848 → q % 3 = 2 → Nat.fermatNumber k % q = 0 →
        k = 12 ∧ q = 114689 := by
  decide +kernel

lemma small_factor {k q : ℕ} (hk : 7 ≤ k) (hp : q.Prime) (hlo : 2622 ≤ q)
    (hhi : q ≤ 974848) (h3 : q % 3 = 2) (hd : q ∣ Nat.fermatNumber k) :
    k = 12 ∧ q = 114689 := by
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) hp hd
  have hjpos : 1 ≤ j := by
    by_contra! h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  have hkhi : k < 18 := by
    by_contra! h
    have hpow : 2 ^ 20 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hprod := Nat.mul_le_mul hjpos hpow
    norm_num at hprod
    omega
  let i : Fin 11 := ⟨k - 7, by omega⟩
  have hi : i.val + 7 = k := by dsimp [i]; omega
  have hi' : i.val + 9 = k + 2 := by omega
  have hjhi : j < 974848 / 2 ^ (i.val + 9) + 1 := by
    rw [hi']
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    omega
  have h := small_factor_table i ⟨j, hjhi⟩
  dsimp only at h
  rw [hi, hi', ← hj] at h
  exact h hlo hhi h3 (Nat.mod_eq_zero_of_dvd hd)

set_option maxRecDepth 16000 in
lemma large_factor_twelve :
    Nat.Prime 26017793 ∧ 26017793 % 3 = 2 ∧ 26017793 ∣ Nat.fermatNumber 12 := by
  exact ⟨by norm_num1, by decide, by decide +kernel⟩

lemma rank_two_min_bound {S : Finset ℕ} {z q : ℕ}
    (hcard : S.card = 2) (hz : z ∈ S) (hq : q ∈ S)
    (hzhi : z < 250100) (hqlo : 974849 ≤ q)
    (hmass : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    z ≤ 12662 := by
  have hne : z ≠ q := by omega
  have hsub : ({z, q} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hz
    · exact hq
  have hpair : ({z, q} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hne])
  rw [← hpair, Finset.prod_pair hne] at hmass
  by_contra! hzlo
  have hz' : (12663 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hq' : (974849 : ℚ) ≤ q := by exact_mod_cast hqlo
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hz'
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) hq'
  have hbound : (1 + 5 / (z : ℚ)) * (1 + 5 / (q : ℚ)) ≤
      (1 + 5 / 12663) * (1 + 5 / 974849) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  exact (not_lt_of_ge (hbound.trans (by norm_num : (1 + 5 / 12663 : ℚ) *
    (1 + 5 / 974849) ≤ 2501 / 2500))) hmass


-- Take a = 2^k t with t odd. A prime that is 2 mod 3 divides F_k, and all
-- such primes must occur in S. The only small possibility has k = 12,
-- when F_k also has the larger prime factor 26017793.
theorem large_fermat_prime {n : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2622 ≤ z)
    (hpos : 0 < padicValNat 2 n) (h128 : 128 ∣ padicValNat 2 n) :
    ∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat hpos
  obtain ⟨k, t, ht, ha⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hk : 7 ≤ k := by
    by_contra! h
    obtain ⟨u, hu'⟩ := ht
    interval_cases k <;> norm_num at ha <;> omega
  have hseed : Nat.fermatNumber k ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    simpa [Nat.fermatNumber] using ht.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  have hmod : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨j, heq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [heq, Nat.fermatNumber, pow_add, pow_one, mul_comm, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hd, h3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hmod
  have hm := mem_of_fermat_dvd hu h2 h5 hS hge (by omega : 4 ≤ k) ha ht hp h3 hd
  by_cases hbig : 974849 ≤ p
  · exact ⟨p, hm, hbig, h3, hd.trans hseed⟩
  obtain ⟨rfl, rfl⟩ := small_factor hk hp (hge p hm) (by omega) h3 hd
  obtain ⟨hl, hl3, hld⟩ := large_factor_twelve
  exact ⟨26017793, mem_of_fermat_dvd hu h2 h5 hS hge (by decide : 4 ≤ 12) ha ht hl hl3 hld,
    by decide, hl3, hld.trans hseed⟩

-- In the remaining interval above 12500, every candidate other than 12539
-- has a forbidden odd prime below 1899 dividing its quadratic component.
set_option maxRecDepth 16000 in
lemma quadratic_window :
    ∀ i : Fin 162, let z := i.val + 12501
      z.Coprime (Nat.factorial 113) → z = 12539 ∨
        [5, 13, 17, 29, 37, 41, 421, 1733].any (fun q => (z^2 + 1) % q == 0) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
lemma rank_two_quadratic_bound {n z b : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (hzp : z.Prime)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : z ∈ S) (hcard : S.card = 2) (hbound : z ≤ 12662)
    (hlarge : ∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1)
    (htest : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^(2^b)+1)
    (hval : ∃ u : ℕ, Odd u ∧ n.factorization z = 2^b*u)
    (h13 : ¬ 13 ∣ n) (hb : b = 1) : z ≤ 12500 := by
  subst b
  by_contra! hlo
  let i : Fin 162 := ⟨z - 12501, by omega⟩
  have heq : i.val + 12501 = z := by dsimp [i]; omega
  have hw := quadratic_window i
  dsimp only at hw
  rw [heq] at hw
  have hzval : z = 12539 := by
    rcases hw (hzp.coprime_factorial_of_lt (by clear * - hlo; omega)) with h | h
    · exact h
    · obtain ⟨p, hp, hd⟩ := List.any_eq_true.mp h
      have hdvd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact False.elim (htest _ (by decide) (by decide) (by decide) hdvd)
  clear hw heq i
  subst hzval
  obtain ⟨q, hq, hqlo, hqmod, _⟩ := hlarge
  have hne : 12539 ≠ q := by omega
  have hsub : ({12539, q} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hz
    · exact hq
  have hpair : ({12539, q} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hne])
  have hnot : 78613261 ∉ S := by
    rw [← hpair]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    clear * - hqmod
    omega
  have hn := hu.2.ne'
  have component (p : ℕ) (hpm : p ∈ n.primeFactors) :
      p ^ n.factorization p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu, Nat.add_comm (p ^ _) 1]
    exact Finset.dvd_prod_of_mem _ hpm
  obtain ⟨u, huodd, heu⟩ := hval
  have hpow : 12539^2 + 1 ∣ 12539 ^ n.factorization 12539 + 1 := by
    rw [heu, show (2:ℕ)^1 = 2 from by decide, pow_mul]
    simpa only [one_pow] using huodd.nat_add_dvd_pow_add_pow (12539^2 : ℕ) 1
  have hzdiv := (dvd_pow_self 12539 (by decide : 2 ≠ 0)).trans ((hS _).mp hz).2.2
  have hpdiv : 78613261 ∣ n := (show Nat.Coprime 78613261 2 by decide).dvd_of_dvd_mul_left
    (((show 78613261 ∣ 12539^2 + 1 by decide).trans hpow).trans
      (component _ (Nat.mem_primeFactors.mpr ⟨hzp, hzdiv, hn⟩)))
  have hp : Nat.Prime 78613261 := by norm_num1
  have hpone : n.factorization 78613261 = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn hpdiv
    have hle : ¬ 2 ≤ n.factorization 78613261 := fun h =>
      hnot ((hS _).mpr ⟨hp, by decide, (hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
    clear * - hpos hle
    omega
  have hsucc := component _ (Nat.mem_primeFactors.mpr ⟨hp, hpdiv, hn⟩)
  rw [hpone, pow_one] at hsucc
  exact h13 ((show Nat.Coprime 13 2 by decide).dvd_of_dvd_mul_left
    ((show 13 ∣ 78613261 + 1 by decide).trans hsucc))


def H1 : Prop :=
  ∀ z b : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    1 ≤ b → b ≤ 7 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^(2^b)+1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < z → q ∣ z^(2^b)+1 → q = 16381 ∨ q = 37657) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → (∃ u : ℕ, Odd u ∧ n.factorization z = 2^b*u) →
    S.card = 2 → z ≤ 12662 → (b = 1 → z ≤ 12500) → (∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z b : ℕ, ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    1 ≤ b → b ≤ 7 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < 1899 → ¬ q ∣ z^(2^b)+1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q < z → q ∣ z^(2^b)+1 → q = 16381 ∨ q = 37657) →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → (∃ u : ℕ, Odd u ∧ n.factorization z = 2^b*u) →
    3 ≤ S.card → (∃ q ∈ S, 974849 ≤ q ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1) → padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro htwo hmany z b
  obtain ⟨A, hA⟩ := htwo z b
  obtain ⟨B, hB⟩ := hmany z b
  refine ⟨max A B, ?_⟩
  intro n hz hlo hhi hb hb' hsmall hsub hu hns S hS hadm hthin h4 h3 h5 h7 h19
    hext h16 h64 h31 hall h223 h991 h1783 h48 hmass hcard h128 h20 hmem hmin hval
  have hbig := large_fermat_prime hu h5 hS (fun p hp => hlo.trans (hmin p hp)) ((by decide : 0 < 48).trans_le h48) h128
  by_cases hpair : S.card = 2
  · obtain ⟨q, hq, hqlo, hqmod, hqdiv⟩ := hbig
    have hbig : ∃ r ∈ S, 974849 ≤ r ∧ r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 :=
      ⟨q, hq, hqlo, hqmod, hqdiv⟩
    have hzsmall := rank_two_min_bound hpair hmem hq hhi hqlo hmass
    have h13 : ¬ 13 ∣ n := by
      intro hd
      have h := hall 13 (by decide) hd (by decide)
      norm_num at h
    have hquadratic := rank_two_quadratic_bound hu hz hS hmem hpair hzsmall hbig hsmall hval h13
    exact (hA n hz hlo hhi hb hb' hsmall hsub hu hns S hS hadm hthin h4 h3 h5 h7 h19
      hext h16 h64 h31 hall h223 h991 h1783 h48 hmass hcard h128 h20 hmem hmin hval
      hpair hzsmall hquadratic hbig).trans (le_max_left A B)
  · exact (hB n hz hlo hhi hb hb' hsmall hsub hu hns S hS hadm hthin h4 h3 h5 h7 h19
      hext h16 h64 h31 hall h223 h991 h1783 h48 hmass hcard h128 h20 hmem hmin hval
      (by clear * - hcard hpair; omega) hbig).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R2
