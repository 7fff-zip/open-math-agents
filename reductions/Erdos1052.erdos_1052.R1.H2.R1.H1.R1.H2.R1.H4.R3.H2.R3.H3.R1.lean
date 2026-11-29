import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3
import Mathlib

/-!
# Exponent divisibility by 4 and 5-parent classification for R3.H2.R3.H3 (z = 17, m % 8 = 4)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3` (`z = 17`, `5 ∣ n`, `Even e`,
`¬ 3 ∣ 1 + 17 ^ e`, `padicValNat 2 n % 8 = 4`) as follows:

1. Since `17 ^ 2 ≡ -1 (mod 29)`, any `e ≡ 2 (mod 4)` forces `29 ∣ 1 + 17 ^ e`, hence `29 ∈ P`
   and `3 ∣ 29 + 1`, contradicting the uniqueness of `5 ∈ P` as the simple-prime parent of `3`.
   Therefore `4 ∣ n.factorization 17`, which also forces `¬ 5 ∣ 1 + 17 ^ n.factorization 17`.
2. Since `padicValNat 2 n % 8 = 4`, `5 ∤ 2 ^ m + 1`, so `5 ∈ P` has a unique simple-prime parent
   `p5 ∈ P` with `p5 ∈ {19, 79, 139}` or `619 ≤ p5`.
3. In the `p5 = 19` branch, `7 ∉ P` is eliminated directly for `20 ≤ padicValNat 2 n` via
   `master_gen`, `mersenne_bound`, `R67_17`, and `R127_17` (product `< 1.9875 < 2`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3
-- Credit: @jack-uf

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one master_gen mersenne_bound
  zleaf_bound fiber_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem prime_dvd_finset_prod {c : ℕ} (hc : c.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hd : c ∣ ∏ p ∈ S, f p) : ∃ p ∈ S, c ∣ f p := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hd; exact absurd hd hc.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨p, hp, hdp⟩ := ih h
      exact ⟨p, Finset.mem_insert_of_mem hp, hdp⟩

private theorem four_dvd_of_even_17 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hev : Even e) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) : 4 ∣ e := by
  rw [Nat.even_iff] at hev
  by_contra h4
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
  have h29d : 29 ∣ 1 + 17 ^ (4 * j + 2) := by
    have hmod : (1 + 17 ^ (4 * j + 2)) % 29 = 0 := by
      rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (a := 17 ^ 4)]
      norm_num
    exact Nat.dvd_of_mod_eq_zero hmod
  have h29p : Nat.Prime 29 := by norm_num
  have h29rhs : 29 ∣ 2 ^ (m + 1) * 17 ^ (4 * j + 2) * ∏ p ∈ P, p := by
    rw [← E]
    exact (h29d.mul_left _).mul_right _
  have hno2 : ¬ 29 ∣ 2 ^ (m + 1) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq h29p Nat.prime_two).mp (h29p.dvd_of_dvd_pow h)
    omega
  have hno17 : ¬ 29 ∣ 17 ^ (4 * j + 2) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq h29p (by norm_num : Nat.Prime 17)).mp (h29p.dvd_of_dvd_pow h)
    omega
  have h29prod : 29 ∣ ∏ p ∈ P, p :=
    (h29p.dvd_mul.mp h29rhs).resolve_left fun h => (h29p.dvd_mul.mp h).elim hno2 hno17
  obtain ⟨q, hqP, h29q⟩ := prime_dvd_finset_prod h29p P id h29prod
  have hq29 : q = 29 := ((Nat.prime_dvd_prime_iff_eq h29p (hP q hqP).1).mp h29q).symm
  have h29P : 29 ∈ P := hq29 ▸ hqP
  have := T3 29 h29P (by norm_num)
  omega

private theorem not_five_dvd_17_pow_of_four_dvd {e : ℕ} (h4 : 4 ∣ e) : ¬ 5 ∣ 1 + 17 ^ e := by
  intro hd
  obtain ⟨k, rfl⟩ := h4
  have hmod : (1 + 17 ^ (4 * k)) % 5 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod (a := 17 ^ 4)]
    norm_num
  have h0 : (1 + 17 ^ (4 * k)) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem not_five_dvd_two_pow_of_mod8 {m : ℕ} (hm : m % 8 = 4) : ¬ 5 ∣ 2 ^ m + 1 := by
  intro hd
  have h4 : m = 4 * (m / 4) := by omega
  have hmod : (2 ^ m + 1) % 5 = 2 := by
    rw [h4, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have h0 : (2 ^ m + 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem step_ge {c t p : ℕ} {wp bc : ℚ} (ht : 2 ≤ t) (htp : t ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti ht htp)) (by positivity)).trans hw

private theorem child_cases_17 {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 17 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N ∨ 2 * c * 17 ∣ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    by_cases hqz : (k / 2 ^ k.factorization 2).minFac = 17
    · right
      have h17k : 17 ∣ k := hqz ▸ hqo.trans hok
      have h34k : 2 * 17 ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2k h17k
      have hmuld : c * (2 * 17) ∣ c * k := Nat.mul_dvd_mul_left c h34k
      have heq : 2 * c * 17 = c * (2 * 17) := by ring
      rwa [heq]
    · left
      have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
        hmin _ hq hq2 hqz ((hqo.trans hok).mul_left c)
      have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
      calc 2 * c * c = c * (2 * c) := by ring
        _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
        _ ≤ c * k := Nat.mul_le_mul_left _ h2o

private theorem R67_17 {p : ℕ} (hp : p.Prime) (hd : 67 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 17 → c' ∣ p + 1 → 67 ≤ c') : 2143 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_17 (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 5 := by
      by_contra hcon
      have h1 : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 67 * 2 ^ 5 ≤ 67 * 2 ^ i := Nat.mul_le_mul_left 67 h1
      omega
    have hp_eq : p = 67 * 2 ^ i - 1 := by omega
    clear hlt hi h2 hp2
    interval_cases i
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

private theorem R127_17 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 17 → c' ∣ p + 1 → 127 ≤ c') : 4317 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd hmin hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hc := child_cases_17 (Nat.succ_ne_zero p : p + 1 ≠ 0) h2 (by norm_num) (by norm_num) hd hmin
  clear hd hmin
  rcases hc with ⟨i, hi⟩ | h | h
  · have hi0 : 1 ≤ i := by
      by_contra hcon
      have hi_zero : i = 0 := by omega
      rw [hi_zero, pow_zero, mul_one] at hi
      omega
    have hi_ub : i < 6 := by
      by_contra hcon
      have h1 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2' : 127 * 2 ^ 6 ≤ 127 * 2 ^ i := Nat.mul_le_mul_left 127 h1
      omega
    have hp_eq : p = 127 * 2 ^ i - 1 := by omega
    clear hlt hi h2 hp2
    interval_cases i
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
    · rw [hp_eq] at hp; norm_num at hp
  · clear h2 hp2; omega
  · have hle := Nat.le_of_dvd (Nat.succ_pos p) h
    clear h h2 hp2; omega

set_option maxHeartbeats 800000 in
private theorem R5_classify {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h25 : ¬ 5 * 5 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) (h19 : ¬ 19 ∣ p + 1) (h23 : ¬ 23 ∣ p + 1) (h41 : ¬ 41 ∣ p + 1) :
    p = 19 ∨ p = 79 ∨ p = 139 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne19, hne79, hne139, hlt⟩ := hcon
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hle := Nat.le_of_dvd (by norm_num) hd
    norm_num at hle
  have h2 : 2 ∣ p + 1 := by
    clear hd h3 h25 h11 h19 h23 h41 hne19 hne79 hne139 hlt
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have h10 : 10 ∣ p + 1 :=
    (show (10 : ℕ) = 2 * 5 by norm_num) ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 hd
  obtain ⟨k, hk⟩ := h10
  have hk_ub : k < 62 := by omega
  have hp_eq : p = 10 * k - 1 := by omega
  interval_cases k
  all_goals first
    | omega
    | (exfalso; apply h3; rw [hk]; norm_num; done)
    | (exfalso; apply h25; rw [hk]; norm_num; done)
    | (exfalso; apply h11; rw [hk]; norm_num; done)
    | (exfalso; apply h19; rw [hk]; norm_num; done)
    | (exfalso; apply h23; rw [hk]; norm_num; done)
    | (exfalso; apply h41; rw [hk]; norm_num; done)
    | (rw [hp_eq] at hp; norm_num at hp)

private theorem z17_leaves_no67 {L : Finset ℕ} (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17) :
    ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (4913 / 4910 : ℚ) * ((289 / 287) * (136 / 134)) := by
  have hz : Nat.Prime 17 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 17 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  set S := (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67)
  have hmem : ∀ x ∈ S, x ∈ L ∧ 17 ∣ x + 1 ∧ x ≠ 67 := fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
    exact ⟨h3, h4, h2⟩
  have hform : ∀ x ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 17 ^ j := by
    intro x hx
    obtain ⟨hxL, hxz, -⟩ := hmem x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 17) (by omega) (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (17 ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ S, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x (hmem x hx).1).1.one_lt.le
  have hA : ∏ x ∈ S.filter (fun x => 17 ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      4913 / 4910 := by
    have h := zleaf_bound (z := 17) (by norm_num) 3 (by norm_num)
      (S.filter (fun x => 17 ^ 3 ∣ x + 1)) (fun x hx => by
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj' : j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | rfl
        · rw [hkj, pow_one, show (17 ^ 3 : ℕ) = 17 ^ 2 * 17 by ring] at h3
          exact hzpow k ((by norm_num : (17 : ℕ) ∣ 17 ^ 2).trans
            (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
        · rw [hkj, show (17 ^ 3 : ℕ) = 17 * 17 ^ 2 by ring] at h3
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h3))
    norm_num at h ⊢; exact h
  have hB2 : ∏ x ∈ (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => 17 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 289 / 287 := by
    have h := fiber_bound (u := 17 ^ 2) (by norm_num)
      ((S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => 17 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, h3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj2 : j = 2 := by
          by_contra hne
          have hj' : j = 1 ∨ 3 ≤ j := by omega
          rcases hj' with rfl | hj3
          · rw [hkj, pow_one, pow_two] at h2
            exact hzpow k (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h2)
          · apply h3; rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 17 hj3) _
        rw [hj2] at hkj
        exact ⟨k, hk, hkj⟩)
    norm_num at h ⊢; exact h
  have hB1 : ∏ x ∈ (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => ¬ 17 ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ 136 / 134 := by
    have h := fiber_bound (u := 2 ^ 3 * 17) (by norm_num)
      ((S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1)).filter (fun x => ¬ 17 ^ 2 ∣ x + 1)) (fun x hx => by
        obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxS, -⟩ := Finset.mem_filter.mp hx1
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hxS
        have hj1 : j = 1 := by
          by_contra hne; apply h2; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow 17 (by omega)) _
        rw [hj1, pow_one] at hkj
        have hkk : 4 ≤ k := by
          by_contra hklt
          have hxp := (hLp x (hmem x hxS).1).1
          have hne67 := (hmem x hxS).2.2
          have hxeq : x = 2 ^ k * 17 - 1 := by rw [← hkj, Nat.add_sub_cancel]
          interval_cases k
          · rw [hxeq] at hxp; norm_num at hxp
          · rw [hxeq] at hne67; norm_num at hne67
          · rw [hxeq] at hxp; norm_num at hxp
        refine ⟨k - 3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
    norm_num at h ⊢; exact h
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => 17 ^ 3 ∣ x + 1)]
  refine mul_le_mul hA ?_ (Finset.prod_nonneg fun x hx => hB0 x (Finset.mem_filter.mp hx).1)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (fun x => ¬ 17 ^ 3 ∣ x + 1))
    (fun x => 17 ^ 2 ∣ x + 1)]
  exact mul_le_mul hB2 hB1 (Finset.prod_nonneg fun x hx =>
    hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (by norm_num)

private theorem elim_19_no7 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 20 ≤ m) (he : 4 ≤ e)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (h19 : 19 ∈ P) (h7 : 7 ∉ P) : False := by
  have hz : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ x : ℕ, β x =
      if x = 3 then 4 / 3 * (6 / 5 * (20 / 18))
      else if x = 5 then 6 / 5 * (20 / 18)
      else if x = 7 then 1
      else if x = 127 then 128 / 127 * (4318 / 4316)
      else if x = 67 then 68 / 67 * (2144 / 2142)
      else ((x : ℚ) + 1) / ((x : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 18)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 18) := by rw [hβ]; norm_num
  have b7 : β 7 = 1 := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (4318 / 4316) := by rw [hβ]; norm_num
  have b67 : β 67 = 68 / 67 * (2144 / 2142) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 30 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 127 → c ≠ 67 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e7 e127 e67 => by rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e127, if_neg e67]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7
    · subst e7; exact absurd hp h7
    by_cases e127 : p = 127
    · subst e127; rw [b127]; norm_num
    by_cases e67 : p = 67
    · subst e67; rw [b67]; norm_num
    rw [bd p e3 e5 e7 e127 e67]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({17} : Finset ℕ) → c' ∣ q + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3; obtain rfl : q = 5 := T3 q hq hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : q = 19 := F3 5 (by norm_num) (by decide) (by simp) q hq 19 h19 hd (by norm_num)
      rw [b5]; exact step_ge (t := 19) (by norm_num) (le_refl _) (hB 19 hq).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7; exact absurd hc h7
    by_cases e127 : c = 127
    · subst e127
      have hge : 4317 ≤ q := R127_17 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b127]; exact step_ge (t := 4317) (by norm_num) hge (hB q hq).2 (by norm_num)
    by_cases e67 : c = 67
    · subst e67
      have hge : 2143 ≤ q := R67_17 (hP q hq).1 hd (fun c' h1 h2 hne' h3 => hmin c' h1 h2 (fun hm' => hne' (Finset.mem_singleton.mp hm')) h3)
      rw [b67]; exact step_ge (t := 2143) (by norm_num) hge (hB q hq).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e127 e67) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (pow_pos (by norm_num : 0 < 17) e) E β hB h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17 := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hB x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hB x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ 17 ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) :=
    mersenne_bound β _ (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd)))
      (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, hBq x (Finset.mem_filter.mp hx).1⟩)
      (by rw [b3, b7, b31, b127]; norm_num)
  rw [b3, b7, b31, b127] at hM
  have hZ67 : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x = 67), β x ≤
      68 / 67 * (2144 / 2142) := by
    have hsub : (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x = 67) ⊆ ({67} : Finset ℕ) :=
      fun x hx => by rw [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (fun x hx _ => by rw [Finset.mem_singleton.mp hx, b67]; norm_num)
    rwa [Finset.prod_singleton, b67] at h
  have hZrest : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67), β x ≤
      (4913 / 4910 : ℚ) * ((289 / 287) * (136 / 134)) := by
    have hle : ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67), β x ≤
        ∏ x ∈ (L.filter (fun x => 17 ∣ x + 1)).filter (fun x => x ≠ 67),
          (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
        (fun x hx => hBq x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    exact hle.trans (z17_leaves_no67 (fun x hx => hP x (hLP hx)) hleaf)
  have hZ : ∏ x ∈ L.filter (fun x => 17 ∣ x + 1), β x ≤
      (68 / 67 * (2144 / 2142)) * ((4913 / 4910 : ℚ) * ((289 / 287) * (136 / 134))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => 17 ∣ x + 1)) (fun x => x = 67) β]
    exact mul_le_mul hZ67 hZrest (Finset.prod_nonneg fun x hx =>
      (hpos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤
      ((4 / 3 * (6 / 5 * (20 / 18)) * 1 * (32 / 30) * (128 / 127 * (4318 / 4316))) * (2048 / 2047)) *
        ((68 / 67 * (2144 / 2142)) * ((4913 / 4910 : ℚ) * ((289 / 287) * (136 / 134)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) (by norm_num)
  have h2m : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have hp20 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    norm_num at hp20 ⊢; linarith
  have hKK : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) ≤ (83522 : ℚ) / 83521 := by
    have hpow : (17 ^ 4 : ℕ) ≤ 17 ^ e := Nat.pow_le_pow_right (by norm_num) he
    have hpowq : ((17 ^ 4 : ℕ) : ℚ) ≤ ((17 ^ e : ℕ) : ℚ) := by exact_mod_cast hpow
    have hpos4 : (0 : ℚ) < ((17 ^ 4 : ℕ) : ℚ) := by norm_num
    have hval : ((17 ^ 4 : ℕ) : ℚ) = 83521 := by norm_num
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos4 hpowq) (by norm_num), Nat.cast_add, Nat.cast_one]
    linarith
  have h12 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ)) ≤
      (1048577 / 1048576 : ℚ) * ((83522 : ℚ) / 83521) :=
    mul_le_mul h2m hKK (by positivity) (by norm_num)
  have hprod_le := mul_le_mul h12 hX (Finset.prod_nonneg fun x hx => (hpos x hx).le) (by norm_num)
  linarith

/-- Branch `p5 = 19` with `7 ∣ n` (and `4 ∣ v_17(n)`, `¬ 5 ∣ 1 + 17 ^ v_17(n)`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    19 ∣ n → 7 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch `p5 = 79` (with `4 ∣ v_17(n)`, `¬ 5 ∣ 1 + 17 ^ v_17(n)`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    79 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch `p5 = 139` (with `4 ∣ v_17(n)`, `¬ 5 ∣ 1 + 17 ^ v_17(n)`). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    139 ∣ n →
    padicValNat 2 n ≤ A

/-- Branch `p5 ≥ 619` (`¬ 19 ∣ n`, `¬ 79 ∣ n`, `¬ 139 ∣ n`, with `4 ∣ v_17(n)`). -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    5 ∣ n → 4 ∣ n.factorization 17 → (¬ 3 ∣ 1 + 17 ^ n.factorization 17) →
    (¬ 5 ∣ 1 + 17 ^ n.factorization 17) →
    padicValNat 2 n % 8 = 4 →
    (∀ p : ℕ, p.Prime → p ∣ n → p ≠ 17 → 5 ∣ p + 1 → 619 ≤ p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max 19 (max (max A1 A2) (max A3 A4)), ?_⟩
  intro n hn hS h5n hev hno3 hm8
  by_cases hm20 : 20 ≤ padicValNat 2 n
  · obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn.2.ne' hS
    have hz : Nat.Prime 17 := by norm_num
    have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hsim
    rw [Nat.factorization_def n Nat.prime_two] at E
    set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
    have he2 : 2 ≤ n.factorization 17 :=
      (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 17).mpr rfl).2.2
    have hK : ∀ c : ℕ, c.Prime → c ∣ 17 ^ n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
      fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
    have h5P : 5 ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn.2.ne'⟩⟩, by simp⟩
    have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
      F3 3 Nat.prime_three (by decide) (by simp) p hp 5 h5P hd (by norm_num)
    have h4e : 4 ∣ n.factorization 17 := four_dvd_of_even_17 hP E hev T3
    have he4 : 4 ≤ n.factorization 17 := by obtain ⟨k, hk⟩ := h4e; omega
    have hno5 : ¬ 5 ∣ 1 + 17 ^ n.factorization 17 := not_five_dvd_17_pow_of_four_dvd h4e
    have h5prod : 5 ∣ ∏ p ∈ P, (p + 1) := by
      have h5rhs : 5 ∣ 2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 * ∏ p ∈ P, p :=
        Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) h5P) _
      rw [← E] at h5rhs
      have h5p : Nat.Prime 5 := by norm_num
      have hno5a : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := not_five_dvd_two_pow_of_mod8 hm8
      have hno5ab : ¬ 5 ∣ (2 ^ padicValNat 2 n + 1) * (1 + 17 ^ n.factorization 17) :=
        fun h => (h5p.dvd_mul.mp h).elim hno5a hno5
      exact (h5p.dvd_mul.mp h5rhs).resolve_left hno5ab
    obtain ⟨p5, hp5P, hp5d⟩ := prime_dvd_finset_prod (by norm_num) P (fun p => p + 1) h5prod
    have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = p5 := fun p hp hd =>
      F3 5 (by norm_num) (by decide) (by simp) p hp p5 hp5P hd hp5d
    have h11 : 11 ∉ P := fun h => by have := T3 11 h (by norm_num); omega
    have h23 : 23 ∉ P := fun h => by have := T3 23 h (by norm_num); omega
    have h41 : 41 ∉ P := fun h => by have := T3 41 h (by norm_num); omega
    have hp5_ne5 : p5 ≠ 5 := by rintro rfl; norm_num at hp5d
    have hp5_no3 : ¬ 3 ∣ p5 + 1 := fun h => hp5_ne5 (T3 p5 hp5P h)
    have hp5_no25 : ¬ 5 * 5 ∣ p5 + 1 := F6 5 (by norm_num) (by decide) (by simp) p5 hp5P
    have hp5_no11 : ¬ 11 ∣ p5 + 1 := fun h => h11 (F1 11 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no23 : ¬ 23 ∣ p5 + 1 := fun h => h23 (F1 23 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no41 : ¬ 41 ∣ p5 + 1 := fun h => h41 (F1 41 (by norm_num) (by decide) (by simp) p5 hp5P h)
    have hp5_no19 : ¬ 19 ∣ p5 + 1 := fun h => by
      have h19P : 19 ∈ P := F1 19 (by norm_num) (by decide) (by simp) p5 hp5P h
      have hp5eq : p5 = 19 := (T5 19 h19P (by norm_num)).symm
      rw [hp5eq] at h; norm_num at h
    have hdvd : ∀ q ∈ P, q ∣ n := fun q hq =>
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
    rcases R5_classify (hP p5 hp5P).1 hp5d hp5_no3 hp5_no25 hp5_no11 hp5_no19 hp5_no23 hp5_no41 with
      rfl | rfl | rfl | h619
    · by_cases h7 : 7 ∈ P
      · exact (hA1 n hn hS h5n h4e hno3 hno5 hm8 (hdvd 19 hp5P) (hdvd 7 h7)).trans
          (((le_max_left A1 A2).trans (le_max_left _ _)).trans (le_max_right 19 _))
      · exact False.elim (elim_19_no7 hP E hm20 he4 T3 hp5P h7)
    · exact (hA2 n hn hS h5n h4e hno3 hno5 hm8 (hdvd 79 hp5P)).trans
        (((le_max_right A1 A2).trans (le_max_left _ _)).trans (le_max_right 19 _))
    · exact (hA3 n hn hS h5n h4e hno3 hno5 hm8 (hdvd 139 hp5P)).trans
        (((le_max_left A3 A4).trans (le_max_right _ _)).trans (le_max_right 19 _))
    · refine (hA4 n hn hS h5n h4e hno3 hno5 hm8 ?_).trans
        (((le_max_right A3 A4).trans (le_max_right _ _)).trans (le_max_right 19 _))
      intro p hp hpn hp17 h5p
      have hp2 : p ≠ 2 := by rintro rfl; norm_num at h5p
      have hpP : p ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩, by simp [hp17]⟩
      have := T5 p hpP h5p
      omega
  · exact le_trans (by omega : padicValNat 2 n ≤ 19) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1
