import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @ALavault
-- uses note #314192
-- uses note #314227
-- uses note #314241

/-!
# `2048 ∣ v_23(n)` Exponent Sieve and `a mod 16` Aurifeuillian Split for `z = 23`

Orthogonally to `R1` (which splits on `3 ∣ a` with `32 ∣ e`) and `R2` (which splits on `16927 ∣ n`
via frontier search with `32 ∣ e`), we prove unconditionally:

1. **Exponent sieve `2048 ∣ n.factorization 23` & `12288`-congruence** (adapting @perturbedmuffin's
   notes `#314192`, `#314227`, `#314241` via iterated modular squaring):
   `2048 ∣ n.factorization 23`, and every odd prime `q ∣ 23 ^ n.factorization 23 + 1` satisfies
   `q % 12288 = 1`.
2. **Binary seed exclusion `¬ 23 ∣ 2 ^ a + 1` & Aurifeuillian sieve**:
   Since `(4 : ZMod 23) ^ 11 = 1`, `23` never divides `4 ^ m + 1`, so every divisor
   `d ∣ padicValNat 2 n / 2` satisfies `d % 8 = 1 ∨ d % 8 = 3`.
3. **Small-divisor sieve & lower bounds on `padicValNat 2 n`**:
   Every `d ∈ {9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113}` is excluded from dividing
   `padicValNat 2 n / 2`, and `a = 2, 6` fail exact abundance.
4. **Exhaustive `a mod 16` split** (from `(a / 2) % 8 ∈ {1, 3}`):
   - `H1`: `padicValNat 2 n % 16 = 2` with `274 ≤ padicValNat 2 n`;
   - `H2`: `padicValNat 2 n % 16 = 6` with `166 ≤ padicValNat 2 n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one five_dvd_two_pow_add_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private lemma zmod23_pow11 : (4 : ZMod 23) ^ 11 = 1 ∧ (1 : ZMod 23) ≠ (-1 : ZMod 23) ^ 11 := by
  decide

private lemma twentythree_not_dvd_two_pow_add_one {a : ℕ} (ha : a % 4 = 2) :
    ¬ 23 ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  have h4 : 2 ^ a + 1 = 4 ^ m + 1 := by rw [hm, pow_mul]; norm_num
  rw [h4]
  intro hd
  have h0 : ((4 ^ m + 1 : ℕ) : ZMod 23) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hm1 : (4 : ZMod 23) ^ m = -1 := eq_neg_of_add_eq_zero_left h0
  have hm11 : ((4 : ZMod 23) ^ m) ^ 11 = (-1 : ZMod 23) ^ 11 := congrArg (· ^ 11) hm1
  rw [← pow_mul, mul_comm m 11, pow_mul, zmod23_pow11.1, one_pow] at hm11
  exact zmod23_pow11.2 hm11

private lemma lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private lemma prime64 : Nat.Prime 1260241990896941895937 := by
  apply lucas (5 : ZMod 1260241990896941895937)
    [(2, 8), (3, 1), (31, 1), (4013, 1), (811163, 1), (16261243, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma pow23_mod_step (m : ℕ) :
    ∀ k : ℕ, 23 ^ (2 ^ k) % m = Nat.iterate (fun x => x * x % m) k (23 % m)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, sq, Nat.mul_mod, pow23_mod_step m k, Function.iterate_succ_apply']

private lemma dvd_one_add_pow23 {m k d : ℕ} (hd : 2 ^ k = d)
    (hv : (1 % m + Nat.iterate (fun x => x * x % m) k (23 % m)) % m = 0) :
    m ∣ 1 + 23 ^ d := by
  rw [← hd]
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, pow23_mod_step m k]; exact hv)

private lemma setup23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
    let a := padicValNat 2 n
    let e := n.factorization 23
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p ∧
    23 ∉ P := by
  obtain ⟨h23n, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have h23pf : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h23n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h23pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h23P : 23 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) :=
    fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  exact ⟨hP, E, h23P⟩

private lemma no_simple_mod3_two {P : Finset ℕ} {a e p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) (hpP : p ∈ P) (hp5 : p ≠ 5) (hp3 : p % 3 = 2) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha)
  have h3p : 3 ∣ p + 1 := by omega
  exact hp5 (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) p hpP 5 h5P h3p (by norm_num))

private lemma exp2048_and_root_class {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (he32 : e % 32 = 0) (ha : a % 4 = 2) :
    2048 ∣ e ∧ ∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ e + 1 → q % 12288 = 1 := by
  obtain ⟨S1, -, -, -, -, -, S7, -⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have elim : ∀ {d m : ℕ}, m % 3 = 2 → ¬ 2 ∣ m → ¬ 5 ∣ m → ¬ 23 ∣ m →
      m ∣ 1 + 23 ^ d → e % (2 * d) ≠ d := by
    intro d m hm3 hm2 hm5 hm23 hd hres
    obtain ⟨p, hp, hpm, hp3⟩ := exists_prime_mod3 m hm3
    have hp2 : p ≠ 2 := fun h => hm2 (h ▸ hpm)
    have hp5 : p ≠ 5 := fun h => hm5 (h ▸ hpm)
    have hp23 : p ≠ 23 := fun h => hm23 (h ▸ hpm)
    have hpP : p ∈ P := S7 p hp hp2 (hnz hp23) ((hpm.trans hd).trans (one_add_pow_dvd_of_odd_mul hres))
    exact no_simple_mod3_two hP E ha hpP hp5 hp3
  have e5 : e % 64 ≠ 32 :=
    elim (d := 32) (m := 257) (by decide) (by decide) (by decide) (by decide)
      (dvd_one_add_pow23 (k := 5) (by norm_num) (by decide))
  have e6 : e % 128 ≠ 64 := by
    intro hres
    have hd64 : 1260241990896941895937 ∣ 1 + 23 ^ 64 :=
      dvd_one_add_pow23 (k := 6) (by norm_num) (by decide)
    have hp64P : 1260241990896941895937 ∈ P :=
      S7 1260241990896941895937 prime64 (by decide) (hnz (by decide))
        (hd64.trans (one_add_pow_dvd_of_odd_mul hres))
    have h307P : 307 ∈ P :=
      S1 307 (by norm_num) (by decide) (hnz (by decide)) _ hp64P (by decide)
    have h11P : 11 ∈ P :=
      S1 11 (by norm_num) (by decide) (hnz (by decide)) 307 h307P (by decide)
    exact no_simple_mod3_two hP E ha h11P (by decide) (by decide)
  have e7 : e % 256 ≠ 128 :=
    elim (d := 128) (m := 179130288069377) (by decide) (by decide) (by decide) (by decide)
      (dvd_one_add_pow23 (k := 7) (by norm_num) (by decide))
  have e8 : e % 512 ≠ 256 :=
    elim (d := 256) (m := 60982384663752733499877167536356353)
      (by decide) (by decide) (by decide) (by decide)
      (dvd_one_add_pow23 (k := 8) (by norm_num) (by decide))
  have e9 : e % 1024 ≠ 512 :=
    elim (d := 512) (m := 19927944770561) (by decide) (by decide) (by decide) (by decide)
      (dvd_one_add_pow23 (k := 9) (by norm_num) (by decide))
  have e10 : e % 2048 ≠ 1024 :=
    elim (d := 1024) (m := 333174736076801) (by decide) (by decide) (by decide) (by decide)
      (dvd_one_add_pow23 (k := 10) (by norm_num) (by decide))
  have h2048 : 2048 ∣ e := by omega
  refine ⟨h2048, fun q hq hq2 hqd => ?_⟩
  obtain ⟨k, hk⟩ := h2048
  have hq23 : q ≠ 23 := by
    rintro rfl
    have he0 : e ≠ 0 := by
      rintro rfl
      norm_num at hqd
    have h23d : 23 ∣ 23 ^ e := dvd_pow_self 23 he0
    have : 23 ∣ 1 := (Nat.dvd_add_right h23d).mp hqd
    omega
  have hqP : q ∈ P := S7 q hq hq2 (hnz hq23) (by rwa [add_comm])
  have hq5 : q ≠ 5 := by
    rintro rfl
    obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j := ⟨e / 4, by omega⟩
    have hm5 : (23 ^ (4 * j) + 1) % 5 = 2 := by
      rw [pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    have := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hq3_ne0 : q % 3 ≠ 0 := fun h0 => by
    have h3q := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    subst h3q
    have hm3 : (23 ^ e + 1) % 3 = 2 := by
      rw [hk, show 2048 * k = 2 * (1024 * k) by ring, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    have := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hq3_ne2 : q % 3 ≠ 2 := fun hm2 => no_simple_mod3_two hP E ha hqP hq5 hm2
  have hq3_1 : q % 3 = 1 := by omega
  have : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (23 : ZMod q) ^ k
  have hx2048 : x ^ 2048 + 1 = 0 := by
    have h0 : ((23 ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [hk, mul_comm 2048 k, pow_mul] at h0
    simpa [x] using h0
  have hx4096 : x ^ 4096 = 1 := by
    calc x ^ 4096 = (x ^ 2048 + 1) * (x ^ 2048 - 1) + 1 := by ring
      _ = 1 := by rw [hx2048]; ring
  have hx_ne1 : x ^ 2048 ≠ 1 := by
    intro h1
    rw [h1] at hx2048
    have h20 : ((2 : ℕ) : ZMod q) = 0 := by simpa [one_add_one_eq_two] using hx2048
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx4096
    norm_num at hx4096
  have hd4096 : orderOf x ∣ 2 ^ 12 := by
    simpa using (orderOf_dvd_of_pow_eq_one hx4096 : orderOf x ∣ 4096)
  have hnd2048 : ¬ orderOf x ∣ 2 ^ 11 := fun hd =>
    hx_ne1 (orderOf_dvd_iff_pow_eq_one.mp (by simpa using hd))
  obtain ⟨i, hi12, ho_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd4096
  have hi_eq : i = 12 := by
    by_contra hne
    exact hnd2048 (ho_eq ▸ Nat.pow_dvd_pow 2 (by omega))
  have ho4096 : orderOf x = 4096 := by rw [ho_eq, hi_eq]; norm_num
  have hdqm1 : 4096 ∣ q - 1 := by
    rw [← ho4096]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hqgt2 : 2 < q := lt_of_le_of_ne hq.two_le hq2.symm
  omega

private lemma four_pow_add_one_dvd {d m : ℕ} (hodd : Odd m) (hdm : d ∣ m) :
    4 ^ d + 1 ∣ 4 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hdm
  have hk : Odd k := (Nat.odd_mul.mp hodd).2
  have h := hk.nat_add_dvd_pow_add_pow (4 ^ d) 1
  simpa [pow_mul, one_pow] using h

private lemma aurifeuille_id (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      4 ^ (2 * k + 1) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 := by
    have : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  zify [hle]
  have h1 : ((2 : ℤ) ^ (2 * k + 1)) ^ 2 = (4 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by omega, pow_succ]; ring
  nlinarith

private lemma two_pow_mod_three (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma two_pow_mod_five (n : ℕ) :
    2 ^ n % 5 = if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 4 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma no_prime_mod3_of_dvd_seed23 {P : Finset ℕ} {a e p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2)
    (hp : p.Prime) (hp3 : p % 3 = 2) (hp5 : p ≠ 5) (hpd : p ∣ 2 ^ a + 1) : False := by
  obtain ⟨-, S2, -, -, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hpd
    omega
  have hp23 : p ≠ 23 := by rintro rfl; exact twentythree_not_dvd_two_pow_add_one ha hpd
  exact no_simple_mod3_two hP E ha (S2 p hp hp2 (hnz hp23) hpd) hp5 hp3

private lemma aurifeuillian_sieve23 {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2) :
    ∀ d, d ∣ a / 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  intro d hdm
  have hm_odd : Odd (a / 2) := ⟨a / 4, by omega⟩
  have hd_odd : Odd d := by
    obtain ⟨t, ht⟩ := hdm
    rw [ht] at hm_odd
    exact (Nat.odd_mul.mp hm_odd).1
  have ha_eq : 4 ^ (a / 2) + 1 = 2 ^ a + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (a / 2) = a by omega]
  have hdvd_full : 4 ^ d + 1 ∣ 2 ^ a + 1 := by
    rw [← ha_eq]; exact four_pow_add_one_dvd hm_odd hdm
  by_contra hbad
  have hmod8 : d % 8 = 5 ∨ d % 8 = 7 := by
    obtain ⟨t, ht⟩ := hd_odd
    omega
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := hd_odd
  have haur := aurifeuille_id k
  rcases hmod8 with h5 | h7
  · let A := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
    have hAdvd : A ∣ 2 ^ a + 1 := (Dvd.intro_left _ haur).trans hdvd_full
    have hA3 : A % 3 = 2 := by
      have h1 : 2 ^ (2 * k + 1) % 3 = 2 := by
        rw [two_pow_mod_three]; simp [show (2 * k + 1) % 2 = 1 by omega]
      have h2 : 2 ^ (k + 1) % 3 = 2 := by
        rw [two_pow_mod_three]; simp [show (k + 1) % 2 = 1 by omega]
      dsimp only [A]; omega
    have hA5 : A % 5 = 1 := by
      have h1 : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod_five]; simp [show (2 * k + 1) % 4 = 1 by omega]
      have h2 : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod_five]; simp [show (k + 1) % 4 = 3 by omega]
      dsimp only [A]; omega
    obtain ⟨p, hp, hpA, hp3⟩ := exists_prime_mod3 A hA3
    have hp5 : p ≠ 5 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpA; omega
    exact no_prime_mod3_of_dvd_seed23 hP E ha hp hp3 hp5 (hpA.trans hAdvd)
  · let B := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
    have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 := by
      have : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hBdvd : B ∣ 2 ^ a + 1 := (Dvd.intro _ haur).trans hdvd_full
    have hB3 : B % 3 = 2 := by
      have hsum : B + 2 ^ (k + 1) = 2 ^ (2 * k + 1) + 1 := Nat.sub_add_cancel hle
      have h1 : (2 ^ (2 * k + 1) + 1) % 3 = 0 := by
        rw [Nat.add_mod, two_pow_mod_three]; simp [show (2 * k + 1) % 2 = 1 by omega]
      have h2 : 2 ^ (k + 1) % 3 = 1 := by
        rw [two_pow_mod_three]; simp [show (k + 1) % 2 = 0 by omega]
      omega
    have hB5 : B % 5 = 3 := by
      have hsum : B + 2 ^ (k + 1) = 2 ^ (2 * k + 1) + 1 := Nat.sub_add_cancel hle
      have h1 : (2 ^ (2 * k + 1) + 1) % 5 = 4 := by
        rw [Nat.add_mod, two_pow_mod_five]; simp [show (2 * k + 1) % 4 = 3 by omega]
      have h2 : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod_five]; simp [show (k + 1) % 4 = 0 by omega]
      omega
    obtain ⟨p, hp, hpB, hp3⟩ := exists_prime_mod3 B hB3
    have hp5 : p ≠ 5 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpB; omega
    exact no_prime_mod3_of_dvd_seed23 hP E ha hp hp3 hp5 (hpB.trans hBdvd)

private lemma balance_subset_strict_lt23 {P S : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hsub : S ⊆ P) :
    (2 ^ a + 1) * ∏ p ∈ S, (p + 1) < 2 ^ (a + 1) * ∏ p ∈ S, p := by
  have h1 : ∏ p ∈ P, (p + 1) = (∏ p ∈ S, (p + 1)) * ∏ p ∈ P \ S, (p + 1) := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have h2 : ∏ p ∈ P, p = (∏ p ∈ S, p) * ∏ p ∈ P \ S, p := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have hrem_pos : 0 < ∏ p ∈ P \ S, p := Finset.prod_pos fun p hp =>
    (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hrem_le : ∏ p ∈ P \ S, p ≤ ∏ p ∈ P \ S, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hlhs_pos : 0 < (2 ^ a + 1) * ∏ p ∈ S, (p + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  have hstrict : (2 ^ a + 1) * 23 ^ e * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, p) <
      (2 ^ a + 1) * (1 + 23 ^ e) * ((∏ p ∈ S, (p + 1)) * ∏ p ∈ P \ S, (p + 1)) := by
    have ha1 : (2 ^ a + 1) * 23 ^ e * ∏ p ∈ S, (p + 1) <
        (2 ^ a + 1) * (1 + 23 ^ e) * ∏ p ∈ S, (p + 1) := by nlinarith
    have hb1 : (2 ^ a + 1) * (1 + 23 ^ e) * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, p) ≤
        (2 ^ a + 1) * (1 + 23 ^ e) * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, (p + 1)) :=
      Nat.mul_le_mul_left _ hrem_le
    calc (2 ^ a + 1) * 23 ^ e * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, p)
        < (2 ^ a + 1) * (1 + 23 ^ e) * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, p) :=
          Nat.mul_lt_mul_of_pos_right ha1 hrem_pos
      _ ≤ (2 ^ a + 1) * (1 + 23 ^ e) * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, (p + 1)) := hb1
      _ = (2 ^ a + 1) * (1 + 23 ^ e) * ((∏ p ∈ S, (p + 1)) * ∏ p ∈ P \ S, (p + 1)) := by ring
  rw [h1, h2] at E
  have hlt : ((2 ^ a + 1) * ∏ p ∈ S, (p + 1)) * (23 ^ e * ∏ p ∈ P \ S, p) <
      (2 ^ (a + 1) * ∏ p ∈ S, p) * (23 ^ e * ∏ p ∈ P \ S, p) := by
    calc ((2 ^ a + 1) * ∏ p ∈ S, (p + 1)) * (23 ^ e * ∏ p ∈ P \ S, p)
        = (2 ^ a + 1) * 23 ^ e * (∏ p ∈ S, (p + 1)) * (∏ p ∈ P \ S, p) := by ring
      _ < (2 ^ a + 1) * (1 + 23 ^ e) * ((∏ p ∈ S, (p + 1)) * ∏ p ∈ P \ S, (p + 1)) := hstrict
      _ = 2 ^ (a + 1) * 23 ^ e * ((∏ p ∈ S, p) * ∏ p ∈ P \ S, p) := E
      _ = (2 ^ (a + 1) * ∏ p ∈ S, p) * (23 ^ e * ∏ p ∈ P \ S, p) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma divisor_exclusions_and_bounds {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 23 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 23 ^ e * ∏ q ∈ P, q)
    (ha : a % 4 = 2)
    (haur : ∀ d, d ∣ a / 2 → d % 8 = 1 ∨ d % 8 = 3) :
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ), ¬ d ∣ a / 2) ∧
    (a % 16 = 2 → 274 ≤ a) ∧ (a % 16 = 6 → 166 ≤ a) := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) (by norm_num : Nat.Prime 23)) E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h5P : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha)
  have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5 h5P (by norm_num)
  have h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1 :=
    S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (five_dvd_two_pow_add_one ha)
  have hm_odd : Odd (a / 2) := ⟨a / 4, by omega⟩
  have ha_eq : 4 ^ (a / 2) + 1 = 2 ^ a + 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (a / 2) = a by omega]
  have kill_mod3 : ∀ {d q : ℕ}, q.Prime → q % 3 = 2 → q ≠ 5 →
      ((4 : ZMod q) ^ d + 1 = 0) → ¬ d ∣ a / 2 := by
    intro d q hqp hq3 hq5 hzm hd
    have hqd : q ∣ 4 ^ d + 1 := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) q).mp (by push_cast; exact hzm)
    have hqa : q ∣ 2 ^ a + 1 := by rw [← ha_eq]; exact hqd.trans (four_pow_add_one_dvd hm_odd hd)
    exact no_prime_mod3_of_dvd_seed23 hP E ha hqp hq3 hq5 hqa
  have kill_5 : ∀ {d q : ℕ}, q.Prime → q ≠ 2 → q ≠ 23 → 5 ∣ q + 1 →
      ((4 : ZMod q) ^ d + 1 = 0) → ¬ d ∣ a / 2 := by
    intro d q hqp hq2 hq23 h5q hzm hd
    have hqd : q ∣ 4 ^ d + 1 := (ZMod.natCast_eq_zero_iff (4 ^ d + 1) q).mp (by push_cast; exact hzm)
    have hqa : q ∣ 2 ^ a + 1 := by rw [← ha_eq]; exact hqd.trans (four_pow_add_one_dvd hm_odd hd)
    exact h5c q (S2 q hqp hq2 (hnz hq23) hqa) h5q
  have h11 : ¬ 11 ∣ a / 2 := fun hd => by
    have hqd : 397 ∣ 4 ^ 11 + 1 :=
      (ZMod.natCast_eq_zero_iff (4 ^ 11 + 1) 397).mp (by push_cast; reduce_mod_char)
    have hqa : 397 ∣ 2 ^ a + 1 := by rw [← ha_eq]; exact hqd.trans (four_pow_add_one_dvd hm_odd hd)
    have h397 : 397 ∈ P := S2 397 (by norm_num) (by decide) (hnz (by decide)) hqa
    have h199 : 199 ∈ P := S1 199 (by norm_num) (by decide) (hnz (by decide)) 397 h397 (by decide)
    exact h5c 199 h199 (by decide)
  have hno : ∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ), ¬ d ∣ a / 2 := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kill_5 (q := 109) (by norm_num) (by decide) (by decide) (by decide) (by reduce_mod_char)
    · exact h11
    · exact kill_mod3 (q := 137) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_5 (q := 229) (by norm_num) (by decide) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 10169) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 173) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 1181) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 269) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 293) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_5 (q := 1069) (by norm_num) (by decide) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_mod3 (q := 389) (by norm_num) (by decide) (by decide) (by reduce_mod_char)
    · exact kill_5 (q := 58309) (by norm_num) (by decide) (by decide) (by decide) (by reduce_mod_char)
  have hne2 : a ≠ 2 := by
    rintro rfl
    have hsub : ({3, 5} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hlt := balance_subset_strict_lt23 hP E hsub
    norm_num at hlt
  have hne6 : a ≠ 6 := by
    rintro rfl
    have h13P : 13 ∈ P := S2 13 (by norm_num) (by decide) (hnz (by decide)) (by decide)
    have h7P : 7 ∈ P := S1 7 (by norm_num) (by decide) (hnz (by decide)) 13 h13P (by decide)
    have hsub : ({3, 5, 7, 13} : Finset ℕ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hlt := balance_subset_strict_lt23 hP E hsub
    norm_num at hlt
  have h5nd : ¬ 5 ∣ a / 2 := fun h => by have := haur 5 h; omega
  have h7nd : ¬ 7 ∣ a / 2 := fun h => by have := haur 7 h; omega
  refine ⟨hno, fun ha16 => ?_, fun ha16 => ?_⟩
  · by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, a / 2 = 8 * j + 1 := ⟨(a / 2) / 8, by omega⟩
    have hj17 : j < 17 := by omega
    have ha_j : a = 16 * j + 2 := by omega
    interval_cases j
    · exact hne2 ha_j
    · exact hno 9 (by decide) (hj ▸ dvd_rfl)
    · exact hno 17 (by decide) (hj ▸ dvd_rfl)
    · exact h5nd (hj ▸ (by decide : 5 ∣ 25))
    · exact hno 11 (by decide) (hj ▸ (by decide : 11 ∣ 33))
    · exact hno 41 (by decide) (hj ▸ dvd_rfl)
    · exact h7nd (hj ▸ (by decide : 7 ∣ 49))
    · exact hno 19 (by decide) (hj ▸ (by decide : 19 ∣ 57))
    · exact h5nd (hj ▸ (by decide : 5 ∣ 65))
    · exact hno 73 (by decide) (hj ▸ dvd_rfl)
    · exact hno 9 (by decide) (hj ▸ (by decide : 9 ∣ 81))
    · exact hno 89 (by decide) (hj ▸ dvd_rfl)
    · exact hno 97 (by decide) (hj ▸ dvd_rfl)
    · exact h5nd (hj ▸ (by decide : 5 ∣ 105))
    · exact hno 113 (by decide) (hj ▸ dvd_rfl)
    · exact hno 11 (by decide) (hj ▸ (by decide : 11 ∣ 121))
    · exact hno 43 (by decide) (hj ▸ (by decide : 43 ∣ 129))
  · by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, a / 2 = 8 * j + 3 := ⟨(a / 2) / 8, by omega⟩
    have hj10 : j < 10 := by omega
    have ha_j : a = 16 * j + 6 := by omega
    interval_cases j
    · exact hne6 ha_j
    · exact hno 11 (by decide) (hj ▸ dvd_rfl)
    · exact hno 19 (by decide) (hj ▸ dvd_rfl)
    · exact hno 9 (by decide) (hj ▸ (by decide : 9 ∣ 27))
    · exact h5nd (hj ▸ (by decide : 5 ∣ 35))
    · exact hno 43 (by decide) (hj ▸ dvd_rfl)
    · exact hno 17 (by decide) (hj ▸ (by decide : 17 ∣ 51))
    · exact hno 59 (by decide) (hj ▸ dvd_rfl)
    · exact hno 67 (by decide) (hj ▸ dvd_rfl)
    · exact h5nd (hj ▸ (by decide : 5 ∣ 75))

/-- `a % 16 = 2` Aurifeuillian branch with `2048 ∣ v_23(n)`, `12288`-root congruence, and `274 ≤ a`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ n.factorization 23 + 1 → q % 12288 = 1) →
    padicValNat 2 n % 16 = 2 → 274 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    3 ∣ n → 5 ∣ n →
    padicValNat 2 n ≤ A

/-- `a % 16 = 6` Aurifeuillian branch with `2048 ∣ v_23(n)`, `12288`-root congruence, and `166 ≤ a`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23) →
    2048 ∣ n.factorization 23 →
    (∀ q, q.Prime → q ≠ 2 → q ∣ 23 ^ n.factorization 23 + 1 → q % 12288 = 1) →
    padicValNat 2 n % 16 = 6 → 166 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({9, 11, 17, 19, 41, 43, 59, 67, 73, 89, 97, 113} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n / 2) →
    3 ∣ n → 5 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hS he32 _ _ ha4 => ?_⟩
  obtain ⟨hP, E, _⟩ := setup23 hn hS
  obtain ⟨h2048, hroot⟩ := exp2048_and_root_class hP E he32 ha4
  have haur := aurifeuillian_sieve23 hP E ha4
  obtain ⟨hno, hb2, hb6⟩ := divisor_exclusions_and_bounds hP E ha4 haur
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 23) (by norm_num : Nat.Prime 23)) E
  have hnz : ∀ {c : ℕ}, c ≠ 23 → c ∉ ({23} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h5P := S2 5 (by norm_num) (by decide) (hnz (by decide)) (five_dvd_two_pow_add_one ha4)
  have h3P := S1 3 (by norm_num) (by decide) (hnz (by decide)) 5 h5P (by decide)
  have h5n : 5 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h5P).1)
  have h3n : 3 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h3P).1)
  rcases haur (padicValNat 2 n / 2) dvd_rfl with hm1 | hm3
  · have ha16 : padicValNat 2 n % 16 = 2 := by omega
    exact (h1 n hn hS h2048 hroot ha16 (hb2 ha16) haur hno h3n h5n).trans (le_max_left _ _)
  · have ha16 : padicValNat 2 n % 16 = 6 := by omega
    exact (h2 n hn hS h2048 hroot ha16 (hb6 ha16) haur hno h3n h5n).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R3
