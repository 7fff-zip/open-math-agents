import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-! # Extended forced-prime sieve up to `149` and `5`-exponent exclusions for `H3.R1.H2.R1.H4`

* Proves 9 additional forced-prime sieve exclusions `c ∈ {101, 103, 107, 109, 113, 127, 137, 139, 149}`
  for `padicValNat 2 n` when `padicValNat 2 n % 4 = 2` and `S = {5}`.
* Absorbs `padicValNat 2 n ≤ 2`, so `padicValNat 2 n / 2 ≥ 3` is odd with every prime factor `≥ 131`,
  forcing `262 ≤ padicValNat 2 n` unconditionally (and `302 ≤ padicValNat 2 n` when `¬ 131 ∣ padicValNat 2 n`).
* Isolates `H1` for the six `p % 3 = 2` exclusions `t ∈ {5120, 7168, 29696, 35840, 60416, 94208}`
  on `n.factorization 5`, and splits at `131 ∣ padicValNat 2 n` (`H2`) vs `¬ 131 ∣ padicValNat 2 n` (`H3`).
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 (top_dvd)

theorem ex101 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 404 ≠ 202 := by
  intro cls
  have cls' : a % (4 * 101) = 2 * 101 := cls
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have m809 : 809 ∈ P := seed 809 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 809 m809 (by decide)

theorem ex103 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 412 ≠ 206 := by
  intro cls
  have cls' : a % (4 * 103) = 2 * 103 := cls
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have m41201 : 41201 ∈ P := seed 41201 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 41201 m41201 (by decide)

theorem ex107 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 428 ≠ 214 := by
  intro cls
  have cls' : a % (4 * 107) = 2 * 107 := cls
  obtain ⟨next, seed, unique, _, _, _, _, _⟩ := facts hP (hK5 e) E
  have m857 : 857 ∈ P := seed 857 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m11 : 11 ∈ P := next 11 (by norm_num) (by decide) (by decide) 857 m857 (by decide)
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 857 m857 11 m11 (by decide) (by decide)) (by decide)

theorem ex109 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 436 ≠ 218 := by
  intro cls
  have cls' : a % (4 * 109) = 2 * 109 := cls
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have m5669 : 5669 ∈ P := seed 5669 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 5669 m5669 (by decide)

theorem ex113 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 452 ≠ 226 := by
  intro cls
  have cls' : a % (4 * 113) = 2 * 113 := cls
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have m58309 : 58309 ∈ P := seed 58309 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 7 (by norm_num) (by decide) (by decide) 58309 m58309 (by decide)

theorem ex127 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 508 ≠ 254 := by
  intro cls
  have cls' : a % (4 * 127) = 2 * 127 := cls
  obtain ⟨_, seed, unique, _, _, _, _, _⟩ := facts hP (hK5 e) E
  have m18797 : 18797 ∈ P := seed 18797 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m509 : 509 ∈ P := seed 509 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 18797 m18797 509 m509 (by decide) (by decide)) (by decide)

theorem ex137 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 548 ≠ 274 := by
  intro cls
  have cls' : a % (4 * 137) = 2 * 137 := cls
  obtain ⟨next, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have hd : 189061 ∣ 2 ^ (2 * 137) + 1 := Nat.dvd_of_mod_eq_zero (by
    rw [show 2 * 137 = 137 + 137 from rfl, pow_add, Nat.add_mod, Nat.mul_mod]; norm_num)
  have m189061 : 189061 ∈ P := seed 189061 (by norm_num) (by decide) (by decide) (top_dvd cls' hd)
  have m94531 : 94531 ∈ P := next 94531 (by norm_num) (by decide) (by decide) 189061 m189061 (by decide)
  have m23633 : 23633 ∈ P := next 23633 (by norm_num) (by decide) (by decide) 94531 m94531 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 23633 m23633 (by decide)

theorem ex139 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 556 ≠ 278 := by
  intro cls
  have cls' : a % (4 * 139) = 2 * 139 := cls
  obtain ⟨_, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have hd : 557 ∣ 2 ^ (2 * 139) + 1 := Nat.dvd_of_mod_eq_zero (by
    rw [show 2 * 139 = 139 + 139 from rfl, pow_add, Nat.add_mod, Nat.mul_mod]; norm_num)
  have m557 : 557 ∈ P := seed 557 (by norm_num) (by decide) (by decide) (top_dvd cls' hd)
  exact square 3 (by norm_num) (by decide) (by decide) 557 m557 (by decide)

theorem ex149 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 596 ≠ 298 := by
  intro cls
  have cls' : a % (4 * 149) = 2 * 149 := cls
  obtain ⟨next, seed, _, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have hd : 1789 ∣ 2 ^ (2 * 149) + 1 := Nat.dvd_of_mod_eq_zero (by
    rw [show 2 * 149 = 149 + 149 from rfl, pow_add, Nat.add_mod, Nat.mul_mod]; norm_num)
  have m1789 : 1789 ∈ P := seed 1789 (by norm_num) (by decide) (by decide) (top_dvd cls' hd)
  have m179 : 179 ∈ P := next 179 (by norm_num) (by decide) (by decide) 1789 m1789 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 179 m179 (by decide)

theorem sieve_ext {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (h4 : padicValNat 2 n % 4 = 2) :
    ∀ c ∈ ({101, 103, 107, 109, 113, 127, 137, 139, 149} : Finset ℕ), ¬ c ∣ padicValNat 2 n := by
  obtain ⟨hP, _, E⟩ := setup hn hs
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rintro ⟨k, hk⟩; exact ex101 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex103 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex107 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex109 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex113 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex127 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex137 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex139 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex149 hP E (by omega)

set_option maxRecDepth 100000 in
lemma odd_prime_lt_151 (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hlt : q < 151) :
    q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 131 ∨
    q ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ) ∨
    q ∈ ({101, 103, 107, 109, 113, 127, 137, 139, 149} : Finset ℕ) := by
  have hfin : ∀ x : Fin 151, x.val.Prime → x.val ≠ 2 →
      x.val = 3 ∨ x.val = 5 ∨ x.val = 11 ∨ x.val = 131 ∨
      x.val ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ) ∨
      x.val ∈ ({101, 103, 107, 109, 113, 127, 137, 139, 149} : Finset ℕ) := by decide
  exact hfin ⟨q, hlt⟩ hqp hq2

def H1 : Prop :=
  ∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ (t * (2 * k + 1)) ∧ p % 3 = 2

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    (∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
      n.factorization 5 ≠ t * (2 * k + 1)) →
    padicValNat 2 n % 4 = 2 → 262 ≤ padicValNat 2 n → 131 ∣ padicValNat 2 n →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    (∀ c ∈ ({101, 103, 107, 109, 113, 127, 137, 139, 149} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    (¬ 3 ∣ padicValNat 2 n ∧ ¬ 5 ∣ padicValNat 2 n ∧ ¬ 11 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    (∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
      n.factorization 5 ≠ t * (2 * k + 1)) →
    padicValNat 2 n % 4 = 2 → 302 ≤ padicValNat 2 n → ¬ 131 ∣ padicValNat 2 n →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    (∀ c ∈ ({101, 103, 107, 109, 113, 127, 137, 139, 149} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    (¬ 3 ∣ padicValNat 2 n ∧ ¬ 5 ∣ padicValNat 2 n ∧ ¬ 11 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
  rintro h1 ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨2 + A2 + A3, ?_⟩
  intro n hn hs h283 heven hres h1024 h4096 h16384 h65536 hmod4 hsv h3511
  by_cases ha3 : 3 ≤ padicValNat 2 n
  · have hsv2 := sieve_ext hn hs hmod4
    have ht_excl : ∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
        n.factorization 5 ≠ t * (2 * k + 1) := by
      intro t ht k hk
      obtain ⟨p, hp, hp2, hdiv, hmod3⟩ := h1 t ht k
      rw [← hk] at hdiv
      have := hres p hp hp2 hdiv
      omega
    let m := padicValNat 2 n / 2
    have hm_eq : padicValNat 2 n = 2 * m := by omega
    have hm_ge3 : 3 ≤ m := by omega
    have hm_odd : m % 2 = 1 := by omega
    let q := m.minFac
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqa : q ∣ padicValNat 2 n := hqm.trans ⟨2, by omega⟩
    have hq2 : q ≠ 2 := by
      intro hq_eq2
      rw [hq_eq2] at hqm
      omega
    have hq_le_m : q ≤ m := Nat.le_of_dvd (by omega) hqm
    have hq_ge131 : 131 ≤ q ∧ (¬ 131 ∣ padicValNat 2 n → 151 ≤ q) := by
      refine ⟨?_, ?_⟩
      · by_contra hlt131
        rcases odd_prime_lt_151 q hqp hq2 (by omega) with heq | heq | heq | heq | hm1 | hm2
        · exact h3511.1 (heq ▸ hqa)
        · exact h3511.2.1 (heq ▸ hqa)
        · exact h3511.2.2 (heq ▸ hqa)
        · omega
        · exact hsv q hm1 hqa
        · exact hsv2 q hm2 hqa
      · intro hnd131
        by_contra hlt151
        rcases odd_prime_lt_151 q hqp hq2 (by omega) with heq | heq | heq | heq | hm1 | hm2
        · exact h3511.1 (heq ▸ hqa)
        · exact h3511.2.1 (heq ▸ hqa)
        · exact h3511.2.2 (heq ▸ hqa)
        · exact hnd131 (heq ▸ hqa)
        · exact hsv q hm1 hqa
        · exact hsv2 q hm2 hqa
    by_cases hd131 : 131 ∣ padicValNat 2 n
    · have ha262 : 262 ≤ padicValNat 2 n := by
        have := hq_ge131.1
        omega
      have := h2 n hn hs h283 heven hres h1024 h4096 h16384 h65536 ht_excl hmod4 ha262 hd131 hsv hsv2 h3511
      omega
    · have ha302 : 302 ≤ padicValNat 2 n := by
        have := hq_ge131.2 hd131
        omega
      have := h3 n hn hs h283 heven hres h1024 h4096 h16384 h65536 ht_excl hmod4 ha302 hd131 hsv hsv2 h3511
      omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
