import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1
-- Credit: @rudyschnare-tech
--
-- The seed prime p divides (3^64+1)/2 = P = 1716841910146256242328924544641, and P is prime:
-- Lucas certificate below (P - 1 = 2^7 * 5 * 17 * 41 * 193 * 21523361 * 926510094425921, witness 6;
-- 926510094425921 - 1 = 2^6 * 5 * 17 * 41 * 193 * 21523361, witness 7), with the modular powers
-- computed by square-and-multiply in the kernel. Hence p = P, and the step splits on the parity
-- of v_P(n):
--   H1: v_P(n) odd. Then 1 + P = 2 * 3 * 7^2 * 19 * 37 * 43 * 127 * 547 * 883 * 2269 * 2521 * 550554229
--       divides 1 + P^v_P(n), a unitary factor of 2n, so 7 is a repeated prime (7 ∈ S) and
--       19, 37, 43, 127, 547, 883, 2269, 2521, 550554229 all divide n.
--   H2: v_P(n) even, hence at least 2, so P itself is a repeated prime (P ∈ S).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

-- Case v_P(n) odd for P = (3^64+1)/2 = 1716841910146256242328924544641 (prime, certified below).
-- Then 1 + P = 2 * 3 * 7^2 * 19 * 37 * 43 * 127 * 547 * 883 * 2269 * 2521 * 550554229 divides 2n,
-- so 7 is a repeated prime (7 ∈ S) and the other odd primes of 1 + P divide n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 64 * u) →
    1716841910146256242328924544641 ∣ n →
    Odd (n.factorization 1716841910146256242328924544641) →
    7 ∈ S →
    (∀ r ∈ ({19, 37, 43, 127, 547, 883, 2269, 2521, 550554229} : Finset ℕ), r ∣ n) →
    padicValNat 2 n ≤ A

-- Case v_P(n) even (so v_P(n) >= 2): P itself is a repeated prime, P ∈ S.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    ((padicValNat 2 n % 6 = 3 ∧ 9 ∣ 2 ^ padicValNat 2 n + 1) ∨
      (padicValNat 2 n % 6 ≠ 3 ∧ ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ q % 3 = 2 ∧ n.factorization q % 2 = 1)) →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 64 * u) →
    1716841910146256242328924544641 ∈ S →
    Even (n.factorization 1716841910146256242328924544641) →
    padicValNat 2 n ≤ A

-- Square-and-multiply modular exponentiation, specified for any function with its recursion.
theorem pm_spec_gen (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (h0 : ∀ b e, f 0 b e = 1 % m)
    (hs : ∀ k b e, f (k + 1) b e = if e = 0 then 1 % m else
      if e % 2 = 1 then f k (b * b % m) (e / 2) * b % m else f k (b * b % m) (e / 2)) :
    ∀ fuel b e, e < 2 ^ fuel → f fuel b e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e h
    have he : e = 0 := by simpa using h
    subst he
    rw [h0, pow_zero]
  | succ k ih =>
    intro b e h
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    rw [hs]
    by_cases he : e = 0
    · subst he
      rw [if_pos rfl, pow_zero]
    · rw [if_neg he, ih (b * b % m) (e / 2) h2, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
        congr 2
        omega
      · rw [if_neg ho]
        congr 2
        omega

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ) (hl : ∀ r ∈ l, r.Prime)
    (h : q ∣ l.prod) : q ∈ l := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp h
  have := (Nat.prime_dvd_prime_iff_eq hq (hl a ha)).mp hqa
  exact this ▸ ha

-- Lucas primality test, with the modular powers evaluated by square-and-multiply.
theorem prime_of_cert (p a : ℕ) (l : List ℕ) (hp : 2 ≤ p) (hfuel : p - 1 < 2 ^ 128)
    (hl : ∀ r ∈ l, r.Prime) (hprod : l.prod = p - 1)
    (hc : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a (p - 1) == 1 &&
      l.all (fun q => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2))
        128 a ((p - 1) / q) != 1)) = true) : p.Prime := by
  have hspec := pm_spec_gen p (fun fuel => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % p)
        (fun _ ih b e => if e = 0 then 1 % p else
          if e % 2 = 1 then ih (b * b % p) (e / 2) * b % p else ih (b * b % p) (e / 2)) fuel)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [hspec 128 a (p - 1) hfuel] at h1
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · intro q hq hqd
    have hmem : q ∈ l := mem_of_dvd_prod hq l hl (hprod ▸ hqd)
    have hne := h2 q hmem
    rw [bne_iff_ne] at hne
    have hlt : (p - 1) / q < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [hspec 128 a _ hlt] at hne
    intro hcontra
    apply hne
    rw [← Nat.cast_pow] at hcontra
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).mp
      (by rw [hcontra, Nat.cast_one])
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)

theorem prime_21523361 : Nat.Prime 21523361 := by norm_num

set_option maxRecDepth 100000 in
theorem prime_926510094425921 : Nat.Prime 926510094425921 := by
  refine prime_of_cert 926510094425921 7 [2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_21523361 | norm_num

set_option maxRecDepth 100000 in
-- P = (3^64+1)/2 is prime: P - 1 = 2^7 * 5 * 17 * 41 * 193 * 21523361 * 926510094425921, witness 6.
theorem prime_P : Nat.Prime 1716841910146256242328924544641 := by
  refine prime_of_cert 1716841910146256242328924544641 6
    [2, 2, 2, 2, 2, 2, 2, 5, 17, 41, 193, 21523361, 926510094425921]
    (by norm_num) (by norm_num) ?_ (by norm_num) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_21523361 | exact prime_926510094425921 | norm_num

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard h3S ht3 ht5 ht7 hz hmod hseed
  obtain ⟨u, p, hu, hv3, -, hp, hpn, -, -, -, hpP, -, -, -⟩ := hseed
  have hPeq : (3 ^ 64 + 1) / 2 = 1716841910146256242328924544641 := by norm_num
  rw [hPeq] at hpP
  have hpe : p = 1716841910146256242328924544641 :=
    (Nat.prime_dvd_prime_iff_eq hp prime_P).mp hpP
  subst hpe
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hprod
  have hmem : 1716841910146256242328924544641 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hdvd2 : 1 + 1716841910146256242328924544641 ^
      n.factorization 1716841910146256242328924544641 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem
  by_cases hodd : Odd (n.factorization 1716841910146256242328924544641)
  · have h1P : 1 + 1716841910146256242328924544641 ∣ 1 + 1716841910146256242328924544641 ^
        n.factorization 1716841910146256242328924544641 := by
      have h := hodd.nat_add_dvd_pow_add_pow 1 1716841910146256242328924544641
      rwa [one_pow] at h
    have hdiv : ∀ r : ℕ, r ∣ 1 + 1716841910146256242328924544641 → Nat.Coprime r 2 → r ∣ n := by
      intro r hr hc
      exact hc.dvd_of_dvd_mul_left (hr.trans (h1P.trans hdvd2))
    have h49 : 7 ^ 2 ∣ n := hdiv (7 ^ 2) (by norm_num) (by decide)
    have h7S : 7 ∈ S := (hS 7).mpr ⟨by norm_num, by norm_num, h49⟩
    refine le_trans (hA1 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod ⟨u, hu, hv3⟩ hpn hodd h7S ?_)
      (le_max_left _ _)
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hdiv _ (by norm_num) (by decide)
  · have heven : Even (n.factorization 1716841910146256242328924544641) :=
      Nat.not_odd_iff_even.mp hodd
    have hpos : 0 < n.factorization 1716841910146256242328924544641 :=
      Nat.Prime.factorization_pos_of_dvd hp hn0 hpn
    have hf2 : 2 ≤ n.factorization 1716841910146256242328924544641 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hsq : 1716841910146256242328924544641 ^ 2 ∣ n :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr hf2
    have hPS : 1716841910146256242328924544641 ∈ S := (hS _).mpr ⟨hp, by norm_num, hsq⟩
    exact le_trans (hA2 n hn S hS hcard h3S ht3 ht5 ht7 hz hmod ⟨u, hu, hv3⟩ hPS heven)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
