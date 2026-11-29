import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1

/-! For the extra supplier of 113 or 1501720415371049, distinguish suppliers outside the
four known repeated odd primes from the four possible directed edges inside that set.
Each internal edge forces its own exponent class and at least one further squared prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1 (modular_chain)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

private theorem minus_one_class {b q e h d : ℕ} (hd : h < d)
    (ord : orderOf (b : ZMod q) = d) (half : (b : ZMod q) ^ h = -1) :
    q ∣ 1 + b ^ e ↔ e % d = h := by
  have finiteOrder : IsOfFinOrder (b : ZMod q) := orderOf_pos_iff.mp (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  have shift : 1 + (b : ZMod q) ^ e = 0 ↔ (b : ZMod q) ^ e = (b : ZMod q) ^ h := by
    rw [half]
    constructor <;> intro eq <;> linear_combination eq
  rw [shift, finiteOrder.pow_inj_mod, ord, Nat.mod_eq_of_lt hd]

private theorem edge_17_113 (e : ℕ) :
    113 ∣ 1 + 17 ^ e ↔ e % 112 = 56 := by
  apply minus_one_class (by decide)
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact modular_chain _ 17 _ 1 (by decide +kernel)
    · intro p hp divides
      have factors : (112 : ℕ) = 2 ^ 4 * 7 := by decide
      rw [factors] at divides
      simp only [Nat.Prime.dvd_mul hp] at divides
      rcases divides with divides | divides
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow divides)
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 112 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 109 (by decide +kernel)) (by decide)
  · exact (modular_chain _ 17 _ 112 (by decide +kernel)).trans (by decide)

private theorem edge_17_1501720415371049 (e : ℕ) :
    1501720415371049 ∣ 1 + 17 ^ e ↔ e % 1501720415371048 = 750860207685524 := by
  apply minus_one_class (by decide)
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact modular_chain _ 17 _ 1 (by decide +kernel)
    · intro p hp divides
      have factors : (1501720415371048 : ℕ) = 2 ^ 3 * 47 * 79 * 587 * 3209 * 26839 := by decide
      rw [factors] at divides
      simp only [Nat.Prime.dvd_mul hp, or_assoc] at divides
      rcases divides with divides | divides | divides | divides | divides | divides
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow divides)
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 1501720415371048 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 794438145915866 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 79)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 1214035664798501 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 587)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 1193184703966843 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3209)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 960462952321732 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 26839)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 17 _ 1218360162975403 (by decide +kernel)) (by decide)
  · exact (modular_chain _ 17 _ 1501720415371048 (by decide +kernel)).trans (by decide)

private theorem edge_113_1501720415371049 (e : ℕ) :
    1501720415371049 ∣ 1 + 113 ^ e ↔ e % 750860207685524 = 375430103842762 := by
  apply minus_one_class (by decide)
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact modular_chain _ 113 _ 1 (by decide +kernel)
    · intro p hp divides
      have factors : (750860207685524 : ℕ) = 2 ^ 2 * 47 * 79 * 587 * 3209 * 26839 := by decide
      rw [factors] at divides
      simp only [Nat.Prime.dvd_mul hp, or_assoc] at divides
      rcases divides with divides | divides | divides | divides | divides | divides
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow divides)
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 1501720415371048 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 47)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 1306885770904263 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 79)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 947451911294350 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 587)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 1165608852606024 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3209)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 197427959185798 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 26839)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 113 _ 1111102669029617 (by decide +kernel)) (by decide)
  · exact (modular_chain _ 113 _ 1501720415371048 (by decide +kernel)).trans (by decide)

private theorem edge_1501720415371049_113 (e : ℕ) :
    113 ∣ 1 + 1501720415371049 ^ e ↔ e % 56 = 28 := by
  apply minus_one_class (by decide)
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · exact modular_chain _ 1501720415371049 _ 1 (by decide +kernel)
    · intro p hp divides
      have factors : (56 : ℕ) = 2 ^ 3 * 7 := by decide
      rw [factors] at divides
      simp only [Nat.Prime.dvd_mul hp] at divides
      rcases divides with divides | divides
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow divides)
        exact ne_of_eq_of_ne (modular_chain _ 1501720415371049 _ 112 (by decide +kernel)) (by decide)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp divides
        exact ne_of_eq_of_ne (modular_chain _ 1501720415371049 _ 106 (by decide +kernel)) (by decide)
  · exact (modular_chain _ 1501720415371049 _ 112 (by decide +kernel)).trans (by decide)

private theorem source_divisor {n r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (cop : d.Coprime 2) (hd : d ∣ 1 + r ^ n.factorization r) :
    d ∣ n := cop.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hr hd)

private theorem forced_prime {n r p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (pp : p.Prime) (cop : p.Coprime 2)
    (exp : n.factorization r % (2 * k) = k) (hd : p ∣ 1 + r ^ k) :
    p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pp, source_divisor hn hr cop (hd.trans (one_add_pow_dvd_of_odd_mul exp)), hn.2.ne'⟩

private theorem simple_or_repeated {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) :
    p ∈ S ∨ n.factorization p = 1 := by
  obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dvd
  by_cases one : n.factorization p = 1
  · exact Or.inr one
  · exact Or.inl ((hS p).mpr ⟨pr, p2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem repeated_mod_three {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (simple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (res : p % 3 = 2) : p ∈ S := by
  refine (simple_or_repeated hn hS hp p2).resolve_right ?_
  intro h
  have := simple p hp p2 h
  omega

theorem from_seventeen_small {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (hr : 17 ∈ n.primeFactors) (h : n.factorization 17 % 112 = 56) :
    18913 ∈ S ∨ 7 ∈ S := by
  have p := forced_prime (p := 18913) (k := 8) hn hr (by norm_num) (by decide) (by omega) (by decide)
  rcases simple_or_repeated hn hS p (by decide) with done | one
  · exact Or.inl done
  · right
    apply (hS 7).mpr
    refine ⟨by decide, by decide, source_divisor hn p (by decide) ?_⟩
    rw [one]
    decide

theorem from_seventeen_large {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (simple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hr : 17 ∈ n.primeFactors) (h : n.factorization 17 % 1501720415371048 = 750860207685524) :
    41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S := by
  have p := forced_prime (p := 41761) (k := 4) hn hr (by norm_num) (by decide) (by omega) (by decide)
  rcases simple_or_repeated hn hS p (by decide) with done | one
  · exact Or.inl done
  right
  have v := forced_prime (p := 19) (k := 1) hn p (by decide) (by decide) (by omega) (by decide)
  rcases simple_or_repeated hn hS v (by decide) with done | one'
  · exact Or.inl done
  right
  exact repeated_mod_three hn hS simple
    (forced_prime (p := 5) (k := 1) hn v (by decide) (by decide) (by omega) (by decide)) (by decide) (by decide)

theorem from_small {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (simple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hr : 113 ∈ n.primeFactors) (h : n.factorization 113 % 750860207685524 = 375430103842762) :
    5 ∈ S ∧ 1277 ∈ S := by
  constructor <;> apply repeated_mod_three hn hS simple _ (by decide) (by decide)
  · exact forced_prime (k := 2) hn hr (by decide) (by decide) (by omega) (by decide)
  · exact forced_prime (k := 2) hn hr (by norm_num) (by decide) (by omega) (by decide)

theorem from_large {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (simple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hr : 1501720415371049 ∈ n.primeFactors) (h : n.factorization 1501720415371049 % 56 = 28) :
    41 ∈ S :=
  repeated_mod_three hn hS simple
    (forced_prime (p := 41) (k := 4) hn hr (by decide) (by decide) (by omega) (by decide))
    (by decide) (by decide)

/-- Every extra supplier either comes from outside the known four odd primes,
or its exact exponent class forces a specified additional repeated prime. -/
theorem supplier_cases {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (simple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (supplier : ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧
      ((r ≠ 113 ∧ 113 ∣ 1 + r ^ n.factorization r) ∨
       (r ≠ 1501720415371049 ∧ 1501720415371049 ∣ 1 + r ^ n.factorization r))) :
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧ r ≠ 17 ∧ r ≠ 113 ∧ r ≠ 1501720415371049 ∧
      (113 ∣ 1 + r ^ n.factorization r ∨ 1501720415371049 ∣ 1 + r ^ n.factorization r)) ∨
    ((n.factorization 17 % 112 = 56 ∧ (18913 ∈ S ∨ 7 ∈ S)) ∨
     (n.factorization 17 % 1501720415371048 = 750860207685524 ∧ (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S)) ∨
     (n.factorization 113 % 750860207685524 = 375430103842762 ∧ 5 ∈ S ∧ 1277 ∈ S) ∨
     (n.factorization 1501720415371049 % 56 = 28 ∧ 41 ∈ S)) := by
  obtain ⟨r, hr, r2, rcore, edge⟩ := supplier
  by_cases r17 : r = 17
  · subst r
    right
    rcases edge with ⟨_, dvd⟩ | ⟨_, dvd⟩
    · have h := (edge_17_113 _).mp dvd
      exact Or.inl ⟨h, from_seventeen_small hn hS hr h⟩
    · have h := (edge_17_1501720415371049 _).mp dvd
      exact Or.inr (Or.inl ⟨h, from_seventeen_large hn hS simple hr h⟩)
  by_cases r113 : r = 113
  · subst r
    rcases edge with ⟨ne, _⟩ | ⟨_, dvd⟩
    · exact (ne rfl).elim
    · have h := (edge_113_1501720415371049 _).mp dvd
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, from_small hn hS simple hr h⟩)))
  by_cases rLarge : r = 1501720415371049
  · subst r
    rcases edge with ⟨_, dvd⟩ | ⟨ne, _⟩
    · have h := (edge_1501720415371049_113 _).mp dvd
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, from_large hn hS simple hr h⟩)))
    · exact (ne rfl).elim
  exact Or.inl ⟨r, hr, r2, rcore, r17, r113, rLarge, edge.imp And.right And.right⟩

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049∈S →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 354689 ∧ r ≠ 17 ∧ r ≠ 113 ∧ r ≠ 1501720415371049 ∧
      (113 ∣ 1 + r ^ n.factorization r ∨ 1501720415371049 ∣ 1 + r ^ n.factorization r)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    n.factorization 354689 % 8 = 4 → 113 ∈ S →
    1501720415371049∈S →
    ((n.factorization 17 % 112 = 56 ∧ (18913 ∈ S ∨ 7 ∈ S)) ∨
     (n.factorization 17 % 1501720415371048 = 750860207685524 ∧ (41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S)) ∨
     (n.factorization 113 % 750860207685524 = 375430103842762 ∧ 5 ∈ S ∧ 1277 ∈ S) ∨
     (n.factorization 1501720415371049 % 56 = 28 ∧ 41 ∈ S)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1.H1 := by
  rintro ⟨A, boundOutside⟩ ⟨B, boundInside⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he small large supplier
  rcases supplier_cases hn hS simple supplier with outside | inside
  · exact (boundOutside n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he small large outside).trans (le_max_left A B)
  · exact (boundInside n hn S hS hcard hfail h3 heven hmin simple hpar seed cardpar sources binary h17 d17 sq count stage he small large inside).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H2_R1_H1_R1
