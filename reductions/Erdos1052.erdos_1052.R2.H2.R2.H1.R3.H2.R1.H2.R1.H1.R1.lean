import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
Mod-16 residue classification and small-exponent elimination for the cross-branch
Aurifeuillean case where 5 divides L = 2^(2k + 1) + 1 - 2^(k + 1).

When 5 divides L and a prime p >= 13 divides L / 5, the self-contained arithmetic
theorem H1 eliminates k = 1 (L / 5 = 1) and k = 2 (L / 5 = 5), enforces k >= 5
(hence a >= 22), proves coprimality of L and M, establishes (L / 5) mod 8 = 5 and
M mod 8 = 1, and splits into two exact mod-16 residue classes:
1. H2: a mod 16 = 6 (k mod 4 = 1, a >= 22), with M mod 5 = 3, L mod 3 = 2, M mod 3 = 1.
2. H3: a mod 16 = 10 (k mod 4 = 2, a >= 26), with M mod 5 = 1, L mod 3 = 1, M mod 3 = 2.

In both branches, main additionally deduces from 5 dividing 2^a + 1 and the unitary
perfect equation that 5 divides c or belongs to S.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

theorem five_dvd_core_or_mem_S {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha6 : 6 ≤ a) (ha42 : a % 4 = 2)
    (hSprime : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q) :
    5 ∣ c ∨ 5 ∈ S := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    simp at hc_odd
  have h2_ndvd_c : ¬ 2 ∣ c := fun h => by obtain ⟨m, hm⟩ := hc_odd; omega
  have h2_nmem_c : 2 ∉ c.primeFactors := fun h => h2_ndvd_c (Nat.dvd_of_mem_primeFactors h)
  have hc_fac2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c
  have h2a_ne0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have ha_ne0 : a ≠ 0 := by omega
  have hb_pf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a_ne0 hc_ne0, Nat.primeFactors_pow 2 ha_ne0,
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a_ne0 hc_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hc_fac2, add_zero]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
    rw [hb_pf, Finset.prod_insert h2_nmem_c, hb_fac2]
  rw [hu] at heq
  have ha_eq : a = 4 * (a / 4) + 2 := by omega
  have h5_dvd : 5 ∣ 2 ^ a + 1 := by
    rw [ha_eq]
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.five_dvd_pow_four_mul_add_two
      (a / 4)
  have h5p : Nat.Prime 5 := by norm_num
  have h5_lhs : 5 ∣ (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    have h5_12a : 5 ∣ 1 + 2 ^ a := by rwa [add_comm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5_12a _) _
  rw [heq] at h5_lhs
  rcases h5p.dvd_mul.mp h5_lhs with h5_2b | h5_prod
  · rcases h5p.dvd_mul.mp h5_2b with h5_2 | h5_b
    · omega
    · rcases h5p.dvd_mul.mp h5_b with h5_2a | h5_c
      · have h5_2' : 5 ∣ 2 := h5p.dvd_of_dvd_pow h5_2a
        omega
      · exact Or.inl h5_c
  · obtain ⟨q, hqS, h5q⟩ := (h5p.prime.dvd_finsetProd_iff id).mp h5_prod
    have hqp : q.Prime := (hSprime q hqS).1
    rcases (Nat.dvd_prime hqp).mp h5q with h1 | hq5
    · omega
    · exact Or.inr (hq5 ▸ hqS)

/-- Self-contained Aurifeuillean residue and base-case elimination theorem when 5 divides L
and a prime p >= 13 divides L / 5. -/
def H1 : Prop :=
  ∀ k p : ℕ, 1 ≤ k → p.Prime → 13 ≤ p →
    let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
    let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
    5 ∣ L → p ∣ L / 5 →
    5 ≤ k ∧ Nat.Coprime L M ∧ (L / 5) % 8 = 5 ∧ M % 8 = 1 ∧
    ((k % 4 = 1 ∧ M % 5 = 3 ∧ L % 3 = 2 ∧ M % 3 = 1) ∨
      (k % 4 = 2 ∧ 6 ≤ k ∧ M % 5 = 1 ∧ L % 3 = 1 ∧ M % 3 = 2))

/-- Residue branch a mod 16 = 6 (k mod 4 = 1, a >= 22): 5 divides c or lies in S, L and M are
coprime with (L / 5) mod 8 = 5, M mod 8 = 1, M mod 5 = 3, L mod 3 = 2, and M mod 3 = 1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B211 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      22 ≤ a → a % 16 = 6 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (5 ∣ c ∨ 5 ∈ S) →
      Nat.Coprime L M → (L / 5) % 8 = 5 → M % 8 = 1 →
      M % 5 = 3 → L % 3 = 2 → M % 3 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ L → p ∣ L / 5 → r ∣ M →
      min p r ≤ B211

/-- Residue branch a mod 16 = 10 (k mod 4 = 2, a >= 26): 5 divides c or lies in S, L and M are
coprime with (L / 5) mod 8 = 5, M mod 8 = 1, M mod 5 = 1, L mod 3 = 1, and M mod 3 = 2. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B212 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      let L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
      let M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
      26 ≤ a → a % 16 = 10 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (5 ∣ c ∨ 5 ∈ S) →
      Nat.Coprime L M → (L / 5) % 8 = 5 → M % 8 = 1 →
      M % 5 = 1 → L % 3 = 1 → M % 3 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 → p ∈ S → r ∈ S → p ≠ r →
      13 ≤ p → 13 ≤ r → 5 ∣ L → p ∣ L / 5 → r ∣ M →
      min p r ≤ B212

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow
  obtain ⟨B211, hB211⟩ := h2 c hc_odd hc_pow
  obtain ⟨B212, hB212⟩ := h3 c hc_odd hc_pow
  refine ⟨max B211 B212, fun a S => ?_⟩
  dsimp only
  intro ha6 hS4 hSub hSprime heq ha42 p r hp hr hp4 hr4 hpS hrS hne hp13 hr13 h5L hpL hrM
  have hk1 : 1 ≤ a / 4 := by omega
  obtain ⟨hk5, hCop, hL5_8, hM8, hbranch⟩ := h1 (a / 4) p hk1 hp hp13 h5L hpL
  have h5_or : 5 ∣ c ∨ 5 ∈ S := five_dvd_core_or_mem_S hc_odd ha6 ha42 hSprime heq
  rcases hbranch with ⟨hk4, hM5, hL3, hM3⟩ | ⟨hk4, hk6, hM5, hL3, hM3⟩
  · have ha22 : 22 ≤ a := by omega
    have ha16 : a % 16 = 6 := by omega
    exact (hB211 a S ha22 ha16 hS4 hSub hSprime heq h5_or hCop hL5_8 hM8 hM5 hL3 hM3
      p r hp hr hp4 hr4 hpS hrS hne hp13 hr13 h5L hpL hrM).trans (le_max_left B211 B212)
  · have ha26 : 26 ≤ a := by omega
    have ha16 : a % 16 = 10 := by omega
    exact (hB212 a S ha26 ha16 hS4 hSub hSprime heq h5_or hCop hL5_8 hM8 hM5 hL3 hM3
      p r hp hr hp4 hr4 hpS hrS hne hp13 hr13 h5L hpL hrM).trans (le_max_right B211 B212)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1
