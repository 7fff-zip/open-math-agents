import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2
-- Credit: @ALavault

/-!
# 17-Adic Source Decomposition of `17 ∈ S` in the `a = 4 (mod 8)` Branch

Orthogonally to R1 (which splits `v_17(n)` 2-adically) and R2 (which splits `q mod 9` by parity),
we analyze where the second factor of `17` in `17 ^ 2 ∣ n` comes from in the unitary divisor
balance `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`:

1. We prove unconditionally that for `a % 8 = 4`, `17 ^ 2 ∣ 2 ^ a + 1 ↔ 17 ∣ a` (`a % 136 = 68`).
2. `H1` (`17 ∣ a`, pure binary `17 ^ 2` source): since `354689` is prime, `354689 ∣ 1 + 2 ^ 68`,
   and `354689 % 9 = 8 ≠ q % 9`, we prove unconditionally that `354689 ∈ S` with
   `Even (n.factorization 354689)`, forcing `{17, 354689} ⊆ S`.
3. When `¬ 17 ∣ a` (`17 ‖ 2 ^ a + 1`), we prove unconditionally that some odd prime
   `w ∈ n.primeFactors` (`w ≠ 2`, `w ≠ 3`, `w ≠ 17`) satisfies `17 ∣ 1 + w ^ n.factorization w`,
   splitting into:
   - `H2` (simple odd 17-supplier `w ∉ S`, `n.factorization w = 1`, `34 ∣ w + 1`): either
     `w = q` with `101 ≤ q`, or `w ≠ q` with `w % 3 = 1` and `w = 67 ∨ 271 ≤ w`;
   - `H3` (repeated odd 17-supplier `w ∈ S \ {17}`): `{17, w} ⊆ S`, `17 ∣ 1 + w ^ n.factorization w`,
     and `w % 3 = 2 → Even (n.factorization w)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos)

lemma pow16_mul34_mod289 : ∀ j : ℕ, 16 ^ (34 * j) % 289 = 1
  | 0 => by norm_num
  | j + 1 => by
    rw [show 34 * (j + 1) = 34 * j + 34 by ring, pow_add, Nat.mul_mod, pow16_mul34_mod289 j]
    norm_num

lemma mod_eight_mul_odd {a d : ℕ} (ha : a % 8 = 4) (hd : Odd d) (hda : d ∣ a) :
    a % (2 * (4 * d)) = 4 * d := by
  obtain ⟨k, hk⟩ : ∃ k, a = 4 * (2 * k + 1) := ⟨a / 8, by omega⟩
  have hcop : Nat.Coprime d 4 := (Nat.coprime_two_left.mpr hd).symm.pow_right 2
  obtain ⟨b, hb⟩ := hcop.dvd_of_dvd_mul_left (hk ▸ hda)
  have hbo : Odd b := by
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ho
    · have : 2 ∣ 2 * k + 1 := hb ▸ dvd_mul_of_dvd_right ⟨c, by ring⟩ d
      omega
    · exact ho
  obtain ⟨c, rfl⟩ := hbo
  have ha_eq : a = (2 * (4 * d)) * c + (4 * d) := by rw [hk, hb]; ring
  have hdpos : 0 < d := by have := Nat.odd_iff.mp hd; omega
  rw [ha_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma sq17_dvd_two_pow_add_one_iff {a : ℕ} (ha : a % 8 = 4) :
    17 ^ 2 ∣ 2 ^ a + 1 ↔ 17 ∣ a := by
  constructor
  · intro h289
    obtain ⟨u, rfl, huo⟩ : ∃ u, a = 4 * u ∧ u % 2 = 1 := ⟨a / 4, by omega, by omega⟩
    have hpow : 2 ^ (4 * u) = 16 ^ u := by rw [pow_mul]; norm_num
    have hm1 : 16 ^ u % 289 = 16 ^ (u % 34) % 289 := by
      conv_lhs => rw [← Nat.div_add_mod u 34]
      rw [pow_add, Nat.mul_mod, pow16_mul34_mod289, one_mul, Nat.mod_mod]
    let r : ℕ := (u % 34) / 2
    have hr_lt : r < 17 := by dsimp [r]; omega
    have hu_eq : u % 34 = 2 * r + 1 := by dsimp [r]; omega
    have hmod : (16 ^ (2 * r + 1) + 1) % 289 = 0 := by
      have hd : (2 ^ (4 * u) + 1) % 289 = 0 := Nat.mod_eq_zero_of_dvd h289
      rw [hpow, Nat.add_mod, hm1, hu_eq, ← Nat.add_mod] at hd
      exact hd
    have hr8 : r = 8 := by
      interval_cases r <;> first | rfl | (norm_num at hmod)
    have hu34 : u % 34 = 17 := by omega
    omega
  · intro h17a
    have hm := mod_eight_mul_odd ha (by decide : Odd 17) h17a
    have hdiv : 1 + 2 ^ 68 ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul hm
    exact (by norm_num : 17 ^ 2 ∣ 2 ^ 68 + 1).trans (by simpa [add_comm] using hdiv)

lemma even_fact_of_mem_S_mod3 {n q z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq1 : n.factorization q = 1)
    (hquniq : ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q)
    (hzS : z ∈ S) (hz3 : z % 3 = 2) : Even (n.factorization z) := by
  obtain ⟨hzp, _, hzsq⟩ := (hS z).mp hzS
  have hzpf : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by decide)).trans hzsq, hn.2.ne'⟩
  have hge2 : 2 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  rcases Nat.even_or_odd (n.factorization z) with hev | hodd
  · exact hev
  · have hzq : z = q := hquniq z hzpf hz3 (Nat.odd_iff.mp hodd)
    subst hzq
    omega

lemma simple_supplier_bounds {w q : ℕ} (hwp : w.Prime) (hw2 : w ≠ 2) (hw3 : w ≠ 3)
    (h17 : 17 ∣ 1 + w) (hwq_mod : w ≠ q → w % 3 ≠ 2) (hq3 : q % 3 = 2) :
    (w = q ∧ 101 ≤ q ∧ 34 ∣ q + 1) ∨
      (w ≠ q ∧ w % 3 = 1 ∧ 34 ∣ w + 1 ∧ (w = 67 ∨ 271 ≤ w)) := by
  have h2w : 2 ∣ w + 1 := by
    obtain ⟨k, hk⟩ := hwp.odd_of_ne_two hw2
    exact ⟨k + 1, by omega⟩
  have h34 : 34 ∣ w + 1 := by
    have h17' : 17 ∣ w + 1 := by simpa [add_comm] using h17
    omega
  by_cases hwq : w = q
  · left
    subst hwq
    refine ⟨rfl, ?_, h34⟩
    by_contra hlt
    obtain ⟨k, hk⟩ := h34
    have hk3 : k < 3 := by omega
    obtain rfl : w = 34 * k - 1 := by omega
    interval_cases k
    · omega
    · norm_num at hwp
    · omega
  · right
    have hw_not0 : w % 3 ≠ 0 := fun h0 =>
      hw3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hwp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hw_not2 : w % 3 ≠ 2 := hwq_mod hwq
    have hw1 : w % 3 = 1 := by omega
    refine ⟨hwq, hw1, h34, ?_⟩
    by_contra hbad
    push Not at hbad
    obtain ⟨hne67, hlt271⟩ := hbad
    obtain ⟨k, hk⟩ := h34
    have hk8 : k < 8 := by omega
    obtain rfl : w = 34 * k - 1 := by omega
    interval_cases k <;> first | omega | (norm_num at hwp)

/-- Pure binary `17 ^ 2` source (`17 ∣ a`, `a % 136 = 68`), forcing `354689 ∈ S`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 136 = 68 →
    17 ∈ S → 354689 ∈ S → Even (n.factorization 17) → Even (n.factorization 354689) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- Mixed `17` source (`¬ 17 ∣ a`) with a simple odd supplier `w ∉ S` (`34 ∣ w + 1`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → ¬ 17 ∣ padicValNat 2 n →
    17 ∈ S → Even (n.factorization 17) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      ∃ w ∈ n.primeFactors, w ∉ S ∧ n.factorization w = 1 ∧
        ((w = q ∧ 101 ≤ q ∧ 34 ∣ q + 1) ∨
          (w ≠ q ∧ w % 3 = 1 ∧ 34 ∣ w + 1 ∧ (w = 67 ∨ 271 ≤ w)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

/-- Mixed `17` source (`¬ 17 ∣ a`) with a repeated odd supplier `w ∈ S \ {17}`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 8 = 4 → ¬ 17 ∣ padicValNat 2 n →
    17 ∈ S → Even (n.factorization 17) →
    (∃ w ∈ S, w ≠ 17 ∧ 17 ∣ 1 + w ^ n.factorization w ∧
      (w % 3 = 2 → Even (n.factorization w))) →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hcard hna he3 _ hqpkg hsrc _ _ ha8 h17S
  obtain ⟨q, hqpf, hq3, hq9, hq1, hquniq, hex_c, hall_c, _, _, hpar, hqnd⟩ := hqpkg
  have hev17 : Even (n.factorization 17) :=
    even_fact_of_mem_S_mod3 hn hS hq1 hquniq h17S (by decide)
  by_cases h17a : 17 ∣ padicValNat 2 n
  · have hm68 : padicValNat 2 n % (2 * 68) = 68 :=
      mod_eight_mul_odd ha8 (by decide : Odd 17) h17a
    have hdiv68 : 1 + 2 ^ 68 ∣ 1 + 2 ^ padicValNat 2 n := one_add_pow_dvd_of_odd_mul hm68
    have hd354 : 354689 ∣ 2 ^ padicValNat 2 n + 1 :=
      (by norm_num : 354689 ∣ 1 + 2 ^ 68).trans (by simpa [add_comm] using hdiv68)
    have h354_or : 354689 = q ∨ 354689 ∈ S :=
      hall_c 354689 (by norm_num) (by decide) hd354
    have h354S : 354689 ∈ S := h354_or.resolve_left (by rintro rfl; exact hq9 (by decide))
    have hev354 : Even (n.factorization 354689) :=
      even_fact_of_mem_S_mod3 hn hS hq1 hquniq h354S (by decide)
    exact (h1 n hn S hS hcard hna he3 hm68 h17S h354S hev17 hev354
      ⟨q, hqpf, hq3, hq9, hq1, hquniq, hall_c, hpar, hqnd⟩ hsrc).trans
      (le_max_left _ _)
  · have hnot289 : ¬ 17 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 :=
      mt (sq17_dvd_two_pow_add_one_iff ha8).mp h17a
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2pf : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
    have h289prod : 17 ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [prod_eq_two_mul hn]
      exact Dvd.dvd.mul_left ((hS 17).mp h17S).2.2 2
    rw [← Finset.mul_prod_erase _ _ h2pf, fact2_eq n] at h289prod
    have h17_2 : 17 ∣ 1 + 2 ^ padicValNat 2 n :=
      (by norm_num : 17 ∣ 1 + 2 ^ 4).trans (one_add_pow_dvd_of_odd_mul ha8)
    obtain ⟨m, hm⟩ := h17_2
    have hnot17m : ¬ 17 ∣ m := fun hm17 => hnot289 (by
      rw [add_comm, hm, pow_two]
      exact mul_dvd_mul_left 17 hm17)
    rw [hm, pow_two, mul_assoc] at h289prod
    have h17rest : 17 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      ((by norm_num : Nat.Prime 17).dvd_mul.mp
        ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 17)).mp h289prod)).resolve_left hnot17m
    obtain ⟨w, hwe, h17w⟩ :=
      (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 17).prime _).mp h17rest
    have hwpf : w ∈ n.primeFactors := Finset.mem_of_mem_erase hwe
    have hw2 : w ≠ 2 := Finset.ne_of_mem_erase hwe
    have hwp : w.Prime := Nat.prime_of_mem_primeFactors hwpf
    have hw3 : w ≠ 3 := by
      rintro rfl
      rw [he3, pow_one] at h17w
      omega
    have hw17 : w ≠ 17 := by
      rintro rfl
      have hpos := fact_pos hwpf
      have hd17 : 17 ∣ 17 ^ n.factorization 17 := dvd_pow_self 17 (by omega)
      have : 17 ∣ 1 := (Nat.dvd_add_right hd17).mp (by rw [add_comm]; exact h17w)
      omega
    by_cases hwS : w ∈ S
    · have hwmod3 : w % 3 = 2 → Even (n.factorization w) :=
        fun hm3 => even_fact_of_mem_S_mod3 hn hS hq1 hquniq hwS hm3
      exact (h3 n hn S hS hcard hna he3 ha8 h17a h17S hev17 ⟨w, hwS, hw17, h17w, hwmod3⟩
        ⟨q, hqpf, hq3, hq9, hq1, hquniq, hex_c, hall_c, hpar, hqnd⟩ hsrc).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · have hnot_sq : ¬ w ^ 2 ∣ n := fun hsq => hwS ((hS w).mpr ⟨hwp, hw2, hsq⟩)
      have hlt2 : n.factorization w < 2 :=
        not_le.mp (mt (hwp.pow_dvd_iff_le_factorization hn0).mpr hnot_sq)
      have hge1 : 1 ≤ n.factorization w := fact_pos hwpf
      have hfw1 : n.factorization w = 1 := by omega
      have h17w1 : 17 ∣ 1 + w := by rwa [hfw1, pow_one] at h17w
      have hwq_mod : w ≠ q → w % 3 ≠ 2 := fun hne hm2 =>
        hne (hquniq w hwpf hm2 (by omega))
      have hbounds := simple_supplier_bounds hwp hw2 hw3 h17w1 hwq_mod hq3
      exact (h2 n hn S hS hcard hna he3 ha8 h17a h17S hev17
        ⟨q, hqpf, hq3, hq9, hq1, hquniq, hex_c, hall_c, hpar, hqnd,
          ⟨w, hwpf, hwS, hfw1, hbounds⟩⟩ hsrc).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R3
