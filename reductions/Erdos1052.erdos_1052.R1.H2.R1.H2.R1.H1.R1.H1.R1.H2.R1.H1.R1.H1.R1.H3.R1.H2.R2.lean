import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

-- Credit: @FeralDrak

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2

/-- The branch with exactly four factors of two in the exponent. The pairs give
half-periods for 2 modulo the corresponding excluded small primes. -/
def H1 : Prop :=
  ∀ q ∈ Finset.Ico 25000 47162223, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card → q ∈ S → 64 ≤ a → a % 32 = 16 →
    (∀ t ∈ ([(48, 193), (112, 449), (272, 5441), (496, 5953), (656, 7873), (688, 2753),
      (1168, 4673), (1328, 15937), (1520, 12161), (1744, 6977), (3664, 14657)] : List (ℕ × ℕ)), a % (2 * t.1) ≠ t.1) → a ≤ A

/-- The branch with at least six factors of two in the exponent. -/
def H2 : Prop :=
  ∀ q ∈ Finset.Ico 25000 47162223, ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n →
    (126943 ∣ n → 126943 ^ 2 ∣ n) → (131071 ∣ n → 131071 ^ 2 ∣ n) →
    31653 / 31652 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 298 →
    (∀ r : ℕ, r.Prime → r ∣ n → ¬ r ^ 2 ∣ n → r < 68378 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ r = 3967 ∨
        r = 8191 ∨ r = 16381) →
    2 ≤ S.card → q ∈ S → 64 ≤ a → 64 ∣ a →
    (∀ t ∈ ([(192, 769), (832, 3329), (1472, 11777), (1984, 7937), (3520, 14081),
      (896, 10753), (1152, 18433), (1920, 7681), (2432, 19457), (3328, 13313), (3072, 12289)] : List (ℕ × ℕ)), a % (2 * t.1) ≠ t.1) → a ≤ A

lemma dvd_shift_of_residue {d p : ℕ} (h : (2 : ZMod p) ^ d + 1 = 0) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact h

set_option maxHeartbeats 2000000 in
lemma low_certificates : ∀ t ∈ ([(48, 193), (112, 449), (272, 5441), (496, 5953), (656, 7873), (688, 2753),
      (1168, 4673), (1328, 15937), (1520, 12161), (1744, 6977), (3664, 14657)] : List (ℕ × ℕ)),
    t.2.Prime ∧ t.2 ≠ 2 ∧ t.2 < 25000 ∧ t.2 ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381] : List ℕ) ∧
      t.2 ∣ 2 ^ t.1 + 1 := by
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by norm_num, by decide, by decide, by decide, dvd_shift_of_residue (by reduce_mod_char)⟩

set_option maxHeartbeats 2000000 in
lemma high_certificates : ∀ t ∈ ([(192, 769), (832, 3329), (1472, 11777), (1984, 7937), (3520, 14081),
      (896, 10753), (1152, 18433), (1920, 7681), (2432, 19457), (3328, 13313), (3072, 12289)] : List (ℕ × ℕ)),
    t.2.Prime ∧ t.2 ≠ 2 ∧ t.2 < 25000 ∧ t.2 ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381] : List ℕ) ∧
      t.2 ∣ 2 ^ t.1 + 1 := by
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    exact ⟨by norm_num, by decide, by decide, by decide, dvd_shift_of_residue (by reduce_mod_char)⟩

lemma odd_multiple_shift_dvd {a d : ℕ} (h : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have decomp := Nat.mod_add_div a (2 * d)
  rw [h] at decomp
  have ha : a = d * (2 * (a / (2 * d)) + 1) := by
    calc
      a = d + 2 * d * (a / (2 * d)) := decomp.symm
      _ = _ := by ring
  have ho : Odd (2 * (a / (2 * d)) + 1) := ⟨_, rfl⟩
  rw [ha, pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ d) 1

lemma odd_divisor_of_two_shift {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2 ^ padicValNat 2 n + 1) : p ∣ n := by
  have h2 : 2 ∣ n := by
    simpa only [pow_one] using
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) hn.2.ne').mpr ha
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hshift := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    Nat.factorization_def n Nat.prime_two] at hshift
  exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left
    ((show p ∣ 1 + 2 ^ padicValNat 2 n by simpa only [Nat.add_comm] using hd).trans hshift)

lemma sieve_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n)
    (small : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 25000 → p ∣ n → p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381] : List ℕ))
    {t : ℕ × ℕ}
    (cert : t.2.Prime ∧ t.2 ≠ 2 ∧ t.2 < 25000 ∧ t.2 ∉ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381] : List ℕ) ∧
      t.2 ∣ 2 ^ t.1 + 1) : padicValNat 2 n % (2 * t.1) ≠ t.1 := by
  obtain ⟨hp, hp2, hlt, hexcl, hd⟩ := cert
  intro hmod
  exact hexcl (small _ hp hp2 hlt
    (odd_divisor_of_two_shift hn ha hp hp2 (hd.trans (odd_multiple_shift_dvd hmod))))

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 q hq
  obtain ⟨A, lower⟩ := h1 q hq
  obtain ⟨B, upper⟩ := h2 q hq
  refine ⟨max A B, ?_⟩
  intro n hn hodd S hmem hsize hprod _ d3 d5 d7 d19 hN h16 h32 d31 d223 d607 d3967
    ha hthin hfloor d8191 nd7933 d16381 nd19423 h126943 h131071 hgap hcard hsmall htwo hqS
  have small (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 25000) (hd : p ∣ n) :
      p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381] : List ℕ) := by
    have hsq : ¬ p ^ 2 ∣ n := fun h => (not_le_of_gt hlt) (hfloor p ((hmem p).mpr ⟨hp, hp2, h⟩))
    simpa only [List.mem_cons, List.mem_nil_iff, or_false] using
      hsmall p hp hd hsq (hlt.trans (by decide : 25000 < 68378))
  have ha_pos : 1 ≤ padicValNat 2 n := (by decide : 1 ≤ 48).trans ha
  have no48 := sieve_residue hn ha_pos small
    (low_certificates (48, 193) (by simp))
  have h64 : 64 ≤ padicValNat 2 n := by
    change padicValNat 2 n % 96 ≠ 48 at no48
    clear * - h16 ha no48
    omega
  by_cases hlo : padicValNat 2 n % 32 = 16
  · exact (lower n hn hodd S hmem hsize hprod d3 d5 d7 d19 hN d31 d223 d607 d3967 hthin hfloor
      d8191 nd7933 d16381 nd19423 h126943 h131071 hgap hcard hsmall htwo hqS h64 hlo
      (fun t ht => sieve_residue hn ha_pos small (low_certificates t ht))).trans (le_max_left A B)
  · have hdiv : 64 ∣ padicValNat 2 n := by
      clear * - h16 h32 hlo
      omega
    exact (upper n hn hodd S hmem hsize hprod d3 d5 d7 d19 hN d31 d223 d607 d3967 hthin hfloor
      d8191 nd7933 d16381 nd19423 h126943 h131071 hgap hcard hsmall htwo hqS h64 hdiv
      (fun t ht => sieve_residue hn ha_pos small (high_certificates t ht))).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2
