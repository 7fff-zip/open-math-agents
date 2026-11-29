import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4

/-!
For a unitary perfect number with exponent of two a, put F = 1 + 2 ^ a.
If F has a divisor d supported on a fixed finite set of primes and F ≤ d ^ 2,
the local valuation estimate bounds d by a constant times a. Comparing
the resulting quadratic bound on F with its exponential growth bounds a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2

/-- For an odd prime p, apply lifting the exponent to
(2 ^ (p - 1)) ^ (2 * a) - 1, a multiple of 1 + 2 ^ a.
The contribution at p = 2 vanishes. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 0 < a →
    (1 + 2 ^ a).factorization p ≤
      (2 ^ (p - 1) - 1).factorization p + a.factorization p

/-- Small primes account for at least half the logarithm of the seed in a
unitary perfect number. The cutoff B is common to all such numbers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let F := 1 + 2 ^ padicValNat 2 n
    ∃ d : ℕ, d ∣ F ∧ F ≤ d ^ 2 ∧ ∀ p ∈ d.primeFactors, p ≤ B

/-- Every divisor supported on primes up to B divides a fixed multiple of a.
The factorial is used only to give one common multiple of the constants
2 ^ (p - 1) - 1. -/
lemma smooth_dvd (h : H1) {B a d : ℕ} (ha : 0 < a)
    (hd : d ∣ 1 + 2 ^ a) (hs : ∀ p ∈ d.primeFactors, p ≤ B) :
    d ∣ (2 ^ B).factorial * a := by
  have hF : (1 + 2 ^ a : ℕ) ≠ 0 := by positivity
  have hd0 := ne_zero_of_dvd_ne_zero hF hd
  have hC := (Nat.factorial_pos (2 ^ B)).ne'
  apply (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hC ha.ne')).mp
  intro p
  by_cases hp : p ∈ d.primeFactors
  · have hprime := (Nat.mem_primeFactors.mp hp).1
    have hpow : 1 < (2 : ℕ) ^ (p - 1) :=
      one_lt_pow₀ (by decide) (by have := hprime.two_le; omega)
    have hpos : 0 < 2 ^ (p - 1) - 1 := by omega
    have hle : (2 : ℕ) ^ (p - 1) ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by decide) (by have := hs p hp; omega)
    have hdC : 2 ^ (p - 1) - 1 ∣ (2 ^ B).factorial :=
      Nat.dvd_factorial hpos (by omega)
    have hc := (Nat.factorization_le_iff_dvd hpos.ne' hC).mpr hdC p
    have hf := (Nat.factorization_le_iff_dvd hd0 hF).mpr hd p
    have hv := h p a hprime ha
    rw [Nat.factorization_mul hC ha.ne', Finsupp.add_apply]
    omega
  · have hz : d.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    rw [hz]
    exact Nat.zero_le _

lemma cube_le_two_pow {a : ℕ} (ha : 10 ≤ a) : a ^ 3 ≤ 2 ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      (10 + (k + 1)) ^ 3 ≤ 2 * (10 + k) ^ 3 := by
        nlinarith only [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3)]
      _ ≤ 2 * 2 ^ (10 + k) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (10 + (k + 1)) := by rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4.H2 := by
  rintro h ⟨B, hB⟩
  let C := (2 ^ B).factorial
  refine ⟨max 10 (C ^ 2), ?_⟩
  intro n hn a ha _ _
  obtain ⟨d, hd, hsize, hs⟩ := hB n hn
  change d ∣ 1 + 2 ^ a at hd
  change 1 + 2 ^ a ≤ d ^ 2 at hsize
  have hda : d ≤ C * a := Nat.le_of_dvd
    (Nat.mul_pos (Nat.factorial_pos _) ha) (smooth_dvd h ha hd hs)
  by_contra! hlarge
  have hca : C ^ 2 < a := lt_of_le_of_lt (le_max_right _ _) hlarge
  have hcub := cube_le_two_pow (le_trans (le_max_left _ _) hlarge.le)
  have hlt : d ^ 2 < a ^ 3 := calc
    d ^ 2 ≤ (C * a) ^ 2 := Nat.pow_le_pow_left hda 2
    _ = C ^ 2 * a ^ 2 := mul_pow _ _ _
    _ < a * a ^ 2 := Nat.mul_lt_mul_of_pos_right hca (pow_pos ha _)
    _ = a ^ 3 := by ring
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2
