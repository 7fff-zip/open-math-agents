import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Each prime at least five may occur at most once across the two prime trees.
The factor five already occurs in the binary tree. This rules out a second
occurrence coming from a prime divisor whose successor is divisible by five.
The ternary tree either uses seven or leaves it available. In each case a
different tree must avoid every prime divisor whose successor contains seven.

Quadratic reciprocity converts these restrictions into sieves on the
exponents. The sieves run over all primes in the indicated residue classes.
For instance, the prime 509 excludes the binary exponent 254 and the prime
569 excludes the ternary exponent 284 even though these pass the respective
finite tables of the parent step. The two remaining tasks ask for bounds
on the exponents that survive.
-/

-- Credit: @davidiach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1
open Erdos1052R2H2R1Helpers

theorem threeNonresidue {p : ℕ} (hp : p.Prime) (hr : p % 12 = 7 ∨ p % 12 = 5) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  suffices h : legendreSym p 3 = -1 by
    have hcast := congrArg (fun z : ℤ => (z : ZMod p)) h
    rw [legendreSym.eq_pow] at hcast
    simpa using hcast
  rcases hr with h7 | h5
  · have h4 : p % 4 = 3 := by omega
    have h3 : (p : ℤ) % 3 = 1 := by omega
    have hswap := legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := p) (by decide) h4
    simp only [Nat.cast_ofNat] at hswap
    rw [hswap, legendreSym.mod 3 p]
    simp only [Nat.cast_ofNat, h3, legendreSym.at_one]
  · have h4 : p % 4 = 1 := by omega
    have h3 : (p : ℤ) % 3 = 2 := by omega
    have hswap := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by decide)
    simp only [Nat.cast_ofNat] at hswap
    rw [← hswap, legendreSym.mod 3 p]
    simp only [Nat.cast_ofNat, h3]
    rw [legendreSym.at_two (by decide)]
    decide

theorem twoNonresidue {p : ℕ} (hp : p.Prime) (hr : p % 8 = 5) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, hr]
    decide
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) h
  rw [legendreSym.eq_pow] at hcast
  simpa using hcast

theorem dividesOddMultiple {p x e : ℕ} (h : (x : ZMod p) ^ (p / 2) = -1)
    (he : ∃ j : ℕ, e = p / 2 * (2 * j + 1)) : p ∣ x ^ e + 1 := by
  obtain ⟨j, rfl⟩ := he
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul, h, pow_succ, pow_mul]
  simp

theorem successorWeight
    {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {b p : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : b ∣ p + 1) : 1 ≤ W b p :=
  (W_prime_ge_one shift hb hb5).trans (W_step_dvd mult shift hp hp5 hd)

theorem zeroWeightExcludes
    {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {b p n : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : b ∣ p + 1) (hn : n ≠ 0) (hw : W b n = 0) :
    ¬ p ∣ n := by
  intro hpn
  have h := successorWeight mult shift hb hb5 hp hp5 hd
  have hle : W b p ≤ W b n := weight_mono_dvd mult hn hpn
  omega

theorem occupiedWeightExcludes
    {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {b p n : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : b ∣ p + 1) (hn : n ≠ 0) (hbN : b ∣ n)
    (hw : W b n ≤ 1) : ¬ p ∣ n := by
  intro hpn
  have hne : b ≠ p := by
    intro heq
    subst p
    have := Nat.dvd_sub hd (dvd_refl b)
    simp at this
    omega
  have hcop := (Nat.coprime_primes hb hp).mpr hne
  have hboth := hcop.mul_dvd_of_dvd_of_dvd hbN hpn
  have hle : W b (b * p) ≤ W b n := weight_mono_dvd mult hn hboth
  rw [mult _ _ _ hb.ne_zero hp.ne_zero] at hle
  have hb1 := W_prime_ge_one shift hb hb5
  have hp1 := successorWeight mult shift hb hb5 hp hp5 hd
  omega

theorem sevenFromThreeDvd
    {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 4 = 2) (h3 : 3 ∣ a) :
    1 ≤ W 7 (2 ^ a + 1) := by
  have hr : a % (2 * 6) = 6 := by omega
  have hd : 13 ∣ 2 ^ a + 1 :=
    (by decide : 13 ∣ 2 ^ 6 + 1).trans (pow_add_one_dvd_of_mod (by decide) hr)
  exact (successorWeight mult shift (by norm_num : Nat.Prime 7) (by decide)
    (by norm_num : Nat.Prime 13) (by decide) (by decide)).trans
    (weight_mono_dvd mult (by positivity) hd)

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 4 = 2 →
    5 ∣ 2 ^ a + 1 → e % 4 ≠ 2 →
    ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    W 7 (3 ^ e + 1) = 0 → e % 6 ≠ 3 → e % 8 ≠ 4 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p % 8 = 5 → 5 ∣ p + 1 →
      ¬ ∃ j : ℕ, a = p / 2 * (2 * j + 1)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → (p % 12 = 7 ∨ p % 12 = 5) → (5 ∣ p + 1 ∨ 7 ∣ p + 1) →
      ¬ ∃ j : ℕ, e = p / 2 * (2 * j + 1)) →
    a ≤ B

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 4 = 2 →
    5 ∣ 2 ^ a + 1 → e % 4 ≠ 2 →
    ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    W 7 (3 ^ e + 1) = 1 → W 7 (2 ^ a + 1) = 0 → ¬ 3 ∣ a →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p % 8 = 5 → (5 ∣ p + 1 ∨ 7 ∣ p + 1) →
      ¬ ∃ j : ℕ, a = p / 2 * (2 * j + 1)) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → (p % 12 = 7 ∨ p % 12 = 5) → 5 ∣ p + 1 →
      ¬ ∃ j : ℕ, e = p / 2 * (2 * j + 1)) →
    a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro hFree hUsed W mult w2 w3 shift e
  obtain ⟨freeBound, hFreeBound⟩ := hFree W mult w2 w3 shift e
  obtain ⟨usedBound, hUsedBound⟩ := hUsed W mult w2 w3 shift e
  refine ⟨max freeBound usedBound, ?_⟩
  intro a he ha h5 he4 ha5 ha7 ha9 ha11 ha13 eTable aTable balance2 balance3 cap
  have fiveCap := cap 5 (by norm_num) (by decide)
  have sevenCap := cap 7 (by norm_num) (by decide)
  have fiveUsed := (W_prime_ge_one shift (by norm_num : Nat.Prime 5) (by decide)).trans
    (weight_mono_dvd mult (by positivity) h5)
  have ternaryFive : W 5 (3 ^ e + 1) = 0 := by omega
  have binaryFive (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : p % 8 = 5)
      (hd : 5 ∣ p + 1) : ¬ ∃ j : ℕ, a = p / 2 * (2 * j + 1) := fun hj =>
    occupiedWeightExcludes mult shift (by norm_num) (by decide) hp hp5 hd (by positivity)
      h5 (by omega) (dividesOddMultiple (twoNonresidue hp hr) hj)
  have ternaryAt (b p : ℕ) (hb : b.Prime) (hb5 : 5 ≤ b) (hz : W b (3 ^ e + 1) = 0)
      (hp : p.Prime) (hp5 : 5 ≤ p) (hr : p % 12 = 7 ∨ p % 12 = 5)
      (hd : b ∣ p + 1) : ¬ ∃ j : ℕ, e = p / 2 * (2 * j + 1) := fun hj =>
    zeroWeightExcludes mult shift hb hb5 hp hp5 hd (by positivity) hz
      (dividesOddMultiple (threeNonresidue hp hr) hj)
  by_cases h7 : W 7 (3 ^ e + 1) = 0
  · apply le_trans _ (le_max_left freeBound usedBound)
    apply hFreeBound a he ha h5 he4 ha5 ha7 ha9 ha11 ha13 eTable aTable balance2 balance3 cap h7
    · intro hr
      have := W7_of_e_mod6 mult shift hr
      omega
    · intro hr
      have := W7_of_e_mod8 mult shift hr
      omega
    · exact binaryFive
    · intro p hp hp5 hr hd
      rcases hd with h | h
      · exact ternaryAt 5 p (by norm_num) (by decide) ternaryFive hp hp5 hr h
      · exact ternaryAt 7 p (by norm_num) (by decide) h7 hp hp5 hr h
  · have ternarySeven : W 7 (3 ^ e + 1) = 1 := by omega
    have binarySeven : W 7 (2 ^ a + 1) = 0 := by omega
    apply le_trans _ (le_max_right freeBound usedBound)
    apply hUsedBound a he ha h5 he4 ha5 ha7 ha9 ha11 ha13 eTable aTable balance2 balance3 cap
      ternarySeven binarySeven
    · intro hd
      have := sevenFromThreeDvd mult shift ha hd
      omega
    · intro p hp hp5 hr hd hj
      rcases hd with h | h
      · exact binaryFive p hp hp5 hr h hj
      · exact zeroWeightExcludes mult shift (by norm_num) (by decide) hp hp5 h (by positivity)
          binarySeven (dividesOddMultiple (twoNonresidue hp hr) hj)
    · exact fun p hp hp5 hr => ternaryAt 5 p (by norm_num) (by decide) ternaryFive hp hp5 hr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1
