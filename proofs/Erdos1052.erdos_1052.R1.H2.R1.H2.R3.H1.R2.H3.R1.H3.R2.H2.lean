import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R2
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes, admissible
-- (every z in S at least 128 and at least S.card + 3, product over S at most 2101/2097).
-- The hypothesis: the single factor 3 of n is supplied by a simple prime w with 6 <= w < 29,
-- that is, 3 divides w + 1.  Then w is 11, 17 or 23.  17 is impossible (9 divides 18, 3 is
-- simple).  For 11 and 23 the weight bound (pressure_bound of the parent file) gives a <= 9, so
-- A = 9 works (the step has a >= 64, so the case is in fact empty).
--
-- A simple prime c has exactly one simple prime p with c | p + 1 (its parent) unless it divides
-- 2^a + 1 or z^e + 1 for a repeated prime z.  A parent p of c is never a second supplier of 3,
-- never has 5 | p + 1 (5 would be a simple prime and 3 | 5 + 1), and c^2 does not divide p + 1.
-- This leaves, for the primes that matter:
--   parent of 13 at least 103;  parent of 7 is 13 or at least 223 (181 has 13 | 182, and 13
--   would be a second parent of 7);  parent of 61 at least 487;  parent of 31 is 61 or at least
--   433;  parent of 127 at least 1777;  parent of 43 at least 601;  parent of 11 is 43 or at
--   least 307;  parent of 23 at least 367.
-- With B(p) = (p + 1)/(p - 1), the bound for the path above a prime, the leaf weights are
--   leaf 7:   (8/7)(14/13) B(103) = 64/51          leaf 31:  (32/31)(62/61) B(487) = 256/243
--   leaf 127: (128/127) B(1777) = 112/111
--   leaf 3:   (4/3)(12/11)(44/43) B(601) = 112/75 for w = 11,  (4/3)(24/23) B(367) for w = 23,
-- and  1025/1024 * (112/75)(64/51)(256/243)(112/111) * 2048/2047 * 2101/2097 = 1.99875... < 2.

namespace OMA.Novnski.SmallSupplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2 (pressure_bound simple_facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

/-- The supplier of 3 is 11 or 23. -/
theorem supplier_small {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hsmall : ∀ c : ℕ, c < 128 → c ∉ S)
    (hw : w ∈ n.primeFactors) (hwS : w ∉ S) (hww : w = 11 ∨ w = 23)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, F2, F3, -, F5⟩ := simple_facts hn hS h2
  have hw2 : w ≠ 2 := by omega
  have hw3 : 3 ∣ w + 1 := by omega
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) (hsmall 3 (by norm_num)) p hp hp2 hpS
      w hw hw2 hwS hd hw3
  have no5 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ¬ 5 ∣ p + 1 := by
    intro p hp hp2 hpS hd
    have h5n : 5 ∈ n.primeFactors :=
      F2 5 (by norm_num) (by norm_num) (hsmall 5 (by norm_num)) p hp hp2 hpS hd
    have h := huniq3 5 h5n (by norm_num) (hsmall 5 (by norm_num)) (by norm_num)
    omega
  have par13 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 13 ∣ p + 1 → 103 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 7 := by omega
    obtain rfl : p = 13 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 13 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 13 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par7 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 7 ∣ p + 1 → p = 13 ∨ 223 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 31 := by omega
    obtain rfl : p = 7 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 7 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 7 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · rcases (by omega : k = 14 ∨ k = 26 ∨ (k ≠ 14 ∧ k ≠ 26)) with rfl | rfl | hk
        · exact absurd (by norm_num : 7 * 7 ∣ 7 * 14 - 1 + 1)
            (F5 7 (by norm_num) (by norm_num) (hsmall 7 (by norm_num)) _ hp hp2 hpS)
        · have h13n : 13 ∈ n.primeFactors :=
            F2 13 (by norm_num) (by norm_num) (hsmall 13 (by norm_num)) _ hp hp2 hpS (by norm_num)
          have h := F3 7 (by norm_num) (by norm_num) (hsmall 7 (by norm_num)) _ hp hp2 hpS 13 h13n
            (by norm_num) (hsmall 13 (by norm_num)) hd' (by norm_num)
          omega
        · interval_cases k <;> first
            | omega
            | exact absurd hpp (by norm_num)
  have par61 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 61 ∣ p + 1 → 487 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 7 := by omega
    obtain rfl : p = 61 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 61 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 61 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par31 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 31 ∣ p + 1 → p = 61 ∨ 433 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 31 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 31 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 31 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par127 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 127 ∣ p + 1 → 1777 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 127 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 127 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 127 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par43 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 43 ∣ p + 1 → 601 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 13 := by omega
    obtain rfl : p = 43 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 43 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 43 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  have par11 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 11 ∣ p + 1 → p = 43 ∨ 307 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 27 := by omega
    obtain rfl : p = 11 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 11 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 11 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · rcases (by omega : k = 22 ∨ (k ≠ 22)) with rfl | hk
        · exact absurd (by norm_num : 11 * 11 ∣ 11 * 22 - 1 + 1)
            (F5 11 (by norm_num) (by norm_num) (hsmall 11 (by norm_num)) _ hp hp2 hpS)
        · interval_cases k <;> first
            | omega
            | exact absurd hpp (by norm_num)
  have par23 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 23 ∣ p + 1 → 367 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    have hd' := hd
    obtain ⟨k, hk⟩ := hd
    have hkb : k ≤ 15 := by omega
    obtain rfl : p = 23 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 23 * k - 1 + 1
    · have h := huniq3 _ hp hp2 hpS h3p
      omega
    · by_cases h5p : 5 ∣ 23 * k - 1 + 1
      · exact no5 _ hp hp2 hpS h5p
      · interval_cases k <;> first
          | omega
          | exact absurd hpp (by norm_num)
  obtain ⟨b3, hb3⟩ : ∃ b3 : ℚ, b3 = if w = 11 then 112 / 75 else 256 / 183 := ⟨_, rfl⟩
  have hb3lo : 4 / 3 ≤ b3 := by
    rw [hb3]
    split_ifs <;> norm_num
  have hb3hi : b3 ≤ 112 / 75 := by
    rw [hb3]
    split_ifs <;> norm_num
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then b3 else if p = 7 then 64 / 51 else if p = 11 then 28 / 25 else if p = 13 then 56 / 51 else if p = 23 then 64 / 61 else if p = 31 then 256 / 243 else if p = 43 then 77 / 75 else if p = 61 then 248 / 243 else if p = 127 then 112 / 111 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have bv3 : β 3 = b3 := by
    rw [hβ]
    norm_num
  have bv7 : β 7 = 64 / 51 := by
    rw [hβ]
    norm_num
  have bv11 : β 11 = 28 / 25 := by
    rw [hβ]
    norm_num
  have bv13 : β 13 = 56 / 51 := by
    rw [hβ]
    norm_num
  have bv23 : β 23 = 64 / 61 := by
    rw [hβ]
    norm_num
  have bv31 : β 31 = 256 / 243 := by
    rw [hβ]
    norm_num
  have bv43 : β 43 = 77 / 75 := by
    rw [hβ]
    norm_num
  have bv61 : β 61 = 248 / 243 := by
    rw [hβ]
    norm_num
  have bv127 : β 127 = 112 / 111 := by
    rw [hβ]
    norm_num
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → p ≠ 11 → p ≠ 13 → p ≠ 23 → p ≠ 31 → p ≠ 43 → p ≠ 61 → p ≠ 127 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h7 h11 h13 h23 h31 h43 h61 h127 => by
      rw [hβ, if_neg h3, if_neg h7, if_neg h11, if_neg h13, if_neg h23, if_neg h31, if_neg h43, if_neg h61, if_neg h127]
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases hsp : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 23 ∨ p = 31 ∨ p = 43 ∨ p = 61 ∨ p = 127
      · rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [bv3]
          constructor <;> norm_num <;> linarith
        · rw [bv7]
          constructor <;> norm_num
        · rw [bv11]
          constructor <;> norm_num
        · rw [bv13]
          constructor <;> norm_num
        · rw [bv23]
          constructor <;> norm_num
        · rw [bv31]
          constructor <;> norm_num
        · rw [bv43]
          constructor <;> norm_num
        · rw [bv61]
          constructor <;> norm_num
        · rw [bv127]
          constructor <;> norm_num
      · rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact ⟨one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c hc _ _ hcp hne => by
      by_cases hsc : c = 3 ∨ c = 7 ∨ c = 11 ∨ c = 13 ∨ c = 23 ∨ c = 31 ∨ c = 43 ∨ c = 61 ∨ c = 127
      · rcases hsc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hpw : p = w := huniq3 p hp hp2 hpS hcp
          rcases hww with h11 | h23
          · rw [hpw, h11, bv11, bv3, hb3, if_pos h11]
            norm_num
          · rw [hpw, h23, bv23, bv3, hb3, if_neg (by omega)]
            norm_num
        · rcases par7 p hp hp2 hpS hcp with rfl | hge
          · rw [bv13, bv7]
            norm_num
          · have hB := B_anti (a := 223) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv7]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 112 / 111 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
            rw [e]
            linarith
        · rcases par11 p hp hp2 hpS hcp with rfl | hge
          · rw [bv43, bv11]
            norm_num
          · have hB := B_anti (a := 307) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv11]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 154 / 153 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((11 : ℕ) : ℚ)) = 12 / 11 := by norm_num
            rw [e]
            linarith
        · have hge := par13 p hp hp2 hpS hcp
          have hB := B_anti (a := 103) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv13]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 52 / 51 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((13 : ℕ) : ℚ)) = 14 / 13 := by norm_num
          rw [e]
          linarith
        · have hge := par23 p hp hp2 hpS hcp
          have hB := B_anti (a := 367) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv23]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 184 / 183 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((23 : ℕ) : ℚ)) = 24 / 23 := by norm_num
          rw [e]
          linarith
        · rcases par31 p hp hp2 hpS hcp with rfl | hge
          · rw [bv61, bv31]
            norm_num
          · have hB := B_anti (a := 433) (b := p) (by norm_num) hge
            rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv31]
            have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 217 / 216 := by
              refine hB.trans ?_
              norm_num
            generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
            have e : (1 + 1 / ((31 : ℕ) : ℚ)) = 32 / 31 := by norm_num
            rw [e]
            linarith
        · have hge := par43 p hp hp2 hpS hcp
          have hB := B_anti (a := 601) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv43]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 301 / 300 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((43 : ℕ) : ℚ)) = 44 / 43 := by norm_num
          rw [e]
          linarith
        · have hge := par61 p hp hp2 hpS hcp
          have hB := B_anti (a := 487) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv61]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 244 / 243 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((61 : ℕ) : ℚ)) = 62 / 61 := by norm_num
          rw [e]
          linarith
        · have hge := par127 p hp hp2 hpS hcp
          have hB := B_anti (a := 1777) (b := p) (by norm_num) hge
          rw [bgen p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), bv127]
          have hB' : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 889 / 888 := by
            refine hB.trans ?_
            norm_num
          generalize ((p : ℚ) + 1) / ((p : ℚ) - 1) = g at hB' ⊢
          have e : (1 + 1 / ((127 : ℕ) : ℚ)) = 128 / 127 := by norm_num
          rw [e]
          linarith
      · exact absurd (bgen c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hne)
    (by
      rw [bv3, bv7, bv31, bv127]
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [bv3, bv7, bv31, bv127] at key
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ
  have hX : L * b3 ≤ 2101 / 2097 * (112 / 75) := mul_le_mul hΛ hb3hi (by linarith) (by norm_num)
  have e : 1025 / 1024 * (L * (b3 * (64 / 51) * (256 / 243) * (112 / 111) * (2048 / 2047))) =
      1025 / 1024 * (64 / 51) * (256 / 243) * (112 / 111) * (2048 / 2047) * (L * b3) := by
    ring
  rw [e] at key
  linarith

end OMA.Novnski.SmallSupplier

open OMA.Novnski.SmallSupplier in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2.H2 := by
  refine ⟨9, ?_⟩
  intro n hn _ S hS hz hΛ _ hw _ _ _ _ _ h64 _ _
  obtain ⟨w, hwn, hwS, hw3, hw6, hw29⟩ := hw
  have hbig : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz' => (hz z hz').2
  have hsmall : ∀ c : ℕ, c < 128 → c ∉ S := fun c hc h => by
    have := (hz c h).1
    omega
  have hwp := Nat.prime_of_mem_primeFactors hwn
  have hcases : w = 11 ∨ w = 17 ∨ w = 23 := by
    clear hwn hwS
    interval_cases w <;> first
      | omega
      | exact absurd hwp (by norm_num)
  rcases hcases with rfl | rfl | rfl
  · exact supplier_small hn hS hsmall hwn hwS (Or.inl rfl) hbig hΛ
  · have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨-, -, -, -, F5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2.simple_facts hn hS h2
    exact absurd (by norm_num : 3 * 3 ∣ 17 + 1)
      (F5 3 Nat.prime_three (by norm_num) (hsmall 3 (by norm_num)) 17 hwn (by norm_num) hwS)
  · exact supplier_small hn hS hsmall hwn hwS (Or.inr rfl) hbig hΛ
