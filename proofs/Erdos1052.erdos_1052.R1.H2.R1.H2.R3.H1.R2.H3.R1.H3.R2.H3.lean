import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H3.R1.H3.R2
-- Credit: @novnski
--
-- Notation: n unitary perfect, a = padicValNat 2 n, S the set of repeated odd primes, admissible
-- (every z in S at least 128 and at least S.card + 3, product over S at most 2101/2097).
-- The hypothesis: the single factor 3 of n is supplied by a simple prime w with 29 <= w < 113,
-- that is, 3 divides w + 1.  Then w is one of 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, and each
-- case ends (A = 9 works; the step has a >= 64, so the case is in fact empty).
--
-- * 53, 71, 89, 107: 9 divides w + 1, but 3 is simple.
-- * 29, 59: 5 divides w + 1, so 5 is a simple prime of n, and 3 divides 5 + 1: two suppliers of 3.
-- * 101: 17 divides 102, so 17 is a simple prime of n, and 9 divides 17 + 1.
-- * 41, 83: w supplies 3 and 7.  In the weight bound (pressure_bound of the parent file) the
--   leaves 3 and 7 carry (4/3) r and (8/7) r with r = (w + 1)/(w - 1) <= 21/20, and
--     1025/1024 * (7/5)(6/5)(16/15)(64/63) * 2048/2047 * 2101/2097 < 2.
-- * 47: a simple prime p with 47 | p + 1 is at least 751 (93, 187, 375, 469, 657 are composite,
--   and 281, 563 would be second suppliers of 3).  So the leaf 3 carries at most
--   (4/3)(48/47)(752/750), and
--     1025/1024 * (4/3)(48/47)(752/750) * (4/3)(16/15)(64/63) * 2048/2047 * 2101/2097 < 2.

namespace OMA.Novnski.Supplier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2 (pressure_bound simple_facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

/-- The supplier of 3 also supplies 7 and is at least 41 (in the step: 41 or 83). -/
theorem supplier_three_seven {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S) (h7S : 7 ∉ S)
    (hw : w ∈ n.primeFactors) (hw2 : w ≠ 2) (hwS : w ∉ S) (hw3 : 3 ∣ w + 1) (hw7 : 7 ∣ w + 1)
    (hw41 : 41 ≤ w) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, -, F3, -, -⟩ := simple_facts hn hS h2
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS w hw hw2 hwS hd hw3
  have huniq7 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 7 ∣ p + 1 → p = w :=
    fun p hp hp2 hpS hd => F3 7 (by norm_num) (by norm_num) h7S p hp hp2 hpS w hw hw2 hwS hd hw7
  obtain ⟨r, hr⟩ : ∃ r : ℚ, r = ((w : ℚ) + 1) / ((w : ℚ) - 1) := ⟨_, rfl⟩
  have hr1 : r ≤ 21 / 20 := by
    rw [hr]
    have h := B_anti (a := 41) (b := w) (by norm_num) hw41
    norm_num at h ⊢
    linarith
  have hr0 : 1 ≤ r := by
    rw [hr]
    have hq1 : (41 : ℚ) ≤ w := by exact_mod_cast hw41
    rw [le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * r else
      if p = 7 then 8 / 7 * r else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * r := by rw [hβ, if_pos rfl]
  have b7 : β 7 = 8 / 7 * r := by rw [hβ, if_neg (by norm_num), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h h' => by rw [hβ, if_neg h, if_neg h']
  have hw3ne : w ≠ 3 := by omega
  have hw7ne : w ≠ 7 := by omega
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3]
        constructor
        · norm_num
          linarith
        · norm_num
          linarith
      · by_cases h' : p = 7
        · rw [h', b7]
          constructor
          · norm_num
            linarith
          · norm_num
            linarith
        · rw [bgen p h h']
          exact ⟨one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpw : p = w := huniq3 p hp hp2 hpS hcp
        rw [hpw, bgen w hw3ne hw7ne, b3, ← hr]
        norm_num
      · by_cases h' : c = 7
        · rw [h'] at hcp ⊢
          have hpw : p = w := huniq7 p hp hp2 hpS hcp
          rw [hpw, bgen w hw3ne hw7ne, b7, ← hr]
          norm_num
        · exact absurd (bgen c h h') hne)
    (by
      rw [b3, b7, b31, b127]
      refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  have hΛ0 : (0 : ℚ) ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_nonneg fun z hz => by
      have h3z : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hbig z hz
      have hs0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith) (by linarith)
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ hΛ0
  have hrr : r * r ≤ 441 / 400 := by nlinarith
  have hX : L * (r * r) ≤ 2101 / 2097 * (441 / 400) :=
    mul_le_mul hΛ hrr (by nlinarith) (by norm_num)
  have e : 1025 / 1024 * (L * (4 / 3 * r * (8 / 7 * r) * (16 / 15) * (64 / 63) * (2048 / 2047))) =
      1025 / 1024 * (4 / 3) * (8 / 7) * (16 / 15) * (64 / 63) * (2048 / 2047) * (L * (r * r)) := by
    ring
  rw [e] at key
  linarith

/-- The supplier of 3 is 47. -/
theorem supplier_47 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3S : 3 ∉ S)
    (hw : 47 ∈ n.primeFactors) (hwS : 47 ∉ S) (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, -, F3, -, -⟩ := simple_facts hn hS h2
  have huniq3 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 3 ∣ p + 1 → p = 47 :=
    fun p hp hp2 hpS hd => F3 3 Nat.prime_three (by norm_num) h3S p hp hp2 hpS 47 hw (by norm_num)
      hwS hd (by norm_num)
  have hparent : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → 47 ∣ p + 1 → 751 ≤ p := by
    intro p hp hp2 hpS hd
    by_contra hlt
    obtain ⟨k, hk⟩ := hd
    have hk15 : k ≤ 15 := by omega
    obtain rfl : p = 47 * k - 1 := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3p : 3 ∣ 47 * k - 1 + 1
    · exact absurd (huniq3 _ hp hp2 hpS h3p) (by omega)
    · interval_cases k <;> first
        | omega
        | exact absurd hpp (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℚ, b = 6016 / 5875 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * b else
      if p = 47 then b else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * b := by rw [hβ, if_pos rfl]
  have b47 : β 47 = b := by rw [hβ, if_neg (by norm_num), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 47 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h h' => by rw [hβ, if_neg h, if_neg h']
  have b7 : β 7 = 4 / 3 := by
    rw [bgen 7 (by norm_num) (by norm_num)]
    norm_num
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num)]
    norm_num
  have key := pressure_bound hn hS hbig hm β
    (fun p hp _ _ => by
      by_cases h : p = 3
      · rw [h, b3, hb]
        constructor <;> norm_num
      · by_cases h' : p = 47
        · rw [h', b47, hb]
          constructor <;> norm_num
        · rw [bgen p h h']
          exact ⟨one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩)
    (fun p hp hp2 hpS c _ _ _ hcp hne => by
      by_cases h : c = 3
      · rw [h] at hcp ⊢
        have hpw : p = 47 := huniq3 p hp hp2 hpS hcp
        rw [hpw, b47, b3]
        norm_num
      · by_cases h' : c = 47
        · rw [h'] at hcp ⊢
          have hp751 : 751 ≤ p := hparent p hp hp2 hpS hcp
          have hB := B_anti (a := 751) (b := p) (by norm_num) hp751
          rw [bgen p (by omega) (by omega), b47, hb]
          norm_num at hB ⊢
          linarith
        · exact absurd (bgen c h h') hne)
    (by
      rw [b3, b7, b31, b127, hb]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127, hb] at key
  generalize (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) = L at key hΛ
  linarith

end OMA.Novnski.Supplier

open OMA.Novnski.Supplier in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2.H3 := by
  refine ⟨9, ?_⟩
  intro n hn _ S hS hz hΛ _ hw _ _ _ _ _ h64 _ _
  obtain ⟨w, hwn, hwS, hw3, hw29, hw113⟩ := hw
  have hbig : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz' => (hz z hz').2
  have hsmall : ∀ c : ℕ, c < 128 → c ∉ S := fun c hc h => by
    have := (hz c h).1
    omega
  have h3S := hsmall 3 (by norm_num)
  have h5S := hsmall 5 (by norm_num)
  have h7S := hsmall 7 (by norm_num)
  have h17S := hsmall 17 (by norm_num)
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨-, F2, F3, -, F5⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H3_R2.simple_facts hn hS h2
  have hwp := Nat.prime_of_mem_primeFactors hwn
  have hcases : w = 29 ∨ w = 41 ∨ w = 47 ∨ w = 53 ∨ w = 59 ∨ w = 71 ∨ w = 83 ∨ w = 89 ∨
      w = 101 ∨ w = 107 := by
    clear hwn hwS F2 F3 F5
    interval_cases w <;> first
      | omega
      | exact absurd hwp (by norm_num)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 29: 5 divides 30 and 3 divides 6
    have h5n : 5 ∈ n.primeFactors :=
      F2 5 (by norm_num) (by norm_num) h5S 29 hwn (by norm_num) hwS (by norm_num)
    exact absurd (F3 3 Nat.prime_three (by norm_num) h3S 29 hwn (by norm_num) hwS 5 h5n
      (by norm_num) h5S (by norm_num) (by norm_num)) (by norm_num)
  · exact supplier_three_seven hn hS h3S h7S hwn (by norm_num) hwS (by norm_num) (by norm_num)
      (by norm_num) hbig hΛ
  · exact supplier_47 hn hS h3S hwn hwS hbig hΛ
  · exact absurd (by norm_num : 3 * 3 ∣ 53 + 1)
      (F5 3 Nat.prime_three (by norm_num) h3S 53 hwn (by norm_num) hwS)
  · have h5n : 5 ∈ n.primeFactors :=
      F2 5 (by norm_num) (by norm_num) h5S 59 hwn (by norm_num) hwS (by norm_num)
    exact absurd (F3 3 Nat.prime_three (by norm_num) h3S 59 hwn (by norm_num) hwS 5 h5n
      (by norm_num) h5S (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (by norm_num : 3 * 3 ∣ 71 + 1)
      (F5 3 Nat.prime_three (by norm_num) h3S 71 hwn (by norm_num) hwS)
  · exact supplier_three_seven hn hS h3S h7S hwn (by norm_num) hwS (by norm_num) (by norm_num)
      (by norm_num) hbig hΛ
  · exact absurd (by norm_num : 3 * 3 ∣ 89 + 1)
      (F5 3 Nat.prime_three (by norm_num) h3S 89 hwn (by norm_num) hwS)
  · -- 101: 17 divides 102 and 9 divides 18
    have h17n : 17 ∈ n.primeFactors :=
      F2 17 (by norm_num) (by norm_num) h17S 101 hwn (by norm_num) hwS (by norm_num)
    exact absurd (by norm_num : 3 * 3 ∣ 17 + 1)
      (F5 3 Nat.prime_three (by norm_num) h3S 17 h17n (by norm_num) h17S)
  · exact absurd (by norm_num : 3 * 3 ∣ 107 + 1)
      (F5 3 Nat.prime_three (by norm_num) h3S 107 hwn (by norm_num) hwS)
