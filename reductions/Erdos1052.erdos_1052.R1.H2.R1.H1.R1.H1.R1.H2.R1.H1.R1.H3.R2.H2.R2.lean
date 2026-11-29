import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2

/-!
Reduction R2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R2.H2
(the normalized exponent-eleven balance with a = 8 mod 16 and 5, 19, 23 in R).

Two unconditional results are proved below without hypotheses:
1. Forced-root sieve: using the parent collision with 5 | 19 + 1 and the banned
   primes, 36 new odd-multiple prime classes a mod 16k = 8k (k in [67, 953])
   are ruled out.
2. 3-charged Graham path-weight forcing: weighting every prime p in R by
   (1 + 1/p) * t^(-v3(p+1)) against the 3-adic budget <= 6 automatically sends
   all large pure 3-leaves below 1 and proves:
     (a) 31 in R or 37 in R;
     (b) if 31 not in R, then 47 in R or 73 in R;
     (c) 37 in R or 47 in R or 53 in R or 61 in R or 71 in R.

The four hypotheses H1..H4 partition the remaining search space with all 36 new
sieve exclusions added and strictly tighter forced small-prime support.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Residual branch with 31 absent and 37, 47 forced. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ k ∈ ({67,89,97,103,113,131,163,173,193,211,227,229,233,239,277,331,353,359,383,397,419,443,449,463,479,571,587,613,673,751,757,821,827,907,941,953} : Finset ℕ), a % (16*k) ≠ 8*k) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → 31 ∉ R → 37 ∈ R → 47 ∈ R → a ≤ A

/-- Residual branch with 31, 47 absent and 37, 73 forced. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ k ∈ ({67,89,97,103,113,131,163,173,193,211,227,229,233,239,277,331,353,359,383,397,419,443,449,463,479,571,587,613,673,751,757,821,827,907,941,953} : Finset ℕ), a % (16*k) ≠ 8*k) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → 31 ∉ R → 37 ∈ R → 47 ∉ R → 73 ∈ R → a ≤ A

/-- Residual branch with 31 and 37 present. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ k ∈ ({67,89,97,103,113,131,163,173,193,211,227,229,233,239,277,331,353,359,383,397,419,443,449,463,479,571,587,613,673,751,757,821,827,907,941,953} : Finset ℕ), a % (16*k) ≠ 8*k) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → 31 ∈ R → 37 ∈ R → a ≤ A

/-- Residual branch with 31 present, 37 absent, and one of 47, 53, 61, 71 forced. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ k ∈ ({67,89,97,103,113,131,163,173,193,211,227,229,233,239,277,331,353,359,383,397,419,443,449,463,479,571,587,613,673,751,757,821,827,907,941,953} : Finset ℕ), a % (16*k) ≠ 8*k) →
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) →
    (∀ p ∈ R, ¬257 ∣ p+1) →
    (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p) →
    (∑ p ∈ R, (p+1).factorization 3) ≤ 6 →
    5 ∈ R → 19 ∈ R → 23 ∈ R → 31 ∈ R → 37 ∉ R → (47 ∈ R ∨ 53 ∈ R ∨ 61 ∈ R ∨ 71 ∈ R) → a ≤ A


section

private theorem bk3257 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 6 * 257 → c ∈ ({3, 257} : Finset ℕ) := by
  intro c hc hd
  rcases hc.dvd_mul.mp hd with h | h
  · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow h)))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)))

private theorem not_child_banned {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (h19 : 19 ∈ R) :
    ∀ p ∈ R, p ≠ 19 →
      ∀ b ∈ ({5,7,11,13,17,29,41,43,67,83,257,331,661} : Finset ℕ), ¬ b ∣ p + 1 := by
  obtain ⟨S1, _, S3, _, _, _, _, _⟩ := facts (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) bk3257 E
  intro p hp hp19 b hb hd
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp19 (S3 5 (by decide) (by decide) (by decide) p hp 19 h19 hd (by decide))
  · exact (hR 7 (S1 7 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · exact (hR 11 (S1 11 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · have h13 : 13 ∈ R := S1 13 (by decide) (by decide) (by decide) p hp hd
    exact (hR 7 (S1 7 (by decide) (by decide) (by decide) 13 h13 (by decide))).2.2 (by decide)
  · exact (hR 17 (S1 17 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · have h29 : 29 ∈ R := S1 29 (by decide) (by decide) (by decide) p hp hd
    exact (by decide : 29 ≠ 19) (S3 5 (by decide) (by decide) (by decide) 29 h29 19 h19 (by decide) (by decide))
  · have h41 : 41 ∈ R := S1 41 (by decide) (by decide) (by decide) p hp hd
    exact (hR 7 (S1 7 (by decide) (by decide) (by decide) 41 h41 (by decide))).2.2 (by decide)
  · exact (hR 43 (S1 43 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · exact (hR 67 (S1 67 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · exact (hR 83 (S1 83 (by decide) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · exact no257 p hp hd
  · exact (hR 331 (S1 331 (by norm_num) (by decide) (by decide) p hp hd)).2.2 (by decide)
  · exact (hR 661 (S1 661 (by norm_num) (by decide) (by decide) p hp hd)).2.2 (by decide)

private theorem pow2_zero (q : ℕ) : 2 ^ 0 ≡ 1 [MOD q] := rfl

private theorem pow2_sq {q e r s : ℕ} (h : 2 ^ e ≡ r [MOD q]) (hs : r * r % q = s) :
    2 ^ (2 * e) ≡ s [MOD q] := by
  rw [Nat.mul_comm, pow_mul, pow_two, ← hs]
  exact (h.mul h).trans (Nat.mod_modEq _ _).symm

private theorem pow2_sq_mul2 {q e r s : ℕ} (h : 2 ^ e ≡ r [MOD q]) (hs : r * r * 2 % q = s) :
    2 ^ (2 * e + 1) ≡ s [MOD q] := by
  rw [pow_succ, Nat.mul_comm 2 e, pow_mul, pow_two, ← hs]
  exact ((h.mul h).mul_right 2).trans (Nat.mod_modEq _ _).symm

private theorem dvd_of_modEq_sub {q a : ℕ} (hq : 1 ≤ q) (h : a ≡ q - 1 [MOD q]) :
    q ∣ a + 1 := by
  have h1 : a + 1 ≡ (q - 1) + 1 [MOD q] := h.add_right 1
  rw [Nat.sub_add_cancel hq] at h1
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)

private theorem exclude_class {a k q b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (h19 : 19 ∈ R)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq19 : q ≠ 19) (hqN : q ∉ ({3, 257} : Finset ℕ))
    (hmod : 2 ^ (8 * k) ≡ q - 1 [MOD q])
    (hb : b ∈ ({5,7,11,13,17,29,41,43,67,83,257,331,661} : Finset ℕ))
    (hbd : b ∣ q + 1) :
    a % (16 * k) ≠ 8 * k := by
  intro hm
  have hm' : a % (2 * (8 * k)) = 8 * k := by simpa only [show 2 * (8 * k) = 16 * k by ring] using hm
  have hd : 2 ^ (8 * k) + 1 ∣ 2 ^ a + 1 := by
    simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 8 * k) hm'
  have hqa : q ∣ 2 ^ a + 1 := (dvd_of_modEq_sub hq.one_le hmod).trans hd
  obtain ⟨_, S2, _, _, _, _, _, _⟩ := facts (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) bk3257 E
  have hqR : q ∈ R := S2 q hq hq2 hqN hqa
  exact not_child_banned hR no257 E h19 q hqR hq19 b hb hbd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem forced_root_sieve {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (h19 : 19 ∈ R) :
    ∀ k ∈ ({67,89,97,103,113,131,163,173,193,211,227,229,233,239,277,331,353,359,383,397,419,443,449,463,479,571,587,613,673,751,757,821,827,907,941,953} : Finset ℕ), a % (16 * k) ≠ 8 * k := by
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_class (q := 4289) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 4288) (pow2_sq (s := 3761) (pow2_sq (s := 1551) (pow2_sq_mul2 (s := 3079) (pow2_sq_mul2 (s := 2594) (pow2_sq (s := 1201) (pow2_sq (s := 256) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 4289) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 290497) (b := 13) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 290496) (pow2_sq (s := 54756) (pow2_sq (s := 234) (pow2_sq_mul2 (s := 8522) (pow2_sq (s := 8691) (pow2_sq (s := 127346) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 290497) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 782209) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 782208) (pow2_sq (s := 669300) (pow2_sq (s := 157012) (pow2_sq_mul2 (s := 463403) (pow2_sq (s := 562197) (pow2_sq (s := 350827) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 782209) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 19777) (b := 11) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 19776) (pow2_sq (s := 8125) (pow2_sq (s := 2768) (pow2_sq_mul2 (s := 7204) (pow2_sq_mul2 (s := 2211) (pow2_sq_mul2 (s := 12640) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 19777) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 3617) (b := 67) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 3616) (pow2_sq (s := 1234) (pow2_sq (s := 2941) (pow2_sq_mul2 (s := 469) (pow2_sq (s := 3431) (pow2_sq (s := 3418) (pow2_sq (s := 1916) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 3617) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 1211489) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 1211488) (pow2_sq (s := 328380) (pow2_sq (s := 31543) (pow2_sq_mul2 (s := 1179702) (pow2_sq_mul2 (s := 1189325) (pow2_sq (s := 238791) (pow2_sq (s := 65536) (pow2_sq (s := 256) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 1211489) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 41729) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 41728) (pow2_sq (s := 25299) (pow2_sq (s := 24552) (pow2_sq_mul2 (s := 36447) (pow2_sq_mul2 (s := 34718) (pow2_sq (s := 7107) (pow2_sq (s := 5351) (pow2_sq (s := 1024) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 41729) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 166081) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 166080) (pow2_sq (s := 22606) (pow2_sq (s := 57117) (pow2_sq_mul2 (s := 150071) (pow2_sq (s := 87338) (pow2_sq_mul2 (s := 158100) (pow2_sq_mul2 (s := 104180) (pow2_sq (s := 1024) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 166081) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 37057) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 37056) (pow2_sq (s := 1552) (pow2_sq (s := 4356) (pow2_sq_mul2 (s := 66) (pow2_sq (s := 17943) (pow2_sq (s := 21152) (pow2_sq (s := 27452) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 37057) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 94529) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 94528) (pow2_sq (s := 32748) (pow2_sq (s := 73531) (pow2_sq_mul2 (s := 74874) (pow2_sq_mul2 (s := 29727) (pow2_sq (s := 54214) (pow2_sq (s := 87803) (pow2_sq_mul2 (s := 8192) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 94529) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 50849) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 50848) (pow2_sq (s := 23178) (pow2_sq (s := 18185) (pow2_sq_mul2 (s := 8953) (pow2_sq_mul2 (s := 32984) (pow2_sq (s := 38277) (pow2_sq (s := 3585) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 50849) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 43969) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 43968) (pow2_sq (s := 27920) (pow2_sq (s := 25115) (pow2_sq_mul2 (s := 6832) (pow2_sq (s := 14302) (pow2_sq_mul2 (s := 22321) (pow2_sq (s := 4711) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 43969) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 7457) (b := 11) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 7456) (pow2_sq (s := 6182) (pow2_sq (s := 7160) (pow2_sq_mul2 (s := 6389) (pow2_sq (s := 4004) (pow2_sq (s := 1375) (pow2_sq_mul2 (s := 4197) (pow2_sq (s := 1470) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 7457) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 7649) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 7648) (pow2_sq (s := 2363) (pow2_sq (s := 6511) (pow2_sq_mul2 (s := 2250) (pow2_sq_mul2 (s := 7357) (pow2_sq_mul2 (s := 7498) (pow2_sq_mul2 (s := 2900) (pow2_sq (s := 1086) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 7649) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 17729) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 17728) (pow2_sq (s := 7538) (pow2_sq (s := 6851) (pow2_sq_mul2 (s := 7396) (pow2_sq (s := 14790) (pow2_sq_mul2 (s := 15616) (pow2_sq (s := 7230) (pow2_sq_mul2 (s := 6969) (pow2_sq (s := 256) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 17729) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 275393) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 275392) (pow2_sq (s := 99886) (pow2_sq (s := 220679) (pow2_sq_mul2 (s := 71035) (pow2_sq_mul2 (s := 108758) (pow2_sq (s := 248154) (pow2_sq_mul2 (s := 236404) (pow2_sq (s := 222397) (pow2_sq (s := 1024) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 275393) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 33889) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 33888) (pow2_sq (s := 11852) (pow2_sq (s := 15154) (pow2_sq_mul2 (s := 17782) (pow2_sq (s := 15817) (pow2_sq (s := 19572) (pow2_sq (s := 18640) (pow2_sq (s := 25957) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 33889) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 11489) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 11488) (pow2_sq (s := 10864) (pow2_sq (s := 7353) (pow2_sq_mul2 (s := 9191) (pow2_sq_mul2 (s := 9771) (pow2_sq_mul2 (s := 7450) (pow2_sq (s := 4399) (pow2_sq (s := 819) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 11489) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 122561) (b := 11) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 122560) (pow2_sq (s := 45248) (pow2_sq (s := 63820) (pow2_sq_mul2 (s := 112478) (pow2_sq_mul2 (s := 54715) (pow2_sq_mul2 (s := 89947) (pow2_sq_mul2 (s := 75922) (pow2_sq_mul2 (s := 54460) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 122561) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 38113) (b := 17) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 38112) (pow2_sq (s := 30824) (pow2_sq (s := 10639) (pow2_sq_mul2 (s := 25750) (pow2_sq (s := 19661) (pow2_sq_mul2 (s := 35247) (pow2_sq_mul2 (s := 22908) (pow2_sq (s := 7496) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 38113) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 80449) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 80448) (pow2_sq (s := 75754) (pow2_sq (s := 20094) (pow2_sq_mul2 (s := 47710) (pow2_sq_mul2 (s := 58198) (pow2_sq (s := 58935) (pow2_sq (s := 65780) (pow2_sq (s := 14398) (pow2_sq_mul2 (s := 8192) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 80449) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 14177) (b := 17) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 14176) (pow2_sq (s := 3574) (pow2_sq (s := 1400) (pow2_sq_mul2 (s := 1562) (pow2_sq_mul2 (s := 12986) (pow2_sq (s := 7800) (pow2_sq_mul2 (s := 10227) (pow2_sq_mul2 (s := 4069) (pow2_sq_mul2 (s := 8192) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 14177) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 129313) (b := 83) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 129312) (pow2_sq (s := 108955) (pow2_sq (s := 101276) (pow2_sq_mul2 (s := 21876) (pow2_sq (s := 39664) (pow2_sq (s := 113753) (pow2_sq (s := 107050) (pow2_sq (s := 110981) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 129313) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 118529) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 118528) (pow2_sq (s := 23335) (pow2_sq (s := 60068) (pow2_sq_mul2 (s := 58965) (pow2_sq_mul2 (s := 19593) (pow2_sq_mul2 (s := 10280) (pow2_sq_mul2 (s := 81736) (pow2_sq (s := 85800) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 118529) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 15329) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 15328) (pow2_sq (s := 5671) (pow2_sq (s := 3452) (pow2_sq_mul2 (s := 4383) (pow2_sq_mul2 (s := 2118) (pow2_sq_mul2 (s := 3164) (pow2_sq_mul2 (s := 13039) (pow2_sq_mul2 (s := 3345) (pow2_sq (s := 1055) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 15329) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 164449) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 164448) (pow2_sq (s := 93732) (pow2_sq (s := 131413) (pow2_sq_mul2 (s := 145743) (pow2_sq_mul2 (s := 4899) (pow2_sq (s := 154729) (pow2_sq_mul2 (s := 22226) (pow2_sq_mul2 (s := 93206) (pow2_sq_mul2 (s := 131072) (pow2_sq (s := 256) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 164449) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 131489) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 131488) (pow2_sq (s := 40977) (pow2_sq (s := 33487) (pow2_sq_mul2 (s := 112573) (pow2_sq_mul2 (s := 93508) (pow2_sq (s := 58361) (pow2_sq_mul2 (s := 41654) (pow2_sq (s := 38111) (pow2_sq (s := 130655) (pow2_sq_mul2 (s := 512) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 131489) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 39233) (b := 13) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 39232) (pow2_sq (s := 20390) (pow2_sq (s := 36305) (pow2_sq_mul2 (s := 2863) (pow2_sq (s := 8292) (pow2_sq_mul2 (s := 35750) (pow2_sq (s := 21147) (pow2_sq (s := 13675) (pow2_sq_mul2 (s := 14259) (pow2_sq_mul2 (s := 512) (pow2_sq (s := 16) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 39233) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 64609) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 64608) (pow2_sq (s := 18310) (pow2_sq (s := 26550) (pow2_sq_mul2 (s := 21940) (pow2_sq (s := 7605) (pow2_sq (s := 11800) (pow2_sq (s := 36163) (pow2_sq (s := 42925) (pow2_sq_mul2 (s := 29664) (pow2_sq (s := 1024) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 64609) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 720961) (b := 11) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 720960) (pow2_sq (s := 338449) (pow2_sq (s := 596864) (pow2_sq_mul2 (s := 673702) (pow2_sq_mul2 (s := 118428) (pow2_sq_mul2 (s := 112373) (pow2_sq_mul2 (s := 70784) (pow2_sq (s := 405252) (pow2_sq_mul2 (s := 458037) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 720961) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 72673) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 72672) (pow2_sq (s := 67965) (pow2_sq (s := 35785) (pow2_sq_mul2 (s := 32215) (pow2_sq (s := 25297) (pow2_sq_mul2 (s := 13434) (pow2_sq (s := 3775) (pow2_sq_mul2 (s := 66935) (pow2_sq_mul2 (s := 31213) (pow2_sq_mul2 (s := 2048) (pow2_sq_mul2 (s := 32) (pow2_sq (s := 4) (pow2_sq_mul2 (s := 2) (pow2_zero 72673) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 1287329) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 1287328) (pow2_sq (s := 796627) (pow2_sq (s := 1003139) (pow2_sq_mul2 (s := 32703) (pow2_sq (s := 712836) (pow2_sq_mul2 (s := 402106) (pow2_sq (s := 954110) (pow2_sq_mul2 (s := 531798) (pow2_sq_mul2 (s := 83878) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 1287329) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 79393) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 79392) (pow2_sq (s := 22811) (pow2_sq (s := 1917) (pow2_sq_mul2 (s := 29658) (pow2_sq_mul2 (s := 74963) (pow2_sq (s := 78649) (pow2_sq_mul2 (s := 57962) (pow2_sq_mul2 (s := 55226) (pow2_sq_mul2 (s := 50586) (pow2_sq (s := 4096) (pow2_sq (s := 64) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 79393) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 58049) (b := 5) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 58048) (pow2_sq (s := 51794) (pow2_sq (s := 28767) (pow2_sq_mul2 (s := 11488) (pow2_sq_mul2 (s := 5620) (pow2_sq (s := 21157) (pow2_sq_mul2 (s := 22846) (pow2_sq (s := 29908) (pow2_sq (s := 16880) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 58049) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 30113) (b := 7) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 30112) (pow2_sq (s := 2626) (pow2_sq (s := 2133) (pow2_sq_mul2 (s := 16459) (pow2_sq (s := 3941) (pow2_sq_mul2 (s := 16371) (pow2_sq_mul2 (s := 24751) (pow2_sq (s := 4229) (pow2_sq_mul2 (s := 16348) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 30113) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)
  · exact exclude_class (q := 30497) (b := 17) hR no257 E h19 (by norm_num) (by decide) (by decide) (by decide) (pow2_sq (s := 30496) (pow2_sq (s := 13173) (pow2_sq (s := 27455) (pow2_sq_mul2 (s := 3741) (pow2_sq (s := 24861) (pow2_sq (s := 20225) (pow2_sq_mul2 (s := 24228) (pow2_sq_mul2 (s := 27934) (pow2_sq_mul2 (s := 1724) (pow2_sq (s := 16384) (pow2_sq_mul2 (s := 128) (pow2_sq_mul2 (s := 8) (pow2_sq_mul2 (s := 2) (pow2_zero 30497) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide)

private theorem charged_path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) :
    ∀ (n : ℕ) (S : Finset ℕ) (f : ℕ → ℚ), S.card = n →
    (∀ p ∈ S, 0 < f p) →
    (∀ p ∈ S, g p ∈ S → g p < p) →
    (∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p') →
    (∀ p ∈ S, f p ≤ β p) →
    (∀ p ∈ S, g p ∈ S → f (g p) * β p ≤ β (g p)) →
    ∏ p ∈ S, f p ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), β q := by
  intro n
  induction n with
  | zero =>
    intro S f hcard _ _ _ _ _
    simp [Finset.card_eq_zero.mp hcard]
  | succ n ih =>
    intro S f hcard hf hlt hinj hB hstep
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let p := S.max' hne
    have hp : p ∈ S := S.max'_mem hne
    have hmax : ∀ x ∈ S, x ≤ p := fun x hx => S.le_max' x hx
    let S' := S.erase p
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hp, hcard]; rfl
    have hgp_ne : ∀ x ∈ S', g x ≠ p := fun x hx hEq => by
      have h1 := hlt x (mem_of_mem_erase hx) (hEq ▸ hp)
      have h2 := hmax x (mem_of_mem_erase hx)
      omega
    have hmem_iff : ∀ x ∈ S', g x ∈ S' ↔ g x ∈ S := fun x hx => by
      simp [S', hgp_ne x hx]
    have hfilt_eq : S'.filter (fun q => g q ∉ S') = (S.filter (fun q => g q ∉ S)).erase p := by
      ext x
      simp only [mem_filter, mem_erase, S']
      constructor
      · rintro ⟨⟨hxp, hxS⟩, hgx⟩
        exact ⟨hxp, hxS, fun h => hgx ⟨hgp_ne x (mem_erase.mpr ⟨hxp, hxS⟩), h⟩⟩
      · rintro ⟨hxp, hxS, hgx⟩
        exact ⟨⟨hxp, hxS⟩, fun h => hgx h.2⟩
    have hβp_pos : 0 < β p := (hf p hp).trans_le (hB p hp)
    by_cases hgp : g p ∈ S
    · have hgp_ne_p : g p ≠ p := (hlt p hp hgp).ne
      have hgpS' : g p ∈ S' := mem_erase.mpr ⟨hgp_ne_p, hgp⟩
      have hp_nfilt : p ∉ S.filter (fun q => g q ∉ S) := by simp [hgp]
      have hfilt_same : S'.filter (fun q => g q ∉ S') = S.filter (fun q => g q ∉ S) := by
        rw [hfilt_eq, erase_eq_of_notMem hp_nfilt]
      let f' : ℕ → ℚ := fun x => if x = g p then f (g p) * β p else f x
      have hih := ih S' f' hcard'
        (fun x hx => by
          dsimp only [f']
          split_ifs with h
          · exact mul_pos (hf (g p) hgp) hβp_pos
          · exact hf x (mem_of_mem_erase hx))
        (fun x hx hgx => hlt x (mem_of_mem_erase hx) ((hmem_iff x hx).mp hgx))
        (fun x hx y hy hgx heq => hinj x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
          ((hmem_iff x hx).mp hgx) heq)
        (fun x hx => by
          dsimp only [f']
          split_ifs with h
          · rw [h]; exact hstep p hp hgp
          · exact hB x (mem_of_mem_erase hx))
        (fun x hx hgx => by
          have hgxS : g x ∈ S := (hmem_iff x hx).mp hgx
          have hne_gp : g x ≠ g p := fun heq =>
            (ne_of_mem_erase hx) (hinj x (mem_of_mem_erase hx) p hp hgxS heq)
          dsimp only [f']
          rw [if_neg hne_gp]
          exact hstep x (mem_of_mem_erase hx) hgxS)
      have hprod_eq : β p * ∏ x ∈ S', f x = ∏ x ∈ S', f' x := by
        rw [← Finset.mul_prod_erase S' f hgpS', ← Finset.mul_prod_erase S' f' hgpS']
        have hcongr : ∏ x ∈ S'.erase (g p), f' x = ∏ x ∈ S'.erase (g p), f x :=
          Finset.prod_congr rfl fun x hx => by dsimp only [f']; rw [if_neg (ne_of_mem_erase hx)]
        rw [hcongr]
        dsimp only [f']
        rw [if_pos rfl]
        ring
      have hprod_nonneg : 0 ≤ ∏ x ∈ S', f x :=
        Finset.prod_nonneg fun x hx => (hf x (mem_of_mem_erase hx)).le
      calc ∏ x ∈ S, f x = f p * ∏ x ∈ S', f x := (Finset.mul_prod_erase S f hp).symm
        _ ≤ β p * ∏ x ∈ S', f x := mul_le_mul_of_nonneg_right (hB p hp) hprod_nonneg
        _ = ∏ x ∈ S', f' x := hprod_eq
        _ ≤ ∏ q ∈ S'.filter (fun q => g q ∉ S'), β q := hih
        _ = ∏ q ∈ S.filter (fun q => g q ∉ S), β q := by rw [hfilt_same]
    · have hp_filt : p ∈ S.filter (fun q => g q ∉ S) := mem_filter.mpr ⟨hp, hgp⟩
      have hih := ih S' f hcard'
        (fun x hx => hf x (mem_of_mem_erase hx))
        (fun x hx hgx => hlt x (mem_of_mem_erase hx) ((hmem_iff x hx).mp hgx))
        (fun x hx y hy hgx heq => hinj x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
          ((hmem_iff x hx).mp hgx) heq)
        (fun x hx => hB x (mem_of_mem_erase hx))
        (fun x hx hgx => hstep x (mem_of_mem_erase hx) ((hmem_iff x hx).mp hgx))
      have hprod_nonneg : 0 ≤ ∏ x ∈ S', f x :=
        Finset.prod_nonneg fun x hx => (hf x (mem_of_mem_erase hx)).le
      calc ∏ x ∈ S, f x = f p * ∏ x ∈ S', f x := (Finset.mul_prod_erase S f hp).symm
        _ ≤ β p * ∏ q ∈ S'.filter (fun q => g q ∉ S'), β q :=
            mul_le_mul (hB p hp) hih hprod_nonneg hβp_pos.le
        _ = ∏ q ∈ S.filter (fun q => g q ∉ S), β q := by
            rw [hfilt_eq, Finset.mul_prod_erase _ _ hp_filt]

private theorem def_hB {p : ℕ} {t : ℚ} (hp : p.Prime) (hp2 : p ≠ 2) (ht1 : 1 ≤ t) :
    (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤
      (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (t⁻¹) ^ ((p + 1).factorization 3) ∧
    (((p : ℚ) + 1) / ((p : ℚ) - 1)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp3 : (3 : ℚ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have ht0 : 0 < t := by linarith
  have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hpow_le : (t⁻¹) ^ ((p + 1).factorization 3) ≤ 1 := pow_le_one₀ (by positivity) hinv_le
  constructor
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · exact mul_le_of_le_one_right (div_nonneg (by linarith) (by linarith)) hpow_le

private theorem def_leaf_le_one {Q0 q : ℕ} {t : ℚ} (hQ0 : 3 ≤ Q0)
    (hQ0t : ((Q0 : ℚ) + 1) / ((Q0 : ℚ) - 1) ≤ t) (ht1 : 1 ≤ t)
    (hqQ : Q0 ≤ q) (h3 : 3 ∣ q + 1) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3) ≤ 1 := by
  have hv : 1 ≤ (q + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) h3
  have ht0 : 0 < t := by linarith
  have hinv_pos : 0 ≤ t⁻¹ := by positivity
  have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have hpow : (t⁻¹) ^ ((q + 1).factorization 3) ≤ t⁻¹ := by
    calc (t⁻¹) ^ ((q + 1).factorization 3) ≤ (t⁻¹) ^ 1 :=
          pow_le_pow_of_le_one hinv_pos hinv_le hv
      _ = t⁻¹ := pow_one _
  have hanti : ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((Q0 : ℚ) + 1) / ((Q0 : ℚ) - 1) :=
    B_anti (by omega) hqQ
  have hq1 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    have : (3 : ℚ) ≤ q := by exact_mod_cast (hQ0.trans hqQ)
    exact div_nonneg (by linarith) (by linarith)
  calc (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3)
      ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) * t⁻¹ := mul_le_mul_of_nonneg_left hpow hq1
    _ ≤ (((Q0 : ℚ) + 1) / ((Q0 : ℚ) - 1)) * t⁻¹ := mul_le_mul_of_nonneg_right hanti hinv_pos
    _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_right hQ0t hinv_pos
    _ = 1 := mul_inv_cancel₀ ht0.ne'

private theorem charged_master {a Q0 : ℕ} {R S_pos : Finset ℕ} {t : ℚ}
    (ha : 262 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (hbudget : (∑ p ∈ R, (p+1).factorization 3) ≤ 6)
    (ht1 : 1 ≤ t) (hQ0 : 3 ≤ Q0) (hQ0t : ((Q0 : ℚ) + 1) / ((Q0 : ℚ) - 1) ≤ t)
    (β : ℕ → ℚ) (b31 b127 : ℚ)
    (hB : ∀ p ∈ R, (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) * (t⁻¹) ^ ((c + 1).factorization 3) →
      (1 + 1 / (c : ℚ)) * (t⁻¹) ^ ((c + 1).factorization 3) * β p ≤ β c)
    (hM31 : 1 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (31 ∈ R → β 31 ≤ b31))
    (hM127 : 1 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (127 ∈ R → β 127 ≤ b127))
    (hTbig : ∀ q ∈ R, Q0 ≤ q → 3 ∣ q + 1 → β q ≤ 1)
    (hTsmall : ∀ q ∈ R, q < Q0 → 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → q ∈ S_pos ∨ β q ≤ 1)
    (hSpos : ∀ q ∈ S_pos, 1 ≤ β q)
    (hnum : (1048577 / 1048576 : ℚ) * ((2 : ℚ)^18 / (3^6 * 257)) * t ^ 6 *
      ((∏ q ∈ S_pos, β q) * (b31 * b127 * (2048 / 2047))) < 2) :
    False := by
  classical
  have ht0 : 0 < t := by linarith
  have hP : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩
  obtain ⟨S1, _, S3, _, _, _, _, _⟩ := facts hP bk3257 E
  obtain ⟨g, hg⟩ := exists_child ({3, 257} : Finset ℕ)
  let f : ℕ → ℚ := fun p => (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3)
  have hfpos : ∀ p ∈ R, 0 < f p := fun p hp => by
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    dsimp only [f]; positivity
  have hg1 : ∀ p ∈ R, g p ∈ R → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hgR : ∀ p ∈ R, g p ≠ 1 → g p ∈ R := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := charged_path_bound g β R.card R f rfl hfpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S3 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hdef : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1) *
          (t⁻¹) ^ ((g p + 1).factorization 3)
      · rw [hdef]
        have hstep1 := B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1)
        have h0 : (0 : ℚ) ≤ (1 + 1 / ((g p : ℕ) : ℚ)) * (t⁻¹) ^ ((g p + 1).factorization 3) := by
          positivity
        calc f (g p) * β p
            ≤ f (g p) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left (hB p hp).2 h0
          _ = ((1 + 1 / ((g p : ℕ) : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
              (t⁻¹) ^ ((g p + 1).factorization 3) := by dsimp only [f]; ring
          _ ≤ ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) *
              (t⁻¹) ^ ((g p + 1).factorization 3) :=
              mul_le_mul_of_nonneg_right hstep1 (by positivity)
      · exact hstep p hp (g p) h (hg p).1 (hg p).2.2.2 hdef)
  let L := R.filter (fun q => g q ∉ R)
  have subL : L ⊆ R := filter_subset _ _
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    obtain ⟨hqR, hgq⟩ := mem_filter.mp hq
    have hgq1 : g q = 1 := by
      by_contra h
      exact hgq (hgR q hqR h)
    rcases mem_insert.mp ((hg q).2.1 hgq1 c hc hc2 hcd) with rfl | h257
    · rfl
    · exact absurd ((mem_singleton.mp h257) ▸ hcd) (no257 q hqR)
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hβpos : ∀ q ∈ R, 0 < β q := fun q hq => (hfpos q hq).trans_le (hB q hq).1
  let βM : ℕ → ℚ := fun q => if q = 3 ∨ q = 7 then 1 else if q = 31 then b31 else if q = 127 then b127 else β q
  have hMle : ∏ q ∈ M, β q ≤ ∏ q ∈ M, βM q := by
    apply Finset.prod_le_prod (fun q hq => (hβpos q (subL (mem_filter.mp hq).1)).le)
    intro q hq
    have hqR : q ∈ R := subL (mem_filter.mp hq).1
    have hq3 : q ≠ 3 := fun e => by subst e; exact (hR 3 hqR).2.2 (by decide)
    have hq7 : q ≠ 7 := fun e => by subst e; exact (hR 7 hqR).2.2 (by decide)
    dsimp only [βM]
    rw [if_neg (by tauto)]
    by_cases h31 : q = 31
    · subst h31; rw [if_pos rfl]; exact hM31.2.2 hqR
    · rw [if_neg h31]
      by_cases h127 : q = 127
      · subst h127; rw [if_pos rfl]; exact hM127.2.2 hqR
      · rw [if_neg h127]
  have hMpow : ∀ q ∈ M, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hnd3⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    exact hnd3 ((hleaf3 q hqL c hc hc2 hcd) ▸ hcd)
  have hMbd := mersenne_bound βM M (fun q hq => (hP q (subL (mem_filter.mp hq).1)).1) hMpow
    (fun q hq => by
      have hqR : q ∈ R := subL (mem_filter.mp hq).1
      have hq3 : q ≠ 3 := fun e => by subst e; exact (hR 3 hqR).2.2 (by decide)
      have hq7 : q ≠ 7 := fun e => by subst e; exact (hR 7 hqR).2.2 (by decide)
      dsimp only [βM]
      rw [if_neg (by tauto)]
      by_cases h31 : q = 31
      · subst h31; rw [if_pos rfl]; exact ⟨by linarith [hM31.1], by norm_num; linarith [hM31.2.1]⟩
      · rw [if_neg h31]
        by_cases h127 : q = 127
        · subst h127; rw [if_pos rfl]; exact ⟨by linarith [hM127.1], by norm_num; linarith [hM127.2.1]⟩
        · rw [if_neg h127]; exact ⟨hβpos q hqR, (hB q hqR).2⟩)
    ⟨by dsimp only [βM]; simp, by dsimp only [βM]; simp,
     by dsimp only [βM]; norm_num; exact hM31.1,
     by dsimp only [βM]; norm_num; exact hM127.1⟩
  have hMprod : ∏ q ∈ M, β q ≤ b31 * b127 * (2048 / 2047) := by
    have hsim : βM 3 * βM 7 * βM 31 * βM 127 = b31 * b127 := by
      dsimp only [βM]; norm_num
    rw [hsim] at hMbd
    exact hMle.trans hMbd
  have hTprod : ∏ q ∈ T, β q ≤ ∏ q ∈ S_pos, β q := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q ∈ S_pos) β]
    have h1 : ∏ q ∈ T.filter (fun q => q ∈ S_pos), β q ≤ ∏ q ∈ S_pos, β q := by
      apply Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (mem_filter.mp hq).2)
      · intro q hq; exact (hβpos q (subL (mem_filter.mp (mem_filter.mp hq).1).1)).le
      · intro q hq _; exact hSpos q hq
    have h2 : ∏ q ∈ T.filter (fun q => q ∉ S_pos), β q ≤ 1 := by
      apply Finset.prod_le_one
      · intro q hq; exact (hβpos q (subL (mem_filter.mp (mem_filter.mp hq).1).1)).le
      · intro q hq
        obtain ⟨hqT, hqnS⟩ := mem_filter.mp hq
        obtain ⟨hqL, h3⟩ := mem_filter.mp hqT
        have hqR := subL hqL
        by_cases hlt : q < Q0
        · exact (hTsmall q hqR hlt h3 (hleaf3 q hqL)).resolve_left hqnS
        · exact hTbig q hqR (by omega) h3
    have hp2 : 0 ≤ ∏ q ∈ T.filter (fun q => q ∈ S_pos), β q :=
      Finset.prod_nonneg fun q hq => (hβpos q (subL (mem_filter.mp (mem_filter.mp hq).1).1)).le
    calc (∏ q ∈ T.filter (fun q => q ∈ S_pos), β q) * (∏ q ∈ T.filter (fun q => q ∉ S_pos), β q)
        ≤ (∏ q ∈ T.filter (fun q => q ∈ S_pos), β q) * 1 := mul_le_mul_of_nonneg_left h2 hp2
      _ = ∏ q ∈ T.filter (fun q => q ∈ S_pos), β q := mul_one _
      _ ≤ ∏ q ∈ S_pos, β q := h1
  have hLprod : ∏ q ∈ L, β q ≤ (∏ q ∈ S_pos, β q) * (b31 * b127 * (2048 / 2047)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β]
    exact mul_le_mul hTprod hMprod
      (Finset.prod_nonneg fun q hq => (hβpos q (subL (mem_filter.mp hq).1)).le)
      (Finset.prod_nonneg fun q hq => by linarith [hSpos q hq])
  have hRprod_eq : ∏ p ∈ R, (1 + 1 / (p : ℚ)) = (∏ p ∈ R, f p) * t ^ (∑ p ∈ R, (p + 1).factorization 3) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp only [f]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow, mul_one]
  have hRprod_le : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ t ^ 6 * ∏ q ∈ L, β q := by
    rw [hRprod_eq, mul_comm (∏ p ∈ R, f p)]
    exact mul_le_mul (pow_le_pow_right₀ ht1 hbudget) hpath
      (Finset.prod_nonneg fun p hp => (hfpos p hp).le) (by positivity)
  have hEq : (1 + 1 / (2 : ℚ) ^ a) * ((2 : ℚ) ^ 18 / (3 ^ 6 * 257)) * ∏ p ∈ R, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
    have hcast : ((2 : ℚ) ^ a + 1) * (2 : ℚ) ^ 18 * (∏ p ∈ R, ((p : ℚ) + 1)) =
        (2 : ℚ) ^ (a + 1) * ((3 : ℚ) ^ 6 * 257) * (∏ p ∈ R, (p : ℚ)) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      norm_num at h ⊢
      exact h
    have e : ∏ p ∈ R, (1 + 1 / (p : ℚ)) = (∏ p ∈ R, ((p : ℚ) + 1)) / ∏ p ∈ R, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    rw [e]
    field_simp
    rw [pow_succ (2 : ℚ) a] at hcast
    nlinarith only [hcast]
  have hab : 1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
    have hpow2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv2 : 1 / (2 : ℚ) ^ a ≤ 1 / 1048576 :=
      (one_div_le_one_div_of_le (by norm_num) hpow2).trans (by norm_num)
    linarith
  have h2le : (2 : ℚ) ≤ (1048577 / 1048576 : ℚ) * ((2 : ℚ)^18 / (3^6 * 257)) * t ^ 6 *
      ((∏ q ∈ S_pos, β q) * (b31 * b127 * (2048 / 2047))) := by
    have hstepA : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤
        t ^ 6 * ((∏ q ∈ S_pos, β q) * (b31 * b127 * (2048 / 2047))) :=
      hRprod_le.trans (mul_le_mul_of_nonneg_left hLprod (by positivity))
    have hprod_nn : 0 ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ a) * ((2 : ℚ) ^ 18 / (3 ^ 6 * 257)) * ∏ p ∈ R, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ (1048577 / 1048576 : ℚ) * ((2 : ℚ) ^ 18 / (3 ^ 6 * 257)) *
          (t ^ 6 * ((∏ q ∈ S_pos, β q) * (b31 * b127 * (2048 / 2047)))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hab (by norm_num)) hstepA hprod_nn (by norm_num)
      _ = _ := by ring
  linarith

private theorem parent_step_of_cutoff {a q C : ℕ} {R E_ban ps : Finset ℕ}
    {t bq : ℚ} {β : ℕ → ℚ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (h19 : 19 ∈ R)
    (hEban : ∀ x ∈ E_ban, x ∉ R)
    (hEpr : ∀ x ∈ E_ban, x.Prime ∧ x ≠ 2 ∧ x ∉ ({3, 257} : Finset ℕ))
    (hq : q.Prime) (hq19 : 19 ≤ q) (hC2 : 2 ≤ C) (ht0 : 0 < t)
    (hB_ub : ∀ p ∈ R, β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hcut : (1 + 1 / (q : ℚ)) * (t⁻¹) ^ ((q + 1).factorization 3) * (((C : ℚ) + 1) / ((C : ℚ) - 1)) ≤ bq)
    (hps : ∀ p ∈ ps, (1 + 1 / (q : ℚ)) * (t⁻¹) ^ ((q + 1).factorization 3) * β p ≤ bq)
    (henum : ∀ k : Fin (C / (2 * q) + 1), 1 ≤ k.val →
      let p := 2 * k.val * q - 1
      p < C → p.Prime →
      p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) →
      p ∉ E_ban →
      ¬ q * q ∣ p + 1 →
      (∀ b ∈ ({5,7,11,13,17,29,41,43,67,83,257,331,661} : Finset ℕ), ¬ b ∣ p + 1) →
      (∀ b ∈ E_ban, ¬ b ∣ p + 1) →
      (19 < q → ¬ 19 ∣ p + 1) →
      (23 < q → ¬ 23 ∣ p + 1) →
      p ∈ ps)
    {p : ℕ} (hp : p ∈ R) (hqp : q ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → q ≤ c') :
    (1 + 1 / (q : ℚ)) * (t⁻¹) ^ ((q + 1).factorization 3) * β p ≤ bq := by
  by_cases hCp : C ≤ p
  · have hanti : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((C : ℚ) + 1) / ((C : ℚ) - 1) := B_anti hC2 hCp
    have hfac : 0 ≤ (1 + 1 / (q : ℚ)) * (t⁻¹) ^ ((q + 1).factorization 3) := by positivity
    exact (mul_le_mul_of_nonneg_left ((hB_ub p hp).trans hanti) hfac).trans hcut
  · have hpC : p < C := by omega
    have hq2 : q ≠ 2 := by omega
    have hqN : q ∉ ({3, 257} : Finset ℕ) := by
      have hqpR : q ∈ R := by
        obtain ⟨S1, _, _, _, _, _, _, _⟩ := facts (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) bk3257 E
        by_cases hq257 : q = 257
        · exact absurd (hq257 ▸ hqp) (no257 p hp)
        · exact S1 q hq hq2 (by simp [hq257]; omega) p hp hqp
      intro hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · omega
      · exact (hR 257 hqpR).2.2 (by decide)
    have h2p : 2 ∣ p + 1 := by
      rcases (hR p hp).1.eq_two_or_odd with h | h
      · exact absurd h (hR p hp).2.1
      · omega
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2p hqp
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hk' : p + 1 = 2 * k * q := by rw [Nat.mul_right_comm] at hk; exact hk
    have hp_eq : p = 2 * k * q - 1 := by omega
    have hk_le : k ≤ C / (2 * q) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * q)]
      nlinarith
    have hp19 : p ≠ 19 := by nlinarith
    obtain ⟨S1, _, _, _, _, S6, _, _⟩ := facts (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) bk3257 E
    have hp_in : p ∈ ps := by
      have := henum ⟨k, by omega⟩ hk_pos (by rw [← hp_eq]; exact hpC)
        (hp_eq ▸ (hR p hp).1) (hp_eq ▸ (hR p hp).2.2)
        (fun hm => hEban p (hp_eq ▸ hm) hp)
        (by rw [← hp_eq]; exact S6 q hq hq2 hqN p hp)
        (by rw [← hp_eq]; exact not_child_banned hR no257 E h19 p hp hp19)
        (by rw [← hp_eq]; intro b hb hbd
            have hbp := hEpr b hb
            exact hEban b hb (S1 b hbp.1 hbp.2.1 hbp.2.2 p hp hbd))
        (by rw [← hp_eq]; intro h19lt hd
            have := hmin 19 (by decide) (by decide) (by decide) hd; omega)
        (by rw [← hp_eq]; intro h23lt hd
            have := hmin 23 (by decide) (by decide) (by decide) hd; omega)
      rwa [← hp_eq] at this
    exact hps p hp_in

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem no_31_37 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (hbudget : (∑ p ∈ R, (p+1).factorization 3) ≤ 6)
    (h19 : 19 ∈ R) (hno31 : 31 ∉ R) (hno37 : 37 ∉ R) : False := by
  let t : ℚ := 1009 / 1000
  have ht1 : 1 ≤ t := by norm_num [t]
  have ht0 : 0 < t := by norm_num [t]
  let β : ℕ → ℚ := fun q =>
    if q = 5 then (12631/10000 : ℚ) else
    if q = 19 then (531/500 : ℚ) else
    if q = 23 then (10399/10000 : ℚ) else
    if q = 47 then (5079/5000 : ℚ) else
    if q = 53 then (10013/10000 : ℚ) else
    if q = 71 then (10009/10000 : ℚ) else
    if q = 113 then (10029/10000 : ℚ) else
    if q = 127 then (2523/2500 : ℚ) else
    if q = 137 then (501/500 : ℚ) else
    if q = 151 then (5039/5000 : ℚ) else
    if q = 191 then (623/625 : ℚ) else
    if q = 281 then (2491/2500 : ℚ) else
    if q = 283 then (628/625 : ℚ) else
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3)
  have hB : ∀ p ∈ R, (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h5 : p = 5
    · subst h5
      have hv : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h19 : p = 19
    · subst h19
      have hv : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h23 : p = 23
    · subst h23
      have hv : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h47 : p = 47
    · subst h47
      have hv : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h53 : p = 53
    · subst h53
      have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h71 : p = 71
    · subst h71
      have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h113 : p = 113
    · subst h113
      have hv : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h127 : p = 127
    · subst h127
      have hv : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h137 : p = 137
    · subst h137
      have hv : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h151 : p = 151
    · subst h151
      have hv : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h191 : p = 191
    · subst h191
      have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h281 : p = 281
    · subst h281
      have hv : (281 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h283 : p = 283
    · subst h283
      have hv : (283 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    simp only [β, h5, h19, h23, h47, h53, h71, h113, h127, h137, h151, h191, h281, h283, ↓reduceIte]
    exact def_hB (hR p hp).1 (hR p hp).2.1 ht1
  have hEban : ∀ x ∈ ({31,37} : Finset ℕ), x ∉ R := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hno31
    · exact hno37
  have hEpr : ∀ x ∈ ({31,37} : Finset ℕ), x.Prime ∧ x ≠ 2 ∧ x ∉ ({3, 257} : Finset ℕ) := by
    decide +kernel
  have hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) * (t⁻¹) ^ ((c + 1).factorization 3) →
      (1 + 1 / (c : ℚ)) * (t⁻¹) ^ ((c + 1).factorization 3) * β p ≤ β c := by
    intro p hp c hc hcp hmin hne
    obtain ⟨_, _, S3, _, _, _, _, _⟩ := facts (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) bk3257 E
    by_cases hc5 : c = 5
    · subst hc5
      have hp19 : p = 19 := S3 5 (by decide) (by decide) (by decide) p hp 19 h19 hcp (by decide)
      subst hp19
      have hv5 : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv5, t]; norm_num
    by_cases hc19 : c = 19
    · subst hc19
      have hvq : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 19 = (531/500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 227) (E_ban := ({31,37} : Finset ℕ)) (ps := ({113,151} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl
            · rw [hvq]; simp only [β, t]; norm_num
            · rw [hvq]; simp only [β, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc23 : c = 23
    · subst hc23
      have hvq : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 23 = (10399/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 367) (E_ban := ({31,37} : Finset ℕ)) (ps := ({137} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc47 : c = 47
    · subst hc47
      have hvq : (47 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 47 = (5079/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 563) (E_ban := ({31,37} : Finset ℕ)) (ps := ({281} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc53 : c = 53
    · subst hc53
      have hvq : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      have hbq : β 53 = (10013/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 317) (E_ban := ({31,37} : Finset ℕ)) (ps := ({211} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            have hvr : (211 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
            rw [hvq]; simp only [β, hvr, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc71 : c = 71
    · subst hc71
      have hvq : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
      have hbq : β 71 = (10009/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1277) (E_ban := ({31,37} : Finset ℕ)) (ps := ({283} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc113 : c = 113
    · subst hc113
      have hvq : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 113 = (10029/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 677) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc127 : c = 127
    · subst hc127
      have hvq : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 127 = (2523/2500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1523) (E_ban := ({31,37} : Finset ℕ)) (ps := ({761} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            have hvr : (761 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
            rw [hvq]; simp only [β, hvr, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc137 : c = 137
    · subst hc137
      have hvq : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 137 = (501/500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 547) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc151 : c = 151
    · subst hc151
      have hvq : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 151 = (5039/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1811) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc191 : c = 191
    · subst hc191
      have hvq : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 191 = (623/625 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 4583) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc281 : c = 281
    · subst hc281
      have hvq : (281 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 281 = (2491/2500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1123) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc283 : c = 283
    · subst hc283
      have hvq : (283 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 283 = (628/625 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1697) (E_ban := ({31,37} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    exact absurd (by simp only [β, hc5, hc19, hc23, hc47, hc53, hc71, hc113, hc127, hc137, hc151, hc191, hc281, hc283, ↓reduceIte]) hne
  have hTbig : ∀ q ∈ R, 225 ≤ q → 3 ∣ q + 1 → β q ≤ 1 := by
    intro q hq hqQ h3
    by_cases hq281 : q = 281
    · subst hq281
      simp only [β]; norm_num
    by_cases hq283 : q = 283
    · subst hq283
      exact absurd h3 (by decide)
    have hdef : β q = (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3) := by
      simp only [β, show q ≠ 5 from by omega, show q ≠ 19 from by omega, show q ≠ 23 from by omega, show q ≠ 47 from by omega, show q ≠ 53 from by omega, show q ≠ 71 from by omega, show q ≠ 113 from by omega, show q ≠ 127 from by omega, show q ≠ 137 from by omega, show q ≠ 151 from by omega, show q ≠ 191 from by omega, hq281, hq283, ↓reduceIte]
    rw [hdef]
    exact def_leaf_le_one (Q0 := 225) (by decide) (by norm_num [t]) ht1 hqQ h3
  have hTlist : ∀ q : Fin 225, q.val.Prime → q.val ≠ 2 →
      q.val ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) →
      q.val ∉ ({31,37} : Finset ℕ) → 3 ∣ q.val + 1 →
      (∀ c : Fin (225 + 1), c.val.Prime → c.val ≠ 2 → c.val ∣ q.val + 1 → c.val = 3) →
      q.val ∈ ({5,23,47,53,71,107,191} : Finset ℕ) := by decide +kernel
  have hTsmall : ∀ q ∈ R, q < 225 → 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → q ∈ ({5,23,47,53,71} : Finset ℕ) ∨ β q ≤ 1 := by
    intro q hq hqlt h3 hodd
    have hmem : q ∈ ({5,23,47,53,71,107,191} : Finset ℕ) := hTlist ⟨q, hqlt⟩ (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2
      (fun hm => hEban q hm hq) h3 (fun c hc1 hc2 hc3 => hodd c.val hc1 hc2 hc3)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · refine Or.inr ?_
      have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      simp only [β, hv, t]; norm_num
    · exact Or.inr (by simp only [β]; norm_num)
  apply charged_master (Q0 := 225) (S_pos := ({5,23,47,53,71} : Finset ℕ)) (t := t) (β := β)
    (b31 := 1) (b127 := 2523/2500) ha hR no257 E hbudget ht1 (by decide) (by norm_num [t])
    hB hstep
    ⟨by norm_num, by norm_num, fun h => absurd h hno31⟩
    ⟨by norm_num, by norm_num, fun _ => by simp only [β]; norm_num⟩
    hTbig hTsmall
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> (simp only [β]; norm_num))
    (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; simp only [β, t]; norm_num)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem no_31_47_73 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (hbudget : (∑ p ∈ R, (p+1).factorization 3) ≤ 6)
    (h19 : 19 ∈ R) (hno31 : 31 ∉ R) (hno47 : 47 ∉ R) (hno73 : 73 ∉ R) : False := by
  let t : ℚ := 1009 / 1000
  have ht1 : 1 ≤ t := by norm_num [t]
  have ht0 : 0 < t := by norm_num [t]
  let β : ℕ → ℚ := fun q =>
    if q = 5 then (1609/1250 : ℚ) else
    if q = 19 then (10823/10000 : ℚ) else
    if q = 23 then (10399/10000 : ℚ) else
    if q = 37 then (10281/10000 : ℚ) else
    if q = 53 then (10013/10000 : ℚ) else
    if q = 71 then (10009/10000 : ℚ) else
    if q = 113 then (10029/10000 : ℚ) else
    if q = 127 then (5041/5000 : ℚ) else
    if q = 137 then (501/500 : ℚ) else
    if q = 151 then (5039/5000 : ℚ) else
    if q = 191 then (623/625 : ℚ) else
    if q = 283 then (628/625 : ℚ) else
    if q = 443 then (9941/10000 : ℚ) else
    if q = 761 then (4963/5000 : ℚ) else
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3)
  have hB : ∀ p ∈ R, (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h5 : p = 5
    · subst h5
      have hv : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h19 : p = 19
    · subst h19
      have hv : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h23 : p = 23
    · subst h23
      have hv : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h37 : p = 37
    · subst h37
      have hv : (37 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h53 : p = 53
    · subst h53
      have hv : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h71 : p = 71
    · subst h71
      have hv : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h113 : p = 113
    · subst h113
      have hv : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h127 : p = 127
    · subst h127
      have hv : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h137 : p = 137
    · subst h137
      have hv : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h151 : p = 151
    · subst h151
      have hv : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h191 : p = 191
    · subst h191
      have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h283 : p = 283
    · subst h283
      have hv : (283 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h443 : p = 443
    · subst h443
      have hv : (443 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h761 : p = 761
    · subst h761
      have hv : (761 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    simp only [β, h5, h19, h23, h37, h53, h71, h113, h127, h137, h151, h191, h283, h443, h761, ↓reduceIte]
    exact def_hB (hR p hp).1 (hR p hp).2.1 ht1
  have hEban : ∀ x ∈ ({31,47,73} : Finset ℕ), x ∉ R := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hno31
    · exact hno47
    · exact hno73
  have hEpr : ∀ x ∈ ({31,47,73} : Finset ℕ), x.Prime ∧ x ≠ 2 ∧ x ∉ ({3, 257} : Finset ℕ) := by
    decide +kernel
  have hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) * (t⁻¹) ^ ((c + 1).factorization 3) →
      (1 + 1 / (c : ℚ)) * (t⁻¹) ^ ((c + 1).factorization 3) * β p ≤ β c := by
    intro p hp c hc hcp hmin hne
    obtain ⟨_, _, S3, _, _, _, _, _⟩ := facts (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) bk3257 E
    by_cases hc5 : c = 5
    · subst hc5
      have hp19 : p = 19 := S3 5 (by decide) (by decide) (by decide) p hp 19 h19 hcp (by decide)
      subst hp19
      have hv5 : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv5, t]; norm_num
    by_cases hc19 : c = 19
    · subst hc19
      have hvq : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 19 = (10823/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 227) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({37,113,151} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · rw [hvq]; simp only [β, t]; norm_num
            · rw [hvq]; simp only [β, t]; norm_num
            · rw [hvq]; simp only [β, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc23 : c = 23
    · subst hc23
      have hvq : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 23 = (10399/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 367) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({137} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc37 : c = 37
    · subst hc37
      have hvq : (37 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 37 = (10281/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1997) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({443,887} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl
            · rw [hvq]; simp only [β, t]; norm_num
            · have hvr : (887 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
              rw [hvq]; simp only [β, hvr, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc53 : c = 53
    · subst hc53
      have hvq : (53 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      have hbq : β 53 = (10013/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 317) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({211} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            have hvr : (211 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
            rw [hvq]; simp only [β, hvr, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc71 : c = 71
    · subst hc71
      have hvq : (71 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
      have hbq : β 71 = (10009/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1277) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({283} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc113 : c = 113
    · subst hc113
      have hvq : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 113 = (10029/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 677) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc127 : c = 127
    · subst hc127
      have hvq : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 127 = (5041/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 6857) (E_ban := ({31,47,73} : Finset ℕ)) (ps := ({761,1523} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl
            · rw [hvq]; simp only [β, t]; norm_num
            · have hvr : (1523 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
              rw [hvq]; simp only [β, hvr, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc137 : c = 137
    · subst hc137
      have hvq : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 137 = (501/500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 547) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc151 : c = 151
    · subst hc151
      have hvq : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 151 = (5039/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1811) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc191 : c = 191
    · subst hc191
      have hvq : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 191 = (623/625 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 4583) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc283 : c = 283
    · subst hc283
      have hvq : (283 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 283 = (628/625 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1697) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc443 : c = 443
    · subst hc443
      have hvq : (443 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 443 = (9941/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 2657) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc761 : c = 761
    · subst hc761
      have hvq : (761 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 761 = (4963/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 13697) (E_ban := ({31,47,73} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    exact absurd (by simp only [β, hc5, hc19, hc23, hc37, hc53, hc71, hc113, hc127, hc137, hc151, hc191, hc283, hc443, hc761, ↓reduceIte]) hne
  have hTbig : ∀ q ∈ R, 225 ≤ q → 3 ∣ q + 1 → β q ≤ 1 := by
    intro q hq hqQ h3
    by_cases hq283 : q = 283
    · subst hq283
      exact absurd h3 (by decide)
    by_cases hq443 : q = 443
    · subst hq443
      simp only [β]; norm_num
    by_cases hq761 : q = 761
    · subst hq761
      simp only [β]; norm_num
    have hdef : β q = (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3) := by
      simp only [β, show q ≠ 5 from by omega, show q ≠ 19 from by omega, show q ≠ 23 from by omega, show q ≠ 37 from by omega, show q ≠ 53 from by omega, show q ≠ 71 from by omega, show q ≠ 113 from by omega, show q ≠ 127 from by omega, show q ≠ 137 from by omega, show q ≠ 151 from by omega, show q ≠ 191 from by omega, hq283, hq443, hq761, ↓reduceIte]
    rw [hdef]
    exact def_leaf_le_one (Q0 := 225) (by decide) (by norm_num [t]) ht1 hqQ h3
  have hTlist : ∀ q : Fin 225, q.val.Prime → q.val ≠ 2 →
      q.val ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) →
      q.val ∉ ({31,47,73} : Finset ℕ) → 3 ∣ q.val + 1 →
      (∀ c : Fin (225 + 1), c.val.Prime → c.val ≠ 2 → c.val ∣ q.val + 1 → c.val = 3) →
      q.val ∈ ({5,23,53,71,107,191} : Finset ℕ) := by decide +kernel
  have hTsmall : ∀ q ∈ R, q < 225 → 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → q ∈ ({5,23,53,71} : Finset ℕ) ∨ β q ≤ 1 := by
    intro q hq hqlt h3 hodd
    have hmem : q ∈ ({5,23,53,71,107,191} : Finset ℕ) := hTlist ⟨q, hqlt⟩ (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2
      (fun hm => hEban q hm hq) h3 (fun c hc1 hc2 hc3 => hodd c.val hc1 hc2 hc3)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · refine Or.inr ?_
      have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      simp only [β, hv, t]; norm_num
    · exact Or.inr (by simp only [β]; norm_num)
  apply charged_master (Q0 := 225) (S_pos := ({5,23,53,71} : Finset ℕ)) (t := t) (β := β)
    (b31 := 1) (b127 := 5041/5000) ha hR no257 E hbudget ht1 (by decide) (by norm_num [t])
    hB hstep
    ⟨by norm_num, by norm_num, fun h => absurd h hno31⟩
    ⟨by norm_num, by norm_num, fun _ => by simp only [β]; norm_num⟩
    hTbig hTsmall
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> (simp only [β]; norm_num))
    (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; simp only [β, t]; norm_num)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem no_37_47_53_61_71 {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ))
    (no257 : ∀ p ∈ R, ¬257 ∣ p+1)
    (E : (2^a+1)*2^18*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R, p))
    (hbudget : (∑ p ∈ R, (p+1).factorization 3) ≤ 6)
    (h19 : 19 ∈ R) (hno37 : 37 ∉ R) (hno47 : 47 ∉ R) (hno53 : 53 ∉ R) (hno61 : 61 ∉ R) (hno71 : 71 ∉ R) : False := by
  let t : ℚ := 201 / 200
  have ht1 : 1 ≤ t := by norm_num [t]
  have ht0 : 0 < t := by norm_num [t]
  let β : ℕ → ℚ := fun q =>
    if q = 5 then (12681/10000 : ℚ) else
    if q = 19 then (531/500 : ℚ) else
    if q = 23 then (5223/5000 : ℚ) else
    if q = 31 then (1293/1250 : ℚ) else
    if q = 107 then (249/250 : ℚ) else
    if q = 113 then (10069/10000 : ℚ) else
    if q = 127 then (2523/2500 : ℚ) else
    if q = 137 then (503/500 : ℚ) else
    if q = 151 then (5039/5000 : ℚ) else
    if q = 191 then (10007/10000 : ℚ) else
    if q = 383 then (999/1000 : ℚ) else
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3)
  have hB : ∀ p ∈ R, (1 + 1 / (p : ℚ)) * (t⁻¹) ^ ((p + 1).factorization 3) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h5 : p = 5
    · subst h5
      have hv : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h19 : p = 19
    · subst h19
      have hv : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h23 : p = 23
    · subst h23
      have hv : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h31 : p = 31
    · subst h31
      have hv : (31 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h107 : p = 107
    · subst h107
      have hv : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h113 : p = 113
    · subst h113
      have hv : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h127 : p = 127
    · subst h127
      have hv : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h137 : p = 137
    · subst h137
      have hv : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h151 : p = 151
    · subst h151
      have hv : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h191 : p = 191
    · subst h191
      have hv : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    by_cases h383 : p = 383
    · subst h383
      have hv : (383 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv, t]; norm_num
    simp only [β, h5, h19, h23, h31, h107, h113, h127, h137, h151, h191, h383, ↓reduceIte]
    exact def_hB (hR p hp).1 (hR p hp).2.1 ht1
  have hEban : ∀ x ∈ ({37,47,53,61,71} : Finset ℕ), x ∉ R := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hno37
    · exact hno47
    · exact hno53
    · exact hno61
    · exact hno71
  have hEpr : ∀ x ∈ ({37,47,53,61,71} : Finset ℕ), x.Prime ∧ x ≠ 2 ∧ x ∉ ({3, 257} : Finset ℕ) := by
    decide +kernel
  have hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3, 257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) * (t⁻¹) ^ ((c + 1).factorization 3) →
      (1 + 1 / (c : ℚ)) * (t⁻¹) ^ ((c + 1).factorization 3) * β p ≤ β c := by
    intro p hp c hc hcp hmin hne
    obtain ⟨_, _, S3, _, _, _, _, _⟩ := facts (fun r hr => ⟨(hR r hr).1, (hR r hr).2.1⟩) bk3257 E
    by_cases hc5 : c = 5
    · subst hc5
      have hp19 : p = 19 := S3 5 (by decide) (by decide) (by decide) p hp 19 h19 hcp (by decide)
      subst hp19
      have hv5 : (5 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      simp only [β, hv5, t]; norm_num
    by_cases hc19 : c = 19
    · subst hc19
      have hvq : (19 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 19 = (531/500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 227) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := ({113,151} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl
            · rw [hvq]; simp only [β, t]; norm_num
            · rw [hvq]; simp only [β, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc23 : c = 23
    · subst hc23
      have hvq : (23 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 23 = (5223/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 367) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := ({137} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            rw [hvq]; simp only [β, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc31 : c = 31
    · subst hc31
      have hvq : (31 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 31 = (1293/1250 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 991) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := ({557,743} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl
            · have hvr : (557 + 1 : ℕ).factorization 3 = 2 := by decide +kernel
              rw [hvq]; simp only [β, hvr, t]; norm_num
            · have hvr : (743 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
              rw [hvq]; simp only [β, hvr, t]; norm_num
        )
        (by decide +kernel) hp hcp hmin
    by_cases hc107 : c = 107
    · subst hc107
      have hvq : (107 + 1 : ℕ).factorization 3 = 3 := by decide +kernel
      have hbq : β 107 = (249/250 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1283) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := ({641} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            have hvr : (641 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
            rw [hvq]; simp only [β, hvr, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc113 : c = 113
    · subst hc113
      have hvq : (113 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 113 = (10069/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 677) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc127 : c = 127
    · subst hc127
      have hvq : (127 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 127 = (2523/2500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1523) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := ({761} : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by intro r hr; simp only [mem_singleton] at hr; subst hr
            have hvr : (761 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
            rw [hvq]; simp only [β, hvr, t]; norm_num)
        (by decide +kernel) hp hcp hmin
    by_cases hc137 : c = 137
    · subst hc137
      have hvq : (137 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 137 = (503/500 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 547) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc151 : c = 151
    · subst hc151
      have hvq : (151 + 1 : ℕ).factorization 3 = 0 := by decide +kernel
      have hbq : β 151 = (5039/5000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1811) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc191 : c = 191
    · subst hc191
      have hvq : (191 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 191 = (10007/10000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 4583) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    by_cases hc383 : c = 383
    · subst hc383
      have hvq : (383 + 1 : ℕ).factorization 3 = 1 := by decide +kernel
      have hbq : β 383 = (999/1000 : ℚ) := by simp only [β]; norm_num
      rw [hbq]
      apply parent_step_of_cutoff (C := 1531) (E_ban := ({37,47,53,61,71} : Finset ℕ)) (ps := (∅ : Finset ℕ))
        hR no257 E h19 hEban hEpr (by norm_num) (by decide) (by decide) ht0 (fun r hr => (hB r hr).2)
        (by rw [hvq]; norm_num [t])
        (by simp)
        (by decide +kernel) hp hcp hmin
    exact absurd (by simp only [β, hc5, hc19, hc23, hc31, hc107, hc113, hc127, hc137, hc151, hc191, hc383, ↓reduceIte]) hne
  have hTbig : ∀ q ∈ R, 403 ≤ q → 3 ∣ q + 1 → β q ≤ 1 := by
    intro q hq hqQ h3
    have hdef : β q = (((q : ℚ) + 1) / ((q : ℚ) - 1)) * (t⁻¹) ^ ((q + 1).factorization 3) := by
      simp only [β, show q ≠ 5 from by omega, show q ≠ 19 from by omega, show q ≠ 23 from by omega, show q ≠ 31 from by omega, show q ≠ 107 from by omega, show q ≠ 113 from by omega, show q ≠ 127 from by omega, show q ≠ 137 from by omega, show q ≠ 151 from by omega, show q ≠ 191 from by omega, show q ≠ 383 from by omega, ↓reduceIte]
    rw [hdef]
    exact def_leaf_le_one (Q0 := 403) (by decide) (by norm_num [t]) ht1 hqQ h3
  have hTlist : ∀ q : Fin 403, q.val.Prime → q.val ≠ 2 →
      q.val ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) →
      q.val ∉ ({37,47,53,61,71} : Finset ℕ) → 3 ∣ q.val + 1 →
      (∀ c : Fin (403 + 1), c.val.Prime → c.val ≠ 2 → c.val ∣ q.val + 1 → c.val = 3) →
      q.val ∈ ({5,23,107,191,383} : Finset ℕ) := by decide +kernel
  have hTsmall : ∀ q ∈ R, q < 403 → 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) → q ∈ ({5,23,191} : Finset ℕ) ∨ β q ≤ 1 := by
    intro q hq hqlt h3 hodd
    have hmem : q ∈ ({5,23,107,191,383} : Finset ℕ) := hTlist ⟨q, hqlt⟩ (hR q hq).1 (hR q hq).2.1 (hR q hq).2.2
      (fun hm => hEban q hm hq) h3 (fun c hc1 hc2 hc3 => hodd c.val hc1 hc2 hc3)
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (by simp only [β]; norm_num)
    · exact Or.inl (by decide)
    · exact Or.inr (by simp only [β]; norm_num)
  apply charged_master (Q0 := 403) (S_pos := ({5,23,191} : Finset ℕ)) (t := t) (β := β)
    (b31 := 1293/1250) (b127 := 2523/2500) ha hR no257 E hbudget ht1 (by decide) (by norm_num [t])
    hB hstep
    ⟨by norm_num, by norm_num, fun _ => by simp only [β]; norm_num⟩
    ⟨by norm_num, by norm_num, fun _ => by simp only [β]; norm_num⟩
    hTbig hTsmall
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> (simp only [β]; norm_num))
    (by rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; simp only [β, t]; norm_num)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro a R modEight large sieve hR no257 E budget h5 h19 h23
  have hsieve := forced_root_sieve hR no257 E h19
  by_cases h31 : 31 ∈ R
  · by_cases h37 : 37 ∈ R
    · exact (h3 a R modEight large sieve hsieve hR no257 E budget h5 h19 h23 h31 h37).trans
        ((le_max_left A3 A4).trans (le_max_right _ _))
    · have hdisj : 47 ∈ R ∨ 53 ∈ R ∨ 61 ∈ R ∨ 71 ∈ R := by
        by_contra hnone
        exact no_37_47_53_61_71 large hR no257 E budget h19 h37
          (fun h => hnone (Or.inl h))
          (fun h => hnone (Or.inr (Or.inl h)))
          (fun h => hnone (Or.inr (Or.inr (Or.inl h))))
          (fun h => hnone (Or.inr (Or.inr (Or.inr h))))
      exact (h4 a R modEight large sieve hsieve hR no257 E budget h5 h19 h23 h31 h37 hdisj).trans
        ((le_max_right A3 A4).trans (le_max_right _ _))
  · have h37 : 37 ∈ R := by
      by_contra hn37
      exact no_31_37 large hR no257 E budget h19 h31 hn37
    by_cases h47 : 47 ∈ R
    · exact (h1 a R modEight large sieve hsieve hR no257 E budget h5 h19 h23 h31 h37 h47).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · have h73 : 73 ∈ R := by
        by_contra hn73
        exact no_31_47_73 large hR no257 E budget h19 h31 h47 hn73
      exact (h2 a R modEight large sieve hsieve hR no257 E budget h5 h19 h23 h31 h37 h47 h73).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2
