import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R3.H1
-- Credit: @rudyschnare-tech
-- uses note #257350

/-!
# A Fermat sieve for the singleton branch

The step has a single repeated odd prime z. Either z = 65537 with a = 16 mod 32, or 2^20 divides
a = v2(n). In the second case write a = 2^k t with t odd, so k >= 20. Every prime of F_k = 2^(2^k)+1
that is 2 mod 3 divides 2^a+1, so it must lie in S: outside S the only simple prime with 3 | p+1
is 5 (prime_support of the parent). Hence z | F_k, and z = b 2^(k+2) + 1. A kernel-checked sieve
over every Fermat layer 20 <= k <= 37 shows that the only such z = 2 mod 3 up to 2^40 is
167772161, a factor of F_23; then k = 23 because distinct Fermat numbers are coprime.
This is the reduction to two bases of note 257350 (it also tests composite candidates).

The three children are the remaining cases:
* H1: S = {65537} and a = 16 mod 32;
* H2: S = {167772161} and a = 2^23 t with t odd;
* H3: S = {z} with z > 2^40, z = 2 mod 3, a = 2^k t with t odd, k >= 20 and z | F_k.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
  (prime_support fermat_two_mod_three fermat_dvd_seed fermat_factor_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- The base 65537 (a = 16 mod 32). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    S = {65537} → padicValNat 2 n % 32 = 16 →
    padicValNat 2 n ≤ A

/-- The base 167772161, a factor of F_23 (so v2(a) = 23). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    S = {167772161} → ∀ t : ℕ, Odd t → padicValNat 2 n = 2 ^ 23 * t →
    padicValNat 2 n ≤ A

/-- A base above 2^40 dividing the Fermat number of the layer k = v2(a) >= 20. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    ∀ z k t : ℕ, S = {z} → 1099511627776 < z → z % 3 = 2 → 20 ≤ k → Odd t →
    padicValNat 2 n = 2 ^ k * t → z ∣ Nat.fermatNumber k →
    padicValNat 2 n ≤ A

/-- Repeated squaring computes 2^(2^s) mod z. -/
lemma iter_sq_mod (z : ℕ) (hz : 3 ≤ z) (s : ℕ) :
    (fun x : ℕ => x * x % z)^[s] 2 = 2 ^ (2 ^ s) % z := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt (show 2 < z by omega)]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.mul_mod, ← pow_add, pow_succ, mul_two]

/-- A divisor z >= 2 of F_s leaves the residue z - 1 at 2^(2^s). -/
lemma mod_eq_of_dvd_fermat {z s : ℕ} (hz : 2 ≤ z) (h : z ∣ Nat.fermatNumber s) :
    2 ^ (2 ^ s) % z = z - 1 := by
  unfold Nat.fermatNumber at h
  have h0 : (2 ^ (2 ^ s) + 1) % z = 0 := Nat.mod_eq_zero_of_dvd h
  have hlt := Nat.mod_lt (2 ^ (2 ^ s)) (by omega : 0 < z)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < z)] at h0
  by_contra hne
  have : 2 ^ (2 ^ s) % z + 1 < z := by omega
  rw [Nat.mod_eq_of_lt this] at h0
  omega

/-- Reading one row off a Boolean table folded with Nat.rec. -/
lemma rec_all (f : ℕ → Bool) : ∀ N : ℕ,
    Nat.rec (motive := fun _ => Bool) true (fun u acc => f u && acc) N = true →
      ∀ u < N, f u = true := by
  intro N
  induction N with
  | zero => intro _ u hu; omega
  | succ N ih =>
    intro h u hu
    have h' : (f N && Nat.rec (motive := fun _ => Bool) true (fun u acc => f u && acc) N) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
    · exact ih h'.2 u hlt
    · exact heq ▸ h'.1

/-- One Fermat layer s of the sieve: the candidates b 2^(s+2) + 1 with b = c mod 3 and b / 3 < U. -/
lemma layer (s c U : ℕ)
    (hchk : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + c) * 2 ^ (s + 2) + 1))^[s] 2 != (3 * u + c) * 2 ^ (s + 2) ||
        (3 * u + c) * 2 ^ (s + 2) + 1 == 167772161) && acc) U = true)
    (b : ℕ) (hbc : b % 3 = c) (hbU : b / 3 < U) (hb1 : 1 ≤ b)
    (hdiv : b * 2 ^ (s + 2) + 1 ∣ Nat.fermatNumber s) : b * 2 ^ (s + 2) + 1 = 167772161 := by
  have hrow := rec_all _ U hchk (b / 3) hbU
  have hb : 3 * (b / 3) + c = b := by omega
  rw [hb] at hrow
  have hpos : 4 ≤ 2 ^ (s + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz3 : 3 ≤ b * 2 ^ (s + 2) + 1 := by nlinarith
  rw [iter_sq_mod _ hz3, mod_eq_of_dvd_fermat (by omega) hdiv, Nat.add_sub_cancel] at hrow
  simpa using hrow

set_option maxRecDepth 100000 in
/-- Layer 20: no candidate up to 2^40 other than 167772161 divides F_20. -/
lemma chk20 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (20 + 2) + 1))^[20] 2 != (3 * u + 1) * 2 ^ (20 + 2) ||
        (3 * u + 1) * 2 ^ (20 + 2) + 1 == 167772161) && acc) 87381 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 21: no candidate up to 2^40 other than 167772161 divides F_21. -/
lemma chk21 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (21 + 2) + 1))^[21] 2 != (3 * u + 2) * 2 ^ (21 + 2) ||
        (3 * u + 2) * 2 ^ (21 + 2) + 1 == 167772161) && acc) 43690 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 22: no candidate up to 2^40 other than 167772161 divides F_22. -/
lemma chk22 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (22 + 2) + 1))^[22] 2 != (3 * u + 1) * 2 ^ (22 + 2) ||
        (3 * u + 1) * 2 ^ (22 + 2) + 1 == 167772161) && acc) 21845 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 23: no candidate up to 2^40 other than 167772161 divides F_23. -/
lemma chk23 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (23 + 2) + 1))^[23] 2 != (3 * u + 2) * 2 ^ (23 + 2) ||
        (3 * u + 2) * 2 ^ (23 + 2) + 1 == 167772161) && acc) 10922 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 24: no candidate up to 2^40 other than 167772161 divides F_24. -/
lemma chk24 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (24 + 2) + 1))^[24] 2 != (3 * u + 1) * 2 ^ (24 + 2) ||
        (3 * u + 1) * 2 ^ (24 + 2) + 1 == 167772161) && acc) 5461 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 25: no candidate up to 2^40 other than 167772161 divides F_25. -/
lemma chk25 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (25 + 2) + 1))^[25] 2 != (3 * u + 2) * 2 ^ (25 + 2) ||
        (3 * u + 2) * 2 ^ (25 + 2) + 1 == 167772161) && acc) 2730 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 26: no candidate up to 2^40 other than 167772161 divides F_26. -/
lemma chk26 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (26 + 2) + 1))^[26] 2 != (3 * u + 1) * 2 ^ (26 + 2) ||
        (3 * u + 1) * 2 ^ (26 + 2) + 1 == 167772161) && acc) 1365 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 27: no candidate up to 2^40 other than 167772161 divides F_27. -/
lemma chk27 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (27 + 2) + 1))^[27] 2 != (3 * u + 2) * 2 ^ (27 + 2) ||
        (3 * u + 2) * 2 ^ (27 + 2) + 1 == 167772161) && acc) 682 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 28: no candidate up to 2^40 other than 167772161 divides F_28. -/
lemma chk28 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (28 + 2) + 1))^[28] 2 != (3 * u + 1) * 2 ^ (28 + 2) ||
        (3 * u + 1) * 2 ^ (28 + 2) + 1 == 167772161) && acc) 341 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 29: no candidate up to 2^40 other than 167772161 divides F_29. -/
lemma chk29 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (29 + 2) + 1))^[29] 2 != (3 * u + 2) * 2 ^ (29 + 2) ||
        (3 * u + 2) * 2 ^ (29 + 2) + 1 == 167772161) && acc) 170 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 30: no candidate up to 2^40 other than 167772161 divides F_30. -/
lemma chk30 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (30 + 2) + 1))^[30] 2 != (3 * u + 1) * 2 ^ (30 + 2) ||
        (3 * u + 1) * 2 ^ (30 + 2) + 1 == 167772161) && acc) 85 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 31: no candidate up to 2^40 other than 167772161 divides F_31. -/
lemma chk31 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (31 + 2) + 1))^[31] 2 != (3 * u + 2) * 2 ^ (31 + 2) ||
        (3 * u + 2) * 2 ^ (31 + 2) + 1 == 167772161) && acc) 42 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 32: no candidate up to 2^40 other than 167772161 divides F_32. -/
lemma chk32 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (32 + 2) + 1))^[32] 2 != (3 * u + 1) * 2 ^ (32 + 2) ||
        (3 * u + 1) * 2 ^ (32 + 2) + 1 == 167772161) && acc) 21 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 33: no candidate up to 2^40 other than 167772161 divides F_33. -/
lemma chk33 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (33 + 2) + 1))^[33] 2 != (3 * u + 2) * 2 ^ (33 + 2) ||
        (3 * u + 2) * 2 ^ (33 + 2) + 1 == 167772161) && acc) 10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 34: no candidate up to 2^40 other than 167772161 divides F_34. -/
lemma chk34 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (34 + 2) + 1))^[34] 2 != (3 * u + 1) * 2 ^ (34 + 2) ||
        (3 * u + 1) * 2 ^ (34 + 2) + 1 == 167772161) && acc) 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 35: no candidate up to 2^40 other than 167772161 divides F_35. -/
lemma chk35 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (35 + 2) + 1))^[35] 2 != (3 * u + 2) * 2 ^ (35 + 2) ||
        (3 * u + 2) * 2 ^ (35 + 2) + 1 == 167772161) && acc) 2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 36: no candidate up to 2^40 other than 167772161 divides F_36. -/
lemma chk36 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 1) * 2 ^ (36 + 2) + 1))^[36] 2 != (3 * u + 1) * 2 ^ (36 + 2) ||
        (3 * u + 1) * 2 ^ (36 + 2) + 1 == 167772161) && acc) 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Layer 37: no candidate up to 2^40 other than 167772161 divides F_37. -/
lemma chk37 : Nat.rec (motive := fun _ => Bool) true (fun u acc =>
      ((fun x : ℕ => x * x % ((3 * u + 2) * 2 ^ (37 + 2) + 1))^[37] 2 != (3 * u + 2) * 2 ^ (37 + 2) ||
        (3 * u + 2) * 2 ^ (37 + 2) + 1 == 167772161) && acc) 1 = true := by
  decide +kernel

/-- The sieve: a prime z = 2 mod 3 up to 2^40 dividing F_k with k >= 20 is 167772161. -/
lemma sieve {z k : ℕ} (hz : z.Prime) (hzF : z ∣ Nat.fermatNumber k) (hk : 20 ≤ k)
    (hle : z ≤ 1099511627776) (h3 : z % 3 = 2) : z = 167772161 := by
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hz hzF
  subst hb
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h
      exact absurd (by simpa using hz) Nat.not_prime_one
    · exact h
  have hk37 : k ≤ 37 := by
    by_contra hk'
    have h1 : 2 ^ 40 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (k + 2) ≤ b * 2 ^ (k + 2) := Nat.le_mul_of_pos_left _ hb1
    norm_num at h1
    omega
  rcases (show k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
      k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 87381 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 20 1 87381 chk20 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 43690 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 21 2 43690 chk21 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 21845 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 22 1 21845 chk22 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 10922 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 23 2 10922 chk23 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 5461 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 24 1 5461 chk24 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 2730 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 25 2 2730 chk25 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 1365 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 26 1 1365 chk26 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 682 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 27 2 682 chk27 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 341 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 28 1 341 chk28 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 170 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 29 2 170 chk29 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 85 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 30 1 85 chk30 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 42 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 31 2 42 chk31 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 21 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 32 1 21 chk32 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 10 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 33 2 10 chk33 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 5 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 34 1 5 chk34 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 2 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 35 2 2 chk35 b hc hU hb1 hzF
  · have hc : b % 3 = 1 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 1 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 36 1 1 chk36 b hc hU hb1 hzF
  · have hc : b % 3 = 2 := by
      clear hzF hle
      rw [Nat.add_mod, Nat.mul_mod] at h3
      norm_num at h3
      omega
    have hU : b / 3 < 1 := by
      clear hzF h3
      norm_num at hle
      omega
    exact layer 37 2 1 chk37 b hc hU hb1 hzF

/-- 167772161 = 5 * 2^25 + 1 divides F_23. -/
lemma f23 : 167772161 ∣ Nat.fermatNumber 23 := by
  have h : (fun x : ℕ => x * x % 167772161)^[23] 2 = 167772160 := by decide +kernel
  rw [iter_sq_mod 167772161 (by norm_num) 23] at h
  unfold Nat.fermatNumber
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 hcard hcase
  have hSN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, (hadm z hz).1, (hadm z hz).2⟩
  obtain ⟨⟨z, hzS, -, hz3⟩, -⟩ := hres S (Finset.Subset.refl S) hSN hprod
  have hSz : S = {z} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hzS, fun p hp => Finset.card_le_one_iff.mp hcard hp hzS⟩
  have hzp : z.Prime := ((hS z).mp hzS).1
  rcases hcase with ⟨hr, h65537⟩ | ⟨h2a, -⟩
  · exact (hA n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 h65537 hr).trans
      (le_max_left _ _)
  by_cases ha0 : padicValNat 2 n = 0
  · rw [ha0]
    exact Nat.zero_le _
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero ha0)
  obtain ⟨P, seed, -, three, -, -⟩ := prime_support hn hS hadm hprod h2 h5 h19 hsmall
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk20 : 20 ≤ k := by
    by_contra hk
    have h20 : 1048576 ∣ 2 ^ k * t := he ▸ h2a
    have hp : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have h1 : 2 ^ (k + 1) ∣ 2 ^ k * t := (hp ▸ pow_dvd_pow 2 (Nat.lt_of_not_le hk)).trans h20
    rw [pow_succ] at h1
    have h2t : 2 ∣ t := (Nat.mul_dvd_mul_iff_left (by positivity)).mp h1
    exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h2t)
  have hd := fermat_dvd_seed he ht
  obtain ⟨q, hqp, hqF, hq3⟩ := exists_prime_mod3 _ (fermat_two_mod_three (le_trans (by norm_num) hk20))
  have hqgt := fermat_factor_large (lt_of_lt_of_le (by norm_num) hk20) hqp hqF
  have hqS : q ∈ S := by
    by_contra h
    have hodd : q ≠ 2 := ne_of_gt (lt_trans (by norm_num) hqgt)
    have hsucc : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hq3])
    exact hqgt.ne' (three q (seed q hqp hodd (hqF.trans hd) h) hsucc)
  rw [hSz, Finset.mem_singleton] at hqS
  have hzF : z ∣ Nat.fermatNumber k := hqS ▸ hqF
  by_cases hbig : 1099511627776 < z
  · exact (hC n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607
      z k t hSz hbig hz3 hk20 ht he hzF).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hz167 : z = 167772161 := sieve hzp hzF hk20 (Nat.le_of_not_lt hbig) hz3
  have hk23 : k = 23 := by
    by_contra hne
    have hcop := Nat.coprime_fermatNumber_fermatNumber hne
    have hdvd : z ∣ Nat.gcd (Nat.fermatNumber k) (Nat.fermatNumber 23) := Nat.dvd_gcd hzF (hz167 ▸ f23)
    rw [Nat.Coprime.gcd_eq_one hcop] at hdvd
    exact hzp.ne_one (Nat.dvd_one.mp hdvd)
  rw [hk23] at he
  rw [hz167] at hSz
  exact (hB n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 hSz t ht he).trans
    ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3_H1_R1

