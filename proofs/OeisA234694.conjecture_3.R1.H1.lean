import OMAReductions.R_OeisA234694_conjecture_3_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Nth

/-!
Every n from 10 through 4000 has a checked witness k. Each table entry records
j=n-k, so the inner prime has index j-1 and m=n-j+prime_j. Only 170 distinct
inner indices and 148 distinct outer indices occur, for 305 distinct nth-prime
identities in their union. Exact prime counts certify those identities.

The two primality conditions for each of the 148 outer values of m are certified
once. The 3991 row checks then certify the bounds on j and the relevant table
memberships. All finite certificates are checked by the Lean kernel, using a
proved bounded trial-division predicate. Computations are grouped to control
parallel memory use. The recursive witness-table argument adapts the method in
the accepted A229969.conjecture_2.R1.H1 proof by @prathameshnium; the primality
and counting checker credits @ivillar below.
-/


-- The bounded primality and counting lemmas adapt the accepted A105720Step proof by @ivillar.
namespace OMA.A234694CheckedRange
namespace NthCert
/-- Trial division of `n` by the odd numbers `289 - 2 * j` for `j < k`, smallest divisor first. -/
def loop (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if n < (289 - 2 * k) * (289 - 2 * k) then true
    else if n % (289 - 2 * k) = 0 then false
    else loop n k

/-- A primality test that is correct below 291 squared. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (decide (n = 2) || decide (n % 2 = 1)) && loop n 144

lemma loop_iff (n : ℕ) : ∀ k : ℕ, loop n k = true ↔
    ∀ j < k, (289 - 2 * j) * (289 - 2 * j) ≤ n → ¬ (289 - 2 * j) ∣ n := by
  intro k
  induction k with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop]
    by_cases h1 : n < (289 - 2 * k) * (289 - 2 * k)
    · rw [if_pos h1]
      refine ⟨fun _ j hj hle => ?_, fun _ => rfl⟩
      have h2 : 289 - 2 * k ≤ 289 - 2 * j := by omega
      have h3 := Nat.mul_le_mul h2 h2
      omega
    · rw [if_neg h1]
      by_cases h2 : n % (289 - 2 * k) = 0
      · rw [if_pos h2]
        refine ⟨fun h => absurd h (by simp), fun h => ?_⟩
        exact absurd (Nat.dvd_of_mod_eq_zero h2) (h k (Nat.lt_succ_self k) (by omega))
      · rw [if_neg h2, ih]
        constructor
        · intro h j hj hle
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact h j hlt hle
          · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
        · intro h j hj hle
          exact h j (Nat.lt_succ_of_lt hj) hle

lemma isP_iff (n : ℕ) (hn : n < 84681) : isP n = true ↔ n.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, loop_iff]
  constructor
  · rintro ⟨⟨h2, hpar⟩, hloop⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
    rcases hpar with rfl | hodd
    · have : 2 * 2 ≤ m * m := Nat.mul_le_mul hm2 hm2
      omega
    · have hmodd : m % 2 = 1 := by
        by_contra hcon
        have h2m : 2 ∣ m := by omega
        have h2n : 2 ∣ n := h2m.trans hdvd
        omega
      have hm291 : m < 291 := by
        by_contra hcon
        have : 291 * 291 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hj : (289 - m) / 2 < 144 := by omega
      have hd : 289 - 2 * ((289 - m) / 2) = m := by omega
      have h3 := hloop ((289 - m) / 2) hj
      rw [hd] at h3
      exact h3 hmm hdvd
  · intro hp
    refine ⟨⟨hp.two_le, ?_⟩, fun j hj hle hdvd => ?_⟩
    · rcases hp.eq_two_or_odd with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · omega
      · rw [h] at hle
        have h2 := hp.two_le
        have hmul := Nat.mul_le_mul_left n h2
        omega

/-- Number of primes in `[lo, lo + len)`, for the kernel. -/
def cntP (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cntP lo len + (if isP (lo + len) then 1 else 0)

lemma cntP_add (lo a : ℕ) : ∀ b : ℕ, cntP lo (a + b) = cntP lo a + cntP (lo + a) b
  | 0 => by simp [cntP]
  | b + 1 => by
    rw [← Nat.add_assoc, cntP, cntP, cntP_add lo a b, Nat.add_assoc lo a b, Nat.add_assoc]

lemma count_eq : ∀ n : ℕ, n ≤ 84681 → Nat.count Nat.Prime n = cntP 0 n
  | 0, _ => by simp [cntP]
  | n + 1, hn => by
    rw [Nat.count_succ, cntP, count_eq n (by omega), Nat.zero_add]
    congr 1
    exact if_congr (isP_iff n (by omega)).symm rfl rfl


lemma count_step (lo hi a b : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ 84681)
    (hprev : Nat.count Nat.Prime lo = a) (hdelta : cntP lo (hi - lo) = b) :
    Nat.count Nat.Prime hi = a + b := by
  rw [count_eq hi hhi]
  have hsplit := cntP_add 0 lo (hi-lo)
  simp only [Nat.zero_add, Nat.add_sub_of_le hle] at hsplit
  rw [hsplit, ← count_eq lo (by omega), hprev, hdelta]

lemma count_base : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
lemma count_all :
    ((((((((Nat.count Nat.Prime 2 = 0 ∧ Nat.count Nat.Prime 5 = 2) ∧ (Nat.count Nat.Prime 7 = 3 ∧ Nat.count Nat.Prime 11 = 4)) ∧ ((Nat.count Nat.Prime 13 = 5 ∧ Nat.count Nat.Prime 17 = 6) ∧ (Nat.count Nat.Prime 19 = 7 ∧ (Nat.count Nat.Prime 23 = 8 ∧ Nat.count Nat.Prime 29 = 9)))) ∧ (((Nat.count Nat.Prime 31 = 10 ∧ Nat.count Nat.Prime 37 = 11) ∧ (Nat.count Nat.Prime 41 = 12 ∧ (Nat.count Nat.Prime 43 = 13 ∧ Nat.count Nat.Prime 47 = 14))) ∧ ((Nat.count Nat.Prime 53 = 15 ∧ Nat.count Nat.Prime 59 = 16) ∧ (Nat.count Nat.Prime 61 = 17 ∧ (Nat.count Nat.Prime 67 = 18 ∧ Nat.count Nat.Prime 71 = 19))))) ∧ ((((Nat.count Nat.Prime 73 = 20 ∧ Nat.count Nat.Prime 79 = 21) ∧ (Nat.count Nat.Prime 83 = 22 ∧ Nat.count Nat.Prime 89 = 23)) ∧ ((Nat.count Nat.Prime 97 = 24 ∧ Nat.count Nat.Prime 101 = 25) ∧ (Nat.count Nat.Prime 103 = 26 ∧ (Nat.count Nat.Prime 107 = 27 ∧ Nat.count Nat.Prime 109 = 28)))) ∧ (((Nat.count Nat.Prime 113 = 29 ∧ Nat.count Nat.Prime 127 = 30) ∧ (Nat.count Nat.Prime 131 = 31 ∧ (Nat.count Nat.Prime 137 = 32 ∧ Nat.count Nat.Prime 139 = 33))) ∧ ((Nat.count Nat.Prime 149 = 34 ∧ Nat.count Nat.Prime 151 = 35) ∧ (Nat.count Nat.Prime 157 = 36 ∧ (Nat.count Nat.Prime 163 = 37 ∧ Nat.count Nat.Prime 167 = 38)))))) ∧ (((((Nat.count Nat.Prime 173 = 39 ∧ Nat.count Nat.Prime 179 = 40) ∧ (Nat.count Nat.Prime 181 = 41 ∧ Nat.count Nat.Prime 191 = 42)) ∧ ((Nat.count Nat.Prime 193 = 43 ∧ Nat.count Nat.Prime 197 = 44) ∧ (Nat.count Nat.Prime 199 = 45 ∧ (Nat.count Nat.Prime 211 = 46 ∧ Nat.count Nat.Prime 223 = 47)))) ∧ (((Nat.count Nat.Prime 227 = 48 ∧ Nat.count Nat.Prime 229 = 49) ∧ (Nat.count Nat.Prime 233 = 50 ∧ (Nat.count Nat.Prime 239 = 51 ∧ Nat.count Nat.Prime 241 = 52))) ∧ ((Nat.count Nat.Prime 251 = 53 ∧ Nat.count Nat.Prime 257 = 54) ∧ (Nat.count Nat.Prime 263 = 55 ∧ (Nat.count Nat.Prime 269 = 56 ∧ Nat.count Nat.Prime 271 = 57))))) ∧ ((((Nat.count Nat.Prime 277 = 58 ∧ Nat.count Nat.Prime 281 = 59) ∧ (Nat.count Nat.Prime 283 = 60 ∧ Nat.count Nat.Prime 293 = 61)) ∧ ((Nat.count Nat.Prime 307 = 62 ∧ Nat.count Nat.Prime 311 = 63) ∧ (Nat.count Nat.Prime 313 = 64 ∧ (Nat.count Nat.Prime 317 = 65 ∧ Nat.count Nat.Prime 331 = 66)))) ∧ (((Nat.count Nat.Prime 337 = 67 ∧ Nat.count Nat.Prime 347 = 68) ∧ (Nat.count Nat.Prime 349 = 69 ∧ (Nat.count Nat.Prime 353 = 70 ∧ Nat.count Nat.Prime 359 = 71))) ∧ ((Nat.count Nat.Prime 367 = 72 ∧ Nat.count Nat.Prime 373 = 73) ∧ (Nat.count Nat.Prime 379 = 74 ∧ (Nat.count Nat.Prime 383 = 75 ∧ Nat.count Nat.Prime 389 = 76))))))) ∧ ((((((Nat.count Nat.Prime 397 = 77 ∧ Nat.count Nat.Prime 401 = 78) ∧ (Nat.count Nat.Prime 409 = 79 ∧ Nat.count Nat.Prime 419 = 80)) ∧ ((Nat.count Nat.Prime 421 = 81 ∧ Nat.count Nat.Prime 431 = 82) ∧ (Nat.count Nat.Prime 433 = 83 ∧ (Nat.count Nat.Prime 439 = 84 ∧ Nat.count Nat.Prime 443 = 85)))) ∧ (((Nat.count Nat.Prime 449 = 86 ∧ Nat.count Nat.Prime 457 = 87) ∧ (Nat.count Nat.Prime 461 = 88 ∧ (Nat.count Nat.Prime 463 = 89 ∧ Nat.count Nat.Prime 467 = 90))) ∧ ((Nat.count Nat.Prime 479 = 91 ∧ Nat.count Nat.Prime 487 = 92) ∧ (Nat.count Nat.Prime 491 = 93 ∧ (Nat.count Nat.Prime 499 = 94 ∧ Nat.count Nat.Prime 503 = 95))))) ∧ ((((Nat.count Nat.Prime 509 = 96 ∧ Nat.count Nat.Prime 521 = 97) ∧ (Nat.count Nat.Prime 523 = 98 ∧ Nat.count Nat.Prime 541 = 99)) ∧ ((Nat.count Nat.Prime 547 = 100 ∧ Nat.count Nat.Prime 557 = 101) ∧ (Nat.count Nat.Prime 563 = 102 ∧ (Nat.count Nat.Prime 569 = 103 ∧ Nat.count Nat.Prime 571 = 104)))) ∧ (((Nat.count Nat.Prime 577 = 105 ∧ Nat.count Nat.Prime 587 = 106) ∧ (Nat.count Nat.Prime 593 = 107 ∧ (Nat.count Nat.Prime 599 = 108 ∧ Nat.count Nat.Prime 601 = 109))) ∧ ((Nat.count Nat.Prime 607 = 110 ∧ Nat.count Nat.Prime 613 = 111) ∧ (Nat.count Nat.Prime 617 = 112 ∧ (Nat.count Nat.Prime 619 = 113 ∧ Nat.count Nat.Prime 631 = 114)))))) ∧ (((((Nat.count Nat.Prime 641 = 115 ∧ Nat.count Nat.Prime 643 = 116) ∧ (Nat.count Nat.Prime 647 = 117 ∧ Nat.count Nat.Prime 653 = 118)) ∧ ((Nat.count Nat.Prime 659 = 119 ∧ Nat.count Nat.Prime 661 = 120) ∧ (Nat.count Nat.Prime 673 = 121 ∧ (Nat.count Nat.Prime 677 = 122 ∧ Nat.count Nat.Prime 683 = 123)))) ∧ (((Nat.count Nat.Prime 701 = 125 ∧ Nat.count Nat.Prime 709 = 126) ∧ (Nat.count Nat.Prime 719 = 127 ∧ (Nat.count Nat.Prime 727 = 128 ∧ Nat.count Nat.Prime 739 = 130))) ∧ ((Nat.count Nat.Prime 743 = 131 ∧ Nat.count Nat.Prime 751 = 132) ∧ (Nat.count Nat.Prime 757 = 133 ∧ (Nat.count Nat.Prime 761 = 134 ∧ Nat.count Nat.Prime 769 = 135))))) ∧ ((((Nat.count Nat.Prime 811 = 140 ∧ Nat.count Nat.Prime 823 = 142) ∧ (Nat.count Nat.Prime 827 = 143 ∧ Nat.count Nat.Prime 829 = 144)) ∧ ((Nat.count Nat.Prime 853 = 146 ∧ Nat.count Nat.Prime 857 = 147) ∧ (Nat.count Nat.Prime 859 = 148 ∧ (Nat.count Nat.Prime 863 = 149 ∧ Nat.count Nat.Prime 877 = 150)))) ∧ (((Nat.count Nat.Prime 881 = 151 ∧ Nat.count Nat.Prime 883 = 152) ∧ (Nat.count Nat.Prime 907 = 154 ∧ (Nat.count Nat.Prime 911 = 155 ∧ Nat.count Nat.Prime 929 = 157))) ∧ ((Nat.count Nat.Prime 937 = 158 ∧ Nat.count Nat.Prime 941 = 159) ∧ (Nat.count Nat.Prime 947 = 160 ∧ (Nat.count Nat.Prime 953 = 161 ∧ Nat.count Nat.Prime 967 = 162)))))))) ∧ (((((((Nat.count Nat.Prime 983 = 165 ∧ Nat.count Nat.Prime 991 = 166) ∧ (Nat.count Nat.Prime 1013 = 169 ∧ Nat.count Nat.Prime 1019 = 170)) ∧ ((Nat.count Nat.Prime 1049 = 175 ∧ Nat.count Nat.Prime 1069 = 179) ∧ (Nat.count Nat.Prime 1123 = 187 ∧ (Nat.count Nat.Prime 1129 = 188 ∧ Nat.count Nat.Prime 1151 = 189)))) ∧ (((Nat.count Nat.Prime 1153 = 190 ∧ Nat.count Nat.Prime 1163 = 191) ∧ (Nat.count Nat.Prime 1171 = 192 ∧ (Nat.count Nat.Prime 1213 = 197 ∧ Nat.count Nat.Prime 1223 = 199))) ∧ ((Nat.count Nat.Prime 1237 = 202 ∧ Nat.count Nat.Prime 1249 = 203) ∧ (Nat.count Nat.Prime 1301 = 211 ∧ (Nat.count Nat.Prime 1433 = 226 ∧ Nat.count Nat.Prime 1439 = 227))))) ∧ ((((Nat.count Nat.Prime 1523 = 240 ∧ Nat.count Nat.Prime 1657 = 259) ∧ (Nat.count Nat.Prime 1733 = 269 ∧ Nat.count Nat.Prime 1831 = 281)) ∧ ((Nat.count Nat.Prime 1867 = 284 ∧ Nat.count Nat.Prime 2069 = 311) ∧ (Nat.count Nat.Prime 2357 = 349 ∧ (Nat.count Nat.Prime 2657 = 383 ∧ Nat.count Nat.Prime 2819 = 409)))) ∧ (((Nat.count Nat.Prime 2903 = 419 ∧ Nat.count Nat.Prime 3023 = 433) ∧ (Nat.count Nat.Prime 3181 = 449 ∧ (Nat.count Nat.Prime 3251 = 457 ∧ Nat.count Nat.Prime 3271 = 461))) ∧ ((Nat.count Nat.Prime 3527 = 491 ∧ Nat.count Nat.Prime 3607 = 503) ∧ (Nat.count Nat.Prime 3643 = 509 ∧ (Nat.count Nat.Prime 3739 = 521 ∧ Nat.count Nat.Prime 4093 = 563)))))) ∧ (((((Nat.count Nat.Prime 4157 = 571 ∧ Nat.count Nat.Prime 4283 = 587) ∧ (Nat.count Nat.Prime 4349 = 593 ∧ Nat.count Nat.Prime 4409 = 599)) ∧ ((Nat.count Nat.Prime 4561 = 617 ∧ Nat.count Nat.Prime 5443 = 719) ∧ (Nat.count Nat.Prime 5639 = 739 ∧ (Nat.count Nat.Prime 5653 = 743 ∧ Nat.count Nat.Prime 5807 = 761)))) ∧ (((Nat.count Nat.Prime 5879 = 773 ∧ Nat.count Nat.Prime 6359 = 827) ∧ (Nat.count Nat.Prime 6659 = 857 ∧ (Nat.count Nat.Prime 6869 = 883 ∧ Nat.count Nat.Prime 7669 = 971))) ∧ ((Nat.count Nat.Prime 7703 = 977 ∧ Nat.count Nat.Prime 7757 = 983) ∧ (Nat.count Nat.Prime 8387 = 1049 ∧ (Nat.count Nat.Prime 8537 = 1063 ∧ Nat.count Nat.Prime 8929 = 1109))))) ∧ ((((Nat.count Nat.Prime 9311 = 1151 ∧ Nat.count Nat.Prime 9323 = 1153) ∧ (Nat.count Nat.Prime 9547 = 1181 ∧ Nat.count Nat.Prime 10091 = 1237)) ∧ ((Nat.count Nat.Prime 10453 = 1277 ∧ Nat.count Nat.Prime 10499 = 1283) ∧ (Nat.count Nat.Prime 10667 = 1301 ∧ (Nat.count Nat.Prime 10729 = 1307 ∧ Nat.count Nat.Prime 11383 = 1373)))) ∧ (((Nat.count Nat.Prime 11777 = 1409 ∧ Nat.count Nat.Prime 12011 = 1439) ∧ (Nat.count Nat.Prime 13007 = 1549 ∧ (Nat.count Nat.Prime 13109 = 1559 ∧ Nat.count Nat.Prime 13873 = 1637))) ∧ ((Nat.count Nat.Prime 14447 = 1693 ∧ Nat.count Nat.Prime 14489 = 1697) ∧ (Nat.count Nat.Prime 15233 = 1777 ∧ (Nat.count Nat.Prime 15643 = 1823 ∧ Nat.count Nat.Prime 15859 = 1847))))))) ∧ ((((((Nat.count Nat.Prime 16087 = 1871 ∧ Nat.count Nat.Prime 16097 = 1873) ∧ (Nat.count Nat.Prime 16529 = 1913 ∧ Nat.count Nat.Prime 17383 = 1997)) ∧ ((Nat.count Nat.Prime 17419 = 2003 ∧ Nat.count Nat.Prime 17489 = 2011) ∧ (Nat.count Nat.Prime 17669 = 2029 ∧ (Nat.count Nat.Prime 18059 = 2069 ∧ Nat.count Nat.Prime 18233 = 2089)))) ∧ (((Nat.count Nat.Prime 18439 = 2111 ∧ Nat.count Nat.Prime 19031 = 2161) ∧ (Nat.count Nat.Prime 19919 = 2251 ∧ (Nat.count Nat.Prime 20789 = 2341 ∧ Nat.count Nat.Prime 20879 = 2347))) ∧ ((Nat.count Nat.Prime 20963 = 2357 ∧ Nat.count Nat.Prime 21101 = 2371) ∧ (Nat.count Nat.Prime 21499 = 2411 ∧ (Nat.count Nat.Prime 22031 = 2467 ∧ Nat.count Nat.Prime 22073 = 2473))))) ∧ ((((Nat.count Nat.Prime 22817 = 2549 ∧ Nat.count Nat.Prime 22859 = 2551) ∧ (Nat.count Nat.Prime 23099 = 2579 ∧ Nat.count Nat.Prime 23227 = 2591)) ∧ ((Nat.count Nat.Prime 23567 = 2621 ∧ Nat.count Nat.Prime 24281 = 2699) ∧ (Nat.count Nat.Prime 24677 = 2731 ∧ (Nat.count Nat.Prime 24919 = 2753 ∧ Nat.count Nat.Prime 25169 = 2777)))) ∧ (((Nat.count Nat.Prime 26017 = 2861 ∧ Nat.count Nat.Prime 26801 = 2939) ∧ (Nat.count Nat.Prime 26927 = 2953 ∧ (Nat.count Nat.Prime 26959 = 2957 ∧ Nat.count Nat.Prime 27077 = 2969))) ∧ ((Nat.count Nat.Prime 27449 = 2999 ∧ Nat.count Nat.Prime 27851 = 3041) ∧ (Nat.count Nat.Prime 28309 = 3083 ∧ (Nat.count Nat.Prime 28649 = 3119 ∧ Nat.count Nat.Prime 29387 = 3191)))))) ∧ (((((Nat.count Nat.Prime 29573 = 3209 ∧ Nat.count Nat.Prime 29717 = 3221) ∧ (Nat.count Nat.Prime 29819 = 3229 ∧ Nat.count Nat.Prime 30119 = 3257)) ∧ ((Nat.count Nat.Prime 30803 = 3319 ∧ Nat.count Nat.Prime 31183 = 3359) ∧ (Nat.count Nat.Prime 32297 = 3461 ∧ (Nat.count Nat.Prime 32609 = 3499 ∧ Nat.count Nat.Prime 32801 = 3517)))) ∧ (((Nat.count Nat.Prime 32939 = 3529 ∧ Nat.count Nat.Prime 33023 = 3539) ∧ (Nat.count Nat.Prime 33577 = 3593 ∧ (Nat.count Nat.Prime 34739 = 3709 ∧ Nat.count Nat.Prime 34847 = 3719))) ∧ ((Nat.count Nat.Prime 35317 = 3761 ∧ Nat.count Nat.Prime 35803 = 3803) ∧ (Nat.count Nat.Prime 36263 = 3847 ∧ (Nat.count Nat.Prime 36299 = 3851 ∧ Nat.count Nat.Prime 36931 = 3917))))) ∧ ((((Nat.count Nat.Prime 36947 = 3919 ∧ Nat.count Nat.Prime 37003 = 3923) ∧ (Nat.count Nat.Prime 37847 = 4001 ∧ (Nat.count Nat.Prime 38713 = 4079 ∧ Nat.count Nat.Prime 39047 = 4111))) ∧ ((Nat.count Nat.Prime 39511 = 4157 ∧ Nat.count Nat.Prime 40153 = 4217) ∧ (Nat.count Nat.Prime 40169 = 4219 ∧ (Nat.count Nat.Prime 40697 = 4261 ∧ Nat.count Nat.Prime 40973 = 4289)))) ∧ (((Nat.count Nat.Prime 41479 = 4337 ∧ Nat.count Nat.Prime 41603 = 4349) ∧ (Nat.count Nat.Prime 41729 = 4363 ∧ (Nat.count Nat.Prime 42323 = 4423 ∧ Nat.count Nat.Prime 42509 = 4447))) ∧ ((Nat.count Nat.Prime 43291 = 4517 ∧ Nat.count Nat.Prime 44623 = 4637) ∧ (Nat.count Nat.Prime 47129 = 4861 ∧ (Nat.count Nat.Prime 48611 = 4999 ∧ Nat.count Nat.Prime 48857 = 5023))))))))) := by
  have delta_block_0 : cntP 0 (2 - 0) = 0 := by decide +kernel
  have count_1 : Nat.count Nat.Prime 2 = 0 :=
    count_step 0 2 0 0 (by decide) (by decide) count_base delta_block_0
  have delta_block_1 : cntP 2 (5 - 2) = 2 := by decide +kernel
  have count_3 : Nat.count Nat.Prime 5 = 2 :=
    count_step 2 5 0 2 (by decide) (by decide) count_1 delta_block_1
  have delta_block_2 : cntP 5 (7 - 5) = 1 := by decide +kernel
  have count_4 : Nat.count Nat.Prime 7 = 3 :=
    count_step 5 7 2 1 (by decide) (by decide) count_3 delta_block_2
  have delta_block_3 : cntP 7 (11 - 7) = 1 := by decide +kernel
  have count_5 : Nat.count Nat.Prime 11 = 4 :=
    count_step 7 11 3 1 (by decide) (by decide) count_4 delta_block_3
  have delta_block_4 : cntP 11 (13 - 11) = 1 := by decide +kernel
  have count_6 : Nat.count Nat.Prime 13 = 5 :=
    count_step 11 13 4 1 (by decide) (by decide) count_5 delta_block_4
  have delta_block_5 : cntP 13 (17 - 13) = 1 := by decide +kernel
  have count_7 : Nat.count Nat.Prime 17 = 6 :=
    count_step 13 17 5 1 (by decide) (by decide) count_6 delta_block_5
  have delta_block_6 : cntP 17 (19 - 17) = 1 := by decide +kernel
  have count_8 : Nat.count Nat.Prime 19 = 7 :=
    count_step 17 19 6 1 (by decide) (by decide) count_7 delta_block_6
  have delta_block_7 : cntP 19 (23 - 19) = 1 := by decide +kernel
  have count_9 : Nat.count Nat.Prime 23 = 8 :=
    count_step 19 23 7 1 (by decide) (by decide) count_8 delta_block_7
  have delta_block_8 : cntP 23 (29 - 23) = 1 := by decide +kernel
  have count_10 : Nat.count Nat.Prime 29 = 9 :=
    count_step 23 29 8 1 (by decide) (by decide) count_9 delta_block_8
  have delta_block_9 : cntP 29 (31 - 29) = 1 := by decide +kernel
  have count_11 : Nat.count Nat.Prime 31 = 10 :=
    count_step 29 31 9 1 (by decide) (by decide) count_10 delta_block_9
  have delta_block_10 : cntP 31 (37 - 31) = 1 := by decide +kernel
  have count_12 : Nat.count Nat.Prime 37 = 11 :=
    count_step 31 37 10 1 (by decide) (by decide) count_11 delta_block_10
  have delta_block_11 : cntP 37 (41 - 37) = 1 := by decide +kernel
  have count_13 : Nat.count Nat.Prime 41 = 12 :=
    count_step 37 41 11 1 (by decide) (by decide) count_12 delta_block_11
  have delta_block_12 : cntP 41 (43 - 41) = 1 := by decide +kernel
  have count_14 : Nat.count Nat.Prime 43 = 13 :=
    count_step 41 43 12 1 (by decide) (by decide) count_13 delta_block_12
  have delta_block_13 : cntP 43 (47 - 43) = 1 := by decide +kernel
  have count_15 : Nat.count Nat.Prime 47 = 14 :=
    count_step 43 47 13 1 (by decide) (by decide) count_14 delta_block_13
  have delta_block_14 : cntP 47 (53 - 47) = 1 := by decide +kernel
  have count_16 : Nat.count Nat.Prime 53 = 15 :=
    count_step 47 53 14 1 (by decide) (by decide) count_15 delta_block_14
  have delta_block_15 : cntP 53 (59 - 53) = 1 := by decide +kernel
  have count_17 : Nat.count Nat.Prime 59 = 16 :=
    count_step 53 59 15 1 (by decide) (by decide) count_16 delta_block_15
  have delta_block_16 : cntP 59 (61 - 59) = 1 := by decide +kernel
  have count_18 : Nat.count Nat.Prime 61 = 17 :=
    count_step 59 61 16 1 (by decide) (by decide) count_17 delta_block_16
  have delta_block_17 : cntP 61 (67 - 61) = 1 := by decide +kernel
  have count_19 : Nat.count Nat.Prime 67 = 18 :=
    count_step 61 67 17 1 (by decide) (by decide) count_18 delta_block_17
  have delta_block_18 : cntP 67 (71 - 67) = 1 := by decide +kernel
  have count_20 : Nat.count Nat.Prime 71 = 19 :=
    count_step 67 71 18 1 (by decide) (by decide) count_19 delta_block_18
  have delta_block_19 : cntP 71 (73 - 71) = 1 := by decide +kernel
  have count_21 : Nat.count Nat.Prime 73 = 20 :=
    count_step 71 73 19 1 (by decide) (by decide) count_20 delta_block_19
  have delta_block_20 : cntP 73 (79 - 73) = 1 := by decide +kernel
  have count_22 : Nat.count Nat.Prime 79 = 21 :=
    count_step 73 79 20 1 (by decide) (by decide) count_21 delta_block_20
  have delta_block_21 : cntP 79 (83 - 79) = 1 := by decide +kernel
  have count_23 : Nat.count Nat.Prime 83 = 22 :=
    count_step 79 83 21 1 (by decide) (by decide) count_22 delta_block_21
  have delta_block_22 : cntP 83 (89 - 83) = 1 := by decide +kernel
  have count_24 : Nat.count Nat.Prime 89 = 23 :=
    count_step 83 89 22 1 (by decide) (by decide) count_23 delta_block_22
  have delta_block_23 : cntP 89 (97 - 89) = 1 := by decide +kernel
  have count_25 : Nat.count Nat.Prime 97 = 24 :=
    count_step 89 97 23 1 (by decide) (by decide) count_24 delta_block_23
  have delta_block_24 : cntP 97 (101 - 97) = 1 := by decide +kernel
  have count_26 : Nat.count Nat.Prime 101 = 25 :=
    count_step 97 101 24 1 (by decide) (by decide) count_25 delta_block_24
  have delta_block_25 : cntP 101 (103 - 101) = 1 := by decide +kernel
  have count_27 : Nat.count Nat.Prime 103 = 26 :=
    count_step 101 103 25 1 (by decide) (by decide) count_26 delta_block_25
  have delta_block_26 : cntP 103 (107 - 103) = 1 := by decide +kernel
  have count_28 : Nat.count Nat.Prime 107 = 27 :=
    count_step 103 107 26 1 (by decide) (by decide) count_27 delta_block_26
  have delta_block_27 : cntP 107 (109 - 107) = 1 := by decide +kernel
  have count_29 : Nat.count Nat.Prime 109 = 28 :=
    count_step 107 109 27 1 (by decide) (by decide) count_28 delta_block_27
  have delta_block_28 : cntP 109 (113 - 109) = 1 := by decide +kernel
  have count_30 : Nat.count Nat.Prime 113 = 29 :=
    count_step 109 113 28 1 (by decide) (by decide) count_29 delta_block_28
  have delta_block_29 : cntP 113 (127 - 113) = 1 := by decide +kernel
  have count_31 : Nat.count Nat.Prime 127 = 30 :=
    count_step 113 127 29 1 (by decide) (by decide) count_30 delta_block_29
  have delta_block_30 : cntP 127 (131 - 127) = 1 := by decide +kernel
  have count_32 : Nat.count Nat.Prime 131 = 31 :=
    count_step 127 131 30 1 (by decide) (by decide) count_31 delta_block_30
  have delta_block_31 : cntP 131 (137 - 131) = 1 := by decide +kernel
  have count_33 : Nat.count Nat.Prime 137 = 32 :=
    count_step 131 137 31 1 (by decide) (by decide) count_32 delta_block_31
  have delta_block_32 : cntP 137 (139 - 137) = 1 := by decide +kernel
  have count_34 : Nat.count Nat.Prime 139 = 33 :=
    count_step 137 139 32 1 (by decide) (by decide) count_33 delta_block_32
  have delta_block_33 : cntP 139 (149 - 139) = 1 := by decide +kernel
  have count_35 : Nat.count Nat.Prime 149 = 34 :=
    count_step 139 149 33 1 (by decide) (by decide) count_34 delta_block_33
  have delta_block_34 : cntP 149 (151 - 149) = 1 := by decide +kernel
  have count_36 : Nat.count Nat.Prime 151 = 35 :=
    count_step 149 151 34 1 (by decide) (by decide) count_35 delta_block_34
  have delta_block_35 : cntP 151 (157 - 151) = 1 := by decide +kernel
  have count_37 : Nat.count Nat.Prime 157 = 36 :=
    count_step 151 157 35 1 (by decide) (by decide) count_36 delta_block_35
  have delta_block_36 : cntP 157 (163 - 157) = 1 := by decide +kernel
  have count_38 : Nat.count Nat.Prime 163 = 37 :=
    count_step 157 163 36 1 (by decide) (by decide) count_37 delta_block_36
  have delta_block_37 : cntP 163 (167 - 163) = 1 := by decide +kernel
  have count_39 : Nat.count Nat.Prime 167 = 38 :=
    count_step 163 167 37 1 (by decide) (by decide) count_38 delta_block_37
  have delta_block_38 : cntP 167 (173 - 167) = 1 := by decide +kernel
  have count_40 : Nat.count Nat.Prime 173 = 39 :=
    count_step 167 173 38 1 (by decide) (by decide) count_39 delta_block_38
  have delta_block_39 : cntP 173 (179 - 173) = 1 := by decide +kernel
  have count_41 : Nat.count Nat.Prime 179 = 40 :=
    count_step 173 179 39 1 (by decide) (by decide) count_40 delta_block_39
  have delta_block_40 : cntP 179 (181 - 179) = 1 := by decide +kernel
  have count_42 : Nat.count Nat.Prime 181 = 41 :=
    count_step 179 181 40 1 (by decide) (by decide) count_41 delta_block_40
  have delta_block_41 : cntP 181 (191 - 181) = 1 := by decide +kernel
  have count_43 : Nat.count Nat.Prime 191 = 42 :=
    count_step 181 191 41 1 (by decide) (by decide) count_42 delta_block_41
  have delta_block_42 : cntP 191 (193 - 191) = 1 := by decide +kernel
  have count_44 : Nat.count Nat.Prime 193 = 43 :=
    count_step 191 193 42 1 (by decide) (by decide) count_43 delta_block_42
  have delta_block_43 : cntP 193 (197 - 193) = 1 := by decide +kernel
  have count_45 : Nat.count Nat.Prime 197 = 44 :=
    count_step 193 197 43 1 (by decide) (by decide) count_44 delta_block_43
  have delta_block_44 : cntP 197 (199 - 197) = 1 := by decide +kernel
  have count_46 : Nat.count Nat.Prime 199 = 45 :=
    count_step 197 199 44 1 (by decide) (by decide) count_45 delta_block_44
  have delta_block_45 : cntP 199 (211 - 199) = 1 := by decide +kernel
  have count_47 : Nat.count Nat.Prime 211 = 46 :=
    count_step 199 211 45 1 (by decide) (by decide) count_46 delta_block_45
  have delta_block_46 : cntP 211 (223 - 211) = 1 := by decide +kernel
  have count_48 : Nat.count Nat.Prime 223 = 47 :=
    count_step 211 223 46 1 (by decide) (by decide) count_47 delta_block_46
  have delta_block_47 : cntP 223 (227 - 223) = 1 := by decide +kernel
  have count_49 : Nat.count Nat.Prime 227 = 48 :=
    count_step 223 227 47 1 (by decide) (by decide) count_48 delta_block_47
  have delta_block_48 : cntP 227 (229 - 227) = 1 := by decide +kernel
  have count_50 : Nat.count Nat.Prime 229 = 49 :=
    count_step 227 229 48 1 (by decide) (by decide) count_49 delta_block_48
  have delta_block_49 : cntP 229 (233 - 229) = 1 := by decide +kernel
  have count_51 : Nat.count Nat.Prime 233 = 50 :=
    count_step 229 233 49 1 (by decide) (by decide) count_50 delta_block_49
  have delta_block_50 : cntP 233 (239 - 233) = 1 := by decide +kernel
  have count_52 : Nat.count Nat.Prime 239 = 51 :=
    count_step 233 239 50 1 (by decide) (by decide) count_51 delta_block_50
  have delta_block_51 : cntP 239 (241 - 239) = 1 := by decide +kernel
  have count_53 : Nat.count Nat.Prime 241 = 52 :=
    count_step 239 241 51 1 (by decide) (by decide) count_52 delta_block_51
  have delta_block_52 : cntP 241 (251 - 241) = 1 := by decide +kernel
  have count_54 : Nat.count Nat.Prime 251 = 53 :=
    count_step 241 251 52 1 (by decide) (by decide) count_53 delta_block_52
  have delta_block_53 : cntP 251 (257 - 251) = 1 := by decide +kernel
  have count_55 : Nat.count Nat.Prime 257 = 54 :=
    count_step 251 257 53 1 (by decide) (by decide) count_54 delta_block_53
  have delta_block_54 : cntP 257 (263 - 257) = 1 := by decide +kernel
  have count_56 : Nat.count Nat.Prime 263 = 55 :=
    count_step 257 263 54 1 (by decide) (by decide) count_55 delta_block_54
  have delta_block_55 : cntP 263 (269 - 263) = 1 := by decide +kernel
  have count_57 : Nat.count Nat.Prime 269 = 56 :=
    count_step 263 269 55 1 (by decide) (by decide) count_56 delta_block_55
  have delta_block_56 : cntP 269 (271 - 269) = 1 := by decide +kernel
  have count_58 : Nat.count Nat.Prime 271 = 57 :=
    count_step 269 271 56 1 (by decide) (by decide) count_57 delta_block_56
  have delta_block_57 : cntP 271 (277 - 271) = 1 := by decide +kernel
  have count_59 : Nat.count Nat.Prime 277 = 58 :=
    count_step 271 277 57 1 (by decide) (by decide) count_58 delta_block_57
  have delta_block_58 : cntP 277 (281 - 277) = 1 := by decide +kernel
  have count_60 : Nat.count Nat.Prime 281 = 59 :=
    count_step 277 281 58 1 (by decide) (by decide) count_59 delta_block_58
  have delta_block_59 : cntP 281 (283 - 281) = 1 := by decide +kernel
  have count_61 : Nat.count Nat.Prime 283 = 60 :=
    count_step 281 283 59 1 (by decide) (by decide) count_60 delta_block_59
  have delta_block_60 : cntP 283 (293 - 283) = 1 := by decide +kernel
  have count_62 : Nat.count Nat.Prime 293 = 61 :=
    count_step 283 293 60 1 (by decide) (by decide) count_61 delta_block_60
  have delta_block_61 : cntP 293 (307 - 293) = 1 := by decide +kernel
  have count_63 : Nat.count Nat.Prime 307 = 62 :=
    count_step 293 307 61 1 (by decide) (by decide) count_62 delta_block_61
  have delta_block_62 : cntP 307 (311 - 307) = 1 := by decide +kernel
  have count_64 : Nat.count Nat.Prime 311 = 63 :=
    count_step 307 311 62 1 (by decide) (by decide) count_63 delta_block_62
  have delta_block_63 : cntP 311 (313 - 311) = 1 := by decide +kernel
  have count_65 : Nat.count Nat.Prime 313 = 64 :=
    count_step 311 313 63 1 (by decide) (by decide) count_64 delta_block_63
  have delta_block_64 : cntP 313 (317 - 313) = 1 := by decide +kernel
  have count_66 : Nat.count Nat.Prime 317 = 65 :=
    count_step 313 317 64 1 (by decide) (by decide) count_65 delta_block_64
  have delta_block_65 : cntP 317 (331 - 317) = 1 := by decide +kernel
  have count_67 : Nat.count Nat.Prime 331 = 66 :=
    count_step 317 331 65 1 (by decide) (by decide) count_66 delta_block_65
  have delta_block_66 : cntP 331 (337 - 331) = 1 := by decide +kernel
  have count_68 : Nat.count Nat.Prime 337 = 67 :=
    count_step 331 337 66 1 (by decide) (by decide) count_67 delta_block_66
  have delta_block_67 : cntP 337 (347 - 337) = 1 := by decide +kernel
  have count_69 : Nat.count Nat.Prime 347 = 68 :=
    count_step 337 347 67 1 (by decide) (by decide) count_68 delta_block_67
  have delta_block_68 : cntP 347 (349 - 347) = 1 := by decide +kernel
  have count_70 : Nat.count Nat.Prime 349 = 69 :=
    count_step 347 349 68 1 (by decide) (by decide) count_69 delta_block_68
  have delta_block_69 : cntP 349 (353 - 349) = 1 := by decide +kernel
  have count_71 : Nat.count Nat.Prime 353 = 70 :=
    count_step 349 353 69 1 (by decide) (by decide) count_70 delta_block_69
  have delta_block_70 : cntP 353 (359 - 353) = 1 := by decide +kernel
  have count_72 : Nat.count Nat.Prime 359 = 71 :=
    count_step 353 359 70 1 (by decide) (by decide) count_71 delta_block_70
  have delta_block_71 : cntP 359 (367 - 359) = 1 := by decide +kernel
  have count_73 : Nat.count Nat.Prime 367 = 72 :=
    count_step 359 367 71 1 (by decide) (by decide) count_72 delta_block_71
  have delta_block_72 : cntP 367 (373 - 367) = 1 := by decide +kernel
  have count_74 : Nat.count Nat.Prime 373 = 73 :=
    count_step 367 373 72 1 (by decide) (by decide) count_73 delta_block_72
  have delta_block_73 : cntP 373 (379 - 373) = 1 := by decide +kernel
  have count_75 : Nat.count Nat.Prime 379 = 74 :=
    count_step 373 379 73 1 (by decide) (by decide) count_74 delta_block_73
  have delta_block_74 : cntP 379 (383 - 379) = 1 := by decide +kernel
  have count_76 : Nat.count Nat.Prime 383 = 75 :=
    count_step 379 383 74 1 (by decide) (by decide) count_75 delta_block_74
  have delta_block_75 : cntP 383 (389 - 383) = 1 := by decide +kernel
  have count_77 : Nat.count Nat.Prime 389 = 76 :=
    count_step 383 389 75 1 (by decide) (by decide) count_76 delta_block_75
  have delta_block_76 : cntP 389 (397 - 389) = 1 := by decide +kernel
  have count_78 : Nat.count Nat.Prime 397 = 77 :=
    count_step 389 397 76 1 (by decide) (by decide) count_77 delta_block_76
  have delta_block_77 : cntP 397 (401 - 397) = 1 := by decide +kernel
  have count_79 : Nat.count Nat.Prime 401 = 78 :=
    count_step 397 401 77 1 (by decide) (by decide) count_78 delta_block_77
  have delta_block_78 : cntP 401 (409 - 401) = 1 := by decide +kernel
  have count_80 : Nat.count Nat.Prime 409 = 79 :=
    count_step 401 409 78 1 (by decide) (by decide) count_79 delta_block_78
  have delta_block_79 : cntP 409 (419 - 409) = 1 := by decide +kernel
  have count_81 : Nat.count Nat.Prime 419 = 80 :=
    count_step 409 419 79 1 (by decide) (by decide) count_80 delta_block_79
  have delta_block_80 : cntP 419 (421 - 419) = 1 := by decide +kernel
  have count_82 : Nat.count Nat.Prime 421 = 81 :=
    count_step 419 421 80 1 (by decide) (by decide) count_81 delta_block_80
  have delta_block_81 : cntP 421 (431 - 421) = 1 := by decide +kernel
  have count_83 : Nat.count Nat.Prime 431 = 82 :=
    count_step 421 431 81 1 (by decide) (by decide) count_82 delta_block_81
  have delta_block_82 : cntP 431 (433 - 431) = 1 := by decide +kernel
  have count_84 : Nat.count Nat.Prime 433 = 83 :=
    count_step 431 433 82 1 (by decide) (by decide) count_83 delta_block_82
  have delta_block_83 : cntP 433 (439 - 433) = 1 := by decide +kernel
  have count_85 : Nat.count Nat.Prime 439 = 84 :=
    count_step 433 439 83 1 (by decide) (by decide) count_84 delta_block_83
  have delta_block_84 : cntP 439 (443 - 439) = 1 := by decide +kernel
  have count_86 : Nat.count Nat.Prime 443 = 85 :=
    count_step 439 443 84 1 (by decide) (by decide) count_85 delta_block_84
  have delta_block_85 : cntP 443 (449 - 443) = 1 := by decide +kernel
  have count_87 : Nat.count Nat.Prime 449 = 86 :=
    count_step 443 449 85 1 (by decide) (by decide) count_86 delta_block_85
  have delta_block_86 : cntP 449 (457 - 449) = 1 := by decide +kernel
  have count_88 : Nat.count Nat.Prime 457 = 87 :=
    count_step 449 457 86 1 (by decide) (by decide) count_87 delta_block_86
  have delta_block_87 : cntP 457 (461 - 457) = 1 := by decide +kernel
  have count_89 : Nat.count Nat.Prime 461 = 88 :=
    count_step 457 461 87 1 (by decide) (by decide) count_88 delta_block_87
  have delta_block_88 : cntP 461 (463 - 461) = 1 := by decide +kernel
  have count_90 : Nat.count Nat.Prime 463 = 89 :=
    count_step 461 463 88 1 (by decide) (by decide) count_89 delta_block_88
  have delta_block_89 : cntP 463 (467 - 463) = 1 := by decide +kernel
  have count_91 : Nat.count Nat.Prime 467 = 90 :=
    count_step 463 467 89 1 (by decide) (by decide) count_90 delta_block_89
  have delta_block_90 : cntP 467 (479 - 467) = 1 := by decide +kernel
  have count_92 : Nat.count Nat.Prime 479 = 91 :=
    count_step 467 479 90 1 (by decide) (by decide) count_91 delta_block_90
  have delta_block_91 : cntP 479 (487 - 479) = 1 := by decide +kernel
  have count_93 : Nat.count Nat.Prime 487 = 92 :=
    count_step 479 487 91 1 (by decide) (by decide) count_92 delta_block_91
  have delta_block_92 : cntP 487 (491 - 487) = 1 := by decide +kernel
  have count_94 : Nat.count Nat.Prime 491 = 93 :=
    count_step 487 491 92 1 (by decide) (by decide) count_93 delta_block_92
  have delta_block_93 : cntP 491 (499 - 491) = 1 := by decide +kernel
  have count_95 : Nat.count Nat.Prime 499 = 94 :=
    count_step 491 499 93 1 (by decide) (by decide) count_94 delta_block_93
  have delta_block_94 : cntP 499 (503 - 499) = 1 := by decide +kernel
  have count_96 : Nat.count Nat.Prime 503 = 95 :=
    count_step 499 503 94 1 (by decide) (by decide) count_95 delta_block_94
  have delta_block_95 : cntP 503 (509 - 503) = 1 := by decide +kernel
  have count_97 : Nat.count Nat.Prime 509 = 96 :=
    count_step 503 509 95 1 (by decide) (by decide) count_96 delta_block_95
  have delta_block_96 : cntP 509 (521 - 509) = 1 := by decide +kernel
  have count_98 : Nat.count Nat.Prime 521 = 97 :=
    count_step 509 521 96 1 (by decide) (by decide) count_97 delta_block_96
  have delta_block_97 : cntP 521 (523 - 521) = 1 := by decide +kernel
  have count_99 : Nat.count Nat.Prime 523 = 98 :=
    count_step 521 523 97 1 (by decide) (by decide) count_98 delta_block_97
  have delta_block_98 : cntP 523 (541 - 523) = 1 := by decide +kernel
  have count_100 : Nat.count Nat.Prime 541 = 99 :=
    count_step 523 541 98 1 (by decide) (by decide) count_99 delta_block_98
  have delta_block_99 : cntP 541 (547 - 541) = 1 := by decide +kernel
  have count_101 : Nat.count Nat.Prime 547 = 100 :=
    count_step 541 547 99 1 (by decide) (by decide) count_100 delta_block_99
  have delta_block_100 : cntP 547 (557 - 547) = 1 := by decide +kernel
  have count_102 : Nat.count Nat.Prime 557 = 101 :=
    count_step 547 557 100 1 (by decide) (by decide) count_101 delta_block_100
  have delta_block_101 : cntP 557 (563 - 557) = 1 := by decide +kernel
  have count_103 : Nat.count Nat.Prime 563 = 102 :=
    count_step 557 563 101 1 (by decide) (by decide) count_102 delta_block_101
  have delta_block_102 : cntP 563 (569 - 563) = 1 := by decide +kernel
  have count_104 : Nat.count Nat.Prime 569 = 103 :=
    count_step 563 569 102 1 (by decide) (by decide) count_103 delta_block_102
  have delta_block_103 : cntP 569 (571 - 569) = 1 := by decide +kernel
  have count_105 : Nat.count Nat.Prime 571 = 104 :=
    count_step 569 571 103 1 (by decide) (by decide) count_104 delta_block_103
  have delta_block_104 : cntP 571 (577 - 571) = 1 := by decide +kernel
  have count_106 : Nat.count Nat.Prime 577 = 105 :=
    count_step 571 577 104 1 (by decide) (by decide) count_105 delta_block_104
  have delta_block_105 : cntP 577 (587 - 577) = 1 := by decide +kernel
  have count_107 : Nat.count Nat.Prime 587 = 106 :=
    count_step 577 587 105 1 (by decide) (by decide) count_106 delta_block_105
  have delta_block_106 : cntP 587 (593 - 587) = 1 := by decide +kernel
  have count_108 : Nat.count Nat.Prime 593 = 107 :=
    count_step 587 593 106 1 (by decide) (by decide) count_107 delta_block_106
  have delta_block_107 : cntP 593 (599 - 593) = 1 := by decide +kernel
  have count_109 : Nat.count Nat.Prime 599 = 108 :=
    count_step 593 599 107 1 (by decide) (by decide) count_108 delta_block_107
  have delta_block_108 : cntP 599 (601 - 599) = 1 := by decide +kernel
  have count_110 : Nat.count Nat.Prime 601 = 109 :=
    count_step 599 601 108 1 (by decide) (by decide) count_109 delta_block_108
  have delta_block_109 : cntP 601 (607 - 601) = 1 := by decide +kernel
  have count_111 : Nat.count Nat.Prime 607 = 110 :=
    count_step 601 607 109 1 (by decide) (by decide) count_110 delta_block_109
  have delta_block_110 : cntP 607 (613 - 607) = 1 := by decide +kernel
  have count_112 : Nat.count Nat.Prime 613 = 111 :=
    count_step 607 613 110 1 (by decide) (by decide) count_111 delta_block_110
  have delta_block_111 : cntP 613 (617 - 613) = 1 := by decide +kernel
  have count_113 : Nat.count Nat.Prime 617 = 112 :=
    count_step 613 617 111 1 (by decide) (by decide) count_112 delta_block_111
  have delta_block_112 : cntP 617 (619 - 617) = 1 := by decide +kernel
  have count_114 : Nat.count Nat.Prime 619 = 113 :=
    count_step 617 619 112 1 (by decide) (by decide) count_113 delta_block_112
  have delta_block_113 : cntP 619 (631 - 619) = 1 := by decide +kernel
  have count_115 : Nat.count Nat.Prime 631 = 114 :=
    count_step 619 631 113 1 (by decide) (by decide) count_114 delta_block_113
  have delta_block_114 : cntP 631 (641 - 631) = 1 := by decide +kernel
  have count_116 : Nat.count Nat.Prime 641 = 115 :=
    count_step 631 641 114 1 (by decide) (by decide) count_115 delta_block_114
  have delta_block_115 : cntP 641 (643 - 641) = 1 := by decide +kernel
  have count_117 : Nat.count Nat.Prime 643 = 116 :=
    count_step 641 643 115 1 (by decide) (by decide) count_116 delta_block_115
  have delta_block_116 : cntP 643 (647 - 643) = 1 := by decide +kernel
  have count_118 : Nat.count Nat.Prime 647 = 117 :=
    count_step 643 647 116 1 (by decide) (by decide) count_117 delta_block_116
  have delta_block_117 : cntP 647 (653 - 647) = 1 := by decide +kernel
  have count_119 : Nat.count Nat.Prime 653 = 118 :=
    count_step 647 653 117 1 (by decide) (by decide) count_118 delta_block_117
  have delta_block_118 : cntP 653 (659 - 653) = 1 := by decide +kernel
  have count_120 : Nat.count Nat.Prime 659 = 119 :=
    count_step 653 659 118 1 (by decide) (by decide) count_119 delta_block_118
  have delta_block_119 : cntP 659 (661 - 659) = 1 := by decide +kernel
  have count_121 : Nat.count Nat.Prime 661 = 120 :=
    count_step 659 661 119 1 (by decide) (by decide) count_120 delta_block_119
  have delta_block_120 : cntP 661 (673 - 661) = 1 := by decide +kernel
  have count_122 : Nat.count Nat.Prime 673 = 121 :=
    count_step 661 673 120 1 (by decide) (by decide) count_121 delta_block_120
  have delta_block_121 : cntP 673 (677 - 673) = 1 := by decide +kernel
  have count_123 : Nat.count Nat.Prime 677 = 122 :=
    count_step 673 677 121 1 (by decide) (by decide) count_122 delta_block_121
  have delta_block_122 : cntP 677 (683 - 677) = 1 := by decide +kernel
  have count_124 : Nat.count Nat.Prime 683 = 123 :=
    count_step 677 683 122 1 (by decide) (by decide) count_123 delta_block_122
  have delta_block_123 : cntP 683 (701 - 683) = 2 := by decide +kernel
  have count_126 : Nat.count Nat.Prime 701 = 125 :=
    count_step 683 701 123 2 (by decide) (by decide) count_124 delta_block_123
  have delta_block_124 : cntP 701 (709 - 701) = 1 := by decide +kernel
  have count_127 : Nat.count Nat.Prime 709 = 126 :=
    count_step 701 709 125 1 (by decide) (by decide) count_126 delta_block_124
  have delta_block_125 : cntP 709 (719 - 709) = 1 := by decide +kernel
  have count_128 : Nat.count Nat.Prime 719 = 127 :=
    count_step 709 719 126 1 (by decide) (by decide) count_127 delta_block_125
  have delta_block_126 : cntP 719 (727 - 719) = 1 := by decide +kernel
  have count_129 : Nat.count Nat.Prime 727 = 128 :=
    count_step 719 727 127 1 (by decide) (by decide) count_128 delta_block_126
  have delta_block_127 : cntP 727 (739 - 727) = 2 := by decide +kernel
  have count_131 : Nat.count Nat.Prime 739 = 130 :=
    count_step 727 739 128 2 (by decide) (by decide) count_129 delta_block_127
  have delta_block_128 : cntP 739 (743 - 739) = 1 := by decide +kernel
  have count_132 : Nat.count Nat.Prime 743 = 131 :=
    count_step 739 743 130 1 (by decide) (by decide) count_131 delta_block_128
  have delta_block_129 : cntP 743 (751 - 743) = 1 := by decide +kernel
  have count_133 : Nat.count Nat.Prime 751 = 132 :=
    count_step 743 751 131 1 (by decide) (by decide) count_132 delta_block_129
  have delta_block_130 : cntP 751 (757 - 751) = 1 := by decide +kernel
  have count_134 : Nat.count Nat.Prime 757 = 133 :=
    count_step 751 757 132 1 (by decide) (by decide) count_133 delta_block_130
  have delta_block_131 : cntP 757 (761 - 757) = 1 := by decide +kernel
  have count_135 : Nat.count Nat.Prime 761 = 134 :=
    count_step 757 761 133 1 (by decide) (by decide) count_134 delta_block_131
  have delta_block_132 : cntP 761 (769 - 761) = 1 := by decide +kernel
  have count_136 : Nat.count Nat.Prime 769 = 135 :=
    count_step 761 769 134 1 (by decide) (by decide) count_135 delta_block_132
  have delta_block_133 : cntP 769 (811 - 769) = 5 := by decide +kernel
  have count_141 : Nat.count Nat.Prime 811 = 140 :=
    count_step 769 811 135 5 (by decide) (by decide) count_136 delta_block_133
  have delta_block_134 : cntP 811 (823 - 811) = 2 := by decide +kernel
  have count_143 : Nat.count Nat.Prime 823 = 142 :=
    count_step 811 823 140 2 (by decide) (by decide) count_141 delta_block_134
  have delta_block_135 : cntP 823 (827 - 823) = 1 := by decide +kernel
  have count_144 : Nat.count Nat.Prime 827 = 143 :=
    count_step 823 827 142 1 (by decide) (by decide) count_143 delta_block_135
  have delta_block_136 : cntP 827 (829 - 827) = 1 := by decide +kernel
  have count_145 : Nat.count Nat.Prime 829 = 144 :=
    count_step 827 829 143 1 (by decide) (by decide) count_144 delta_block_136
  have delta_block_137 : cntP 829 (853 - 829) = 2 := by decide +kernel
  have count_147 : Nat.count Nat.Prime 853 = 146 :=
    count_step 829 853 144 2 (by decide) (by decide) count_145 delta_block_137
  have delta_block_138 : cntP 853 (857 - 853) = 1 := by decide +kernel
  have count_148 : Nat.count Nat.Prime 857 = 147 :=
    count_step 853 857 146 1 (by decide) (by decide) count_147 delta_block_138
  have delta_block_139 : cntP 857 (859 - 857) = 1 := by decide +kernel
  have count_149 : Nat.count Nat.Prime 859 = 148 :=
    count_step 857 859 147 1 (by decide) (by decide) count_148 delta_block_139
  have delta_block_140 : cntP 859 (863 - 859) = 1 := by decide +kernel
  have count_150 : Nat.count Nat.Prime 863 = 149 :=
    count_step 859 863 148 1 (by decide) (by decide) count_149 delta_block_140
  have delta_block_141 : cntP 863 (877 - 863) = 1 := by decide +kernel
  have count_151 : Nat.count Nat.Prime 877 = 150 :=
    count_step 863 877 149 1 (by decide) (by decide) count_150 delta_block_141
  have delta_block_142 : cntP 877 (881 - 877) = 1 := by decide +kernel
  have count_152 : Nat.count Nat.Prime 881 = 151 :=
    count_step 877 881 150 1 (by decide) (by decide) count_151 delta_block_142
  have delta_block_143 : cntP 881 (883 - 881) = 1 := by decide +kernel
  have count_153 : Nat.count Nat.Prime 883 = 152 :=
    count_step 881 883 151 1 (by decide) (by decide) count_152 delta_block_143
  have delta_block_144 : cntP 883 (907 - 883) = 2 := by decide +kernel
  have count_155 : Nat.count Nat.Prime 907 = 154 :=
    count_step 883 907 152 2 (by decide) (by decide) count_153 delta_block_144
  have delta_block_145 : cntP 907 (911 - 907) = 1 := by decide +kernel
  have count_156 : Nat.count Nat.Prime 911 = 155 :=
    count_step 907 911 154 1 (by decide) (by decide) count_155 delta_block_145
  have delta_block_146 : cntP 911 (929 - 911) = 2 := by decide +kernel
  have count_158 : Nat.count Nat.Prime 929 = 157 :=
    count_step 911 929 155 2 (by decide) (by decide) count_156 delta_block_146
  have delta_block_147 : cntP 929 (937 - 929) = 1 := by decide +kernel
  have count_159 : Nat.count Nat.Prime 937 = 158 :=
    count_step 929 937 157 1 (by decide) (by decide) count_158 delta_block_147
  have delta_block_148 : cntP 937 (941 - 937) = 1 := by decide +kernel
  have count_160 : Nat.count Nat.Prime 941 = 159 :=
    count_step 937 941 158 1 (by decide) (by decide) count_159 delta_block_148
  have delta_block_149 : cntP 941 (947 - 941) = 1 := by decide +kernel
  have count_161 : Nat.count Nat.Prime 947 = 160 :=
    count_step 941 947 159 1 (by decide) (by decide) count_160 delta_block_149
  have delta_block_150 : cntP 947 (953 - 947) = 1 := by decide +kernel
  have count_162 : Nat.count Nat.Prime 953 = 161 :=
    count_step 947 953 160 1 (by decide) (by decide) count_161 delta_block_150
  have delta_block_151 : cntP 953 (967 - 953) = 1 := by decide +kernel
  have count_163 : Nat.count Nat.Prime 967 = 162 :=
    count_step 953 967 161 1 (by decide) (by decide) count_162 delta_block_151
  have delta_block_152 : cntP 967 (983 - 967) = 3 := by decide +kernel
  have count_166 : Nat.count Nat.Prime 983 = 165 :=
    count_step 967 983 162 3 (by decide) (by decide) count_163 delta_block_152
  have delta_block_153 : cntP 983 (991 - 983) = 1 := by decide +kernel
  have count_167 : Nat.count Nat.Prime 991 = 166 :=
    count_step 983 991 165 1 (by decide) (by decide) count_166 delta_block_153
  have delta_block_154 : cntP 991 (1013 - 991) = 3 := by decide +kernel
  have count_170 : Nat.count Nat.Prime 1013 = 169 :=
    count_step 991 1013 166 3 (by decide) (by decide) count_167 delta_block_154
  have delta_block_155 : cntP 1013 (1019 - 1013) = 1 := by decide +kernel
  have count_171 : Nat.count Nat.Prime 1019 = 170 :=
    count_step 1013 1019 169 1 (by decide) (by decide) count_170 delta_block_155
  have delta_block_156 : cntP 1019 (1049 - 1019) = 5 := by decide +kernel
  have count_176 : Nat.count Nat.Prime 1049 = 175 :=
    count_step 1019 1049 170 5 (by decide) (by decide) count_171 delta_block_156
  have delta_block_157 : cntP 1049 (1069 - 1049) = 4 := by decide +kernel
  have count_180 : Nat.count Nat.Prime 1069 = 179 :=
    count_step 1049 1069 175 4 (by decide) (by decide) count_176 delta_block_157
  have delta_block_158 : cntP 1069 (1123 - 1069) = 8 := by decide +kernel
  have count_188 : Nat.count Nat.Prime 1123 = 187 :=
    count_step 1069 1123 179 8 (by decide) (by decide) count_180 delta_block_158
  have delta_block_159 : cntP 1123 (1129 - 1123) = 1 := by decide +kernel
  have count_189 : Nat.count Nat.Prime 1129 = 188 :=
    count_step 1123 1129 187 1 (by decide) (by decide) count_188 delta_block_159
  have delta_block_160 : cntP 1129 (1151 - 1129) = 1 := by decide +kernel
  have count_190 : Nat.count Nat.Prime 1151 = 189 :=
    count_step 1129 1151 188 1 (by decide) (by decide) count_189 delta_block_160
  have delta_block_161 : cntP 1151 (1153 - 1151) = 1 := by decide +kernel
  have count_191 : Nat.count Nat.Prime 1153 = 190 :=
    count_step 1151 1153 189 1 (by decide) (by decide) count_190 delta_block_161
  have delta_block_162 : cntP 1153 (1163 - 1153) = 1 := by decide +kernel
  have count_192 : Nat.count Nat.Prime 1163 = 191 :=
    count_step 1153 1163 190 1 (by decide) (by decide) count_191 delta_block_162
  have delta_block_163 : cntP 1163 (1171 - 1163) = 1 := by decide +kernel
  have count_193 : Nat.count Nat.Prime 1171 = 192 :=
    count_step 1163 1171 191 1 (by decide) (by decide) count_192 delta_block_163
  have delta_block_164 : cntP 1171 (1213 - 1171) = 5 := by decide +kernel
  have count_198 : Nat.count Nat.Prime 1213 = 197 :=
    count_step 1171 1213 192 5 (by decide) (by decide) count_193 delta_block_164
  have delta_block_165 : cntP 1213 (1223 - 1213) = 2 := by decide +kernel
  have count_200 : Nat.count Nat.Prime 1223 = 199 :=
    count_step 1213 1223 197 2 (by decide) (by decide) count_198 delta_block_165
  have delta_block_166 : cntP 1223 (1237 - 1223) = 3 := by decide +kernel
  have count_203 : Nat.count Nat.Prime 1237 = 202 :=
    count_step 1223 1237 199 3 (by decide) (by decide) count_200 delta_block_166
  have delta_block_167 : cntP 1237 (1249 - 1237) = 1 := by decide +kernel
  have count_204 : Nat.count Nat.Prime 1249 = 203 :=
    count_step 1237 1249 202 1 (by decide) (by decide) count_203 delta_block_167
  have delta_block_168 : cntP 1249 (1301 - 1249) = 8 := by decide +kernel
  have count_212 : Nat.count Nat.Prime 1301 = 211 :=
    count_step 1249 1301 203 8 (by decide) (by decide) count_204 delta_block_168
  have delta_block_169 : cntP 1301 (1429 - 1301) = 14 := by decide +kernel
  have count_block_169 : Nat.count Nat.Prime 1429 = 225 :=
    count_step 1301 1429 211 14 (by decide) (by decide) count_212 delta_block_169
  have delta_block_170 : cntP 1429 (1433 - 1429) = 1 := by decide +kernel
  have count_227 : Nat.count Nat.Prime 1433 = 226 :=
    count_step 1429 1433 225 1 (by decide) (by decide) count_block_169 delta_block_170
  have delta_block_171 : cntP 1433 (1439 - 1433) = 1 := by decide +kernel
  have count_228 : Nat.count Nat.Prime 1439 = 227 :=
    count_step 1433 1439 226 1 (by decide) (by decide) count_227 delta_block_171
  have delta_block_172 : cntP 1439 (1523 - 1439) = 13 := by decide +kernel
  have count_241 : Nat.count Nat.Prime 1523 = 240 :=
    count_step 1439 1523 227 13 (by decide) (by decide) count_228 delta_block_172
  have delta_block_173 : cntP 1523 (1651 - 1523) = 19 := by decide +kernel
  have count_block_173 : Nat.count Nat.Prime 1651 = 259 :=
    count_step 1523 1651 240 19 (by decide) (by decide) count_241 delta_block_173
  have delta_block_174 : cntP 1651 (1657 - 1651) = 0 := by decide +kernel
  have count_260 : Nat.count Nat.Prime 1657 = 259 :=
    count_step 1651 1657 259 0 (by decide) (by decide) count_block_173 delta_block_174
  have delta_block_175 : cntP 1657 (1733 - 1657) = 10 := by decide +kernel
  have count_270 : Nat.count Nat.Prime 1733 = 269 :=
    count_step 1657 1733 259 10 (by decide) (by decide) count_260 delta_block_175
  have delta_block_176 : cntP 1733 (1831 - 1733) = 12 := by decide +kernel
  have count_282 : Nat.count Nat.Prime 1831 = 281 :=
    count_step 1733 1831 269 12 (by decide) (by decide) count_270 delta_block_176
  have delta_block_177 : cntP 1831 (1867 - 1831) = 3 := by decide +kernel
  have count_285 : Nat.count Nat.Prime 1867 = 284 :=
    count_step 1831 1867 281 3 (by decide) (by decide) count_282 delta_block_177
  have delta_block_178 : cntP 1867 (1995 - 1867) = 17 := by decide +kernel
  have count_block_178 : Nat.count Nat.Prime 1995 = 301 :=
    count_step 1867 1995 284 17 (by decide) (by decide) count_285 delta_block_178
  have delta_block_179 : cntP 1995 (2069 - 1995) = 10 := by decide +kernel
  have count_312 : Nat.count Nat.Prime 2069 = 311 :=
    count_step 1995 2069 301 10 (by decide) (by decide) count_block_178 delta_block_179
  have delta_block_180 : cntP 2069 (2197 - 2069) = 16 := by decide +kernel
  have count_block_180 : Nat.count Nat.Prime 2197 = 327 :=
    count_step 2069 2197 311 16 (by decide) (by decide) count_312 delta_block_180
  have delta_block_181 : cntP 2197 (2325 - 2197) = 17 := by decide +kernel
  have count_block_181 : Nat.count Nat.Prime 2325 = 344 :=
    count_step 2197 2325 327 17 (by decide) (by decide) count_block_180 delta_block_181
  have delta_block_182 : cntP 2325 (2357 - 2325) = 5 := by decide +kernel
  have count_350 : Nat.count Nat.Prime 2357 = 349 :=
    count_step 2325 2357 344 5 (by decide) (by decide) count_block_181 delta_block_182
  have delta_block_183 : cntP 2357 (2485 - 2357) = 18 := by decide +kernel
  have count_block_183 : Nat.count Nat.Prime 2485 = 367 :=
    count_step 2357 2485 349 18 (by decide) (by decide) count_350 delta_block_183
  have delta_block_184 : cntP 2485 (2613 - 2485) = 12 := by decide +kernel
  have count_block_184 : Nat.count Nat.Prime 2613 = 379 :=
    count_step 2485 2613 367 12 (by decide) (by decide) count_block_183 delta_block_184
  have delta_block_185 : cntP 2613 (2657 - 2613) = 4 := by decide +kernel
  have count_384 : Nat.count Nat.Prime 2657 = 383 :=
    count_step 2613 2657 379 4 (by decide) (by decide) count_block_184 delta_block_185
  have delta_block_186 : cntP 2657 (2785 - 2657) = 21 := by decide +kernel
  have count_block_186 : Nat.count Nat.Prime 2785 = 404 :=
    count_step 2657 2785 383 21 (by decide) (by decide) count_384 delta_block_186
  have delta_block_187 : cntP 2785 (2819 - 2785) = 5 := by decide +kernel
  have count_410 : Nat.count Nat.Prime 2819 = 409 :=
    count_step 2785 2819 404 5 (by decide) (by decide) count_block_186 delta_block_187
  have delta_block_188 : cntP 2819 (2903 - 2819) = 10 := by decide +kernel
  have count_420 : Nat.count Nat.Prime 2903 = 419 :=
    count_step 2819 2903 409 10 (by decide) (by decide) count_410 delta_block_188
  have delta_block_189 : cntP 2903 (3023 - 2903) = 14 := by decide +kernel
  have count_434 : Nat.count Nat.Prime 3023 = 433 :=
    count_step 2903 3023 419 14 (by decide) (by decide) count_420 delta_block_189
  have delta_block_190 : cntP 3023 (3151 - 3023) = 13 := by decide +kernel
  have count_block_190 : Nat.count Nat.Prime 3151 = 446 :=
    count_step 3023 3151 433 13 (by decide) (by decide) count_434 delta_block_190
  have delta_block_191 : cntP 3151 (3181 - 3151) = 3 := by decide +kernel
  have count_450 : Nat.count Nat.Prime 3181 = 449 :=
    count_step 3151 3181 446 3 (by decide) (by decide) count_block_190 delta_block_191
  have delta_block_192 : cntP 3181 (3251 - 3181) = 8 := by decide +kernel
  have count_458 : Nat.count Nat.Prime 3251 = 457 :=
    count_step 3181 3251 449 8 (by decide) (by decide) count_450 delta_block_192
  have delta_block_193 : cntP 3251 (3271 - 3251) = 4 := by decide +kernel
  have count_462 : Nat.count Nat.Prime 3271 = 461 :=
    count_step 3251 3271 457 4 (by decide) (by decide) count_458 delta_block_193
  have delta_block_194 : cntP 3271 (3399 - 3271) = 17 := by decide +kernel
  have count_block_194 : Nat.count Nat.Prime 3399 = 478 :=
    count_step 3271 3399 461 17 (by decide) (by decide) count_462 delta_block_194
  have delta_block_195 : cntP 3399 (3527 - 3399) = 13 := by decide +kernel
  have count_492 : Nat.count Nat.Prime 3527 = 491 :=
    count_step 3399 3527 478 13 (by decide) (by decide) count_block_194 delta_block_195
  have delta_block_196 : cntP 3527 (3607 - 3527) = 12 := by decide +kernel
  have count_504 : Nat.count Nat.Prime 3607 = 503 :=
    count_step 3527 3607 491 12 (by decide) (by decide) count_492 delta_block_196
  have delta_block_197 : cntP 3607 (3643 - 3607) = 6 := by decide +kernel
  have count_510 : Nat.count Nat.Prime 3643 = 509 :=
    count_step 3607 3643 503 6 (by decide) (by decide) count_504 delta_block_197
  have delta_block_198 : cntP 3643 (3739 - 3643) = 12 := by decide +kernel
  have count_522 : Nat.count Nat.Prime 3739 = 521 :=
    count_step 3643 3739 509 12 (by decide) (by decide) count_510 delta_block_198
  have delta_block_199 : cntP 3739 (3867 - 3739) = 15 := by decide +kernel
  have count_block_199 : Nat.count Nat.Prime 3867 = 536 :=
    count_step 3739 3867 521 15 (by decide) (by decide) count_522 delta_block_199
  have delta_block_200 : cntP 3867 (3995 - 3867) = 14 := by decide +kernel
  have count_block_200 : Nat.count Nat.Prime 3995 = 550 :=
    count_step 3867 3995 536 14 (by decide) (by decide) count_block_199 delta_block_200
  have delta_block_201 : cntP 3995 (4093 - 3995) = 13 := by decide +kernel
  have count_564 : Nat.count Nat.Prime 4093 = 563 :=
    count_step 3995 4093 550 13 (by decide) (by decide) count_block_200 delta_block_201
  have delta_block_202 : cntP 4093 (4157 - 4093) = 8 := by decide +kernel
  have count_572 : Nat.count Nat.Prime 4157 = 571 :=
    count_step 4093 4157 563 8 (by decide) (by decide) count_564 delta_block_202
  have delta_block_203 : cntP 4157 (4283 - 4157) = 16 := by decide +kernel
  have count_588 : Nat.count Nat.Prime 4283 = 587 :=
    count_step 4157 4283 571 16 (by decide) (by decide) count_572 delta_block_203
  have delta_block_204 : cntP 4283 (4349 - 4283) = 6 := by decide +kernel
  have count_594 : Nat.count Nat.Prime 4349 = 593 :=
    count_step 4283 4349 587 6 (by decide) (by decide) count_588 delta_block_204
  have delta_block_205 : cntP 4349 (4409 - 4349) = 6 := by decide +kernel
  have count_600 : Nat.count Nat.Prime 4409 = 599 :=
    count_step 4349 4409 593 6 (by decide) (by decide) count_594 delta_block_205
  have delta_block_206 : cntP 4409 (4537 - 4409) = 16 := by decide +kernel
  have count_block_206 : Nat.count Nat.Prime 4537 = 615 :=
    count_step 4409 4537 599 16 (by decide) (by decide) count_600 delta_block_206
  have delta_block_207 : cntP 4537 (4561 - 4537) = 2 := by decide +kernel
  have count_618 : Nat.count Nat.Prime 4561 = 617 :=
    count_step 4537 4561 615 2 (by decide) (by decide) count_block_206 delta_block_207
  have delta_block_208 : cntP 4561 (4689 - 4561) = 16 := by decide +kernel
  have count_block_208 : Nat.count Nat.Prime 4689 = 633 :=
    count_step 4561 4689 617 16 (by decide) (by decide) count_618 delta_block_208
  have delta_block_209 : cntP 4689 (4817 - 4689) = 15 := by decide +kernel
  have count_block_209 : Nat.count Nat.Prime 4817 = 648 :=
    count_step 4689 4817 633 15 (by decide) (by decide) count_block_208 delta_block_209
  have delta_block_210 : cntP 4817 (4945 - 4817) = 13 := by decide +kernel
  have count_block_210 : Nat.count Nat.Prime 4945 = 661 :=
    count_step 4817 4945 648 13 (by decide) (by decide) count_block_209 delta_block_210
  have delta_block_211 : cntP 4945 (5073 - 4945) = 16 := by decide +kernel
  have count_block_211 : Nat.count Nat.Prime 5073 = 677 :=
    count_step 4945 5073 661 16 (by decide) (by decide) count_block_210 delta_block_211
  have delta_block_212 : cntP 5073 (5201 - 5073) = 15 := by decide +kernel
  have count_block_212 : Nat.count Nat.Prime 5201 = 692 :=
    count_step 5073 5201 677 15 (by decide) (by decide) count_block_211 delta_block_212
  have delta_block_213 : cntP 5201 (5329 - 5201) = 13 := by decide +kernel
  have count_block_213 : Nat.count Nat.Prime 5329 = 705 :=
    count_step 5201 5329 692 13 (by decide) (by decide) count_block_212 delta_block_213
  have delta_block_214 : cntP 5329 (5443 - 5329) = 14 := by decide +kernel
  have count_720 : Nat.count Nat.Prime 5443 = 719 :=
    count_step 5329 5443 705 14 (by decide) (by decide) count_block_213 delta_block_214
  have delta_block_215 : cntP 5443 (5571 - 5443) = 16 := by decide +kernel
  have count_block_215 : Nat.count Nat.Prime 5571 = 735 :=
    count_step 5443 5571 719 16 (by decide) (by decide) count_720 delta_block_215
  have delta_block_216 : cntP 5571 (5639 - 5571) = 4 := by decide +kernel
  have count_740 : Nat.count Nat.Prime 5639 = 739 :=
    count_step 5571 5639 735 4 (by decide) (by decide) count_block_215 delta_block_216
  have delta_block_217 : cntP 5639 (5653 - 5639) = 4 := by decide +kernel
  have count_744 : Nat.count Nat.Prime 5653 = 743 :=
    count_step 5639 5653 739 4 (by decide) (by decide) count_740 delta_block_217
  have delta_block_218 : cntP 5653 (5781 - 5653) = 15 := by decide +kernel
  have count_block_218 : Nat.count Nat.Prime 5781 = 758 :=
    count_step 5653 5781 743 15 (by decide) (by decide) count_744 delta_block_218
  have delta_block_219 : cntP 5781 (5807 - 5781) = 3 := by decide +kernel
  have count_762 : Nat.count Nat.Prime 5807 = 761 :=
    count_step 5781 5807 758 3 (by decide) (by decide) count_block_218 delta_block_219
  have delta_block_220 : cntP 5807 (5879 - 5807) = 12 := by decide +kernel
  have count_774 : Nat.count Nat.Prime 5879 = 773 :=
    count_step 5807 5879 761 12 (by decide) (by decide) count_762 delta_block_220
  have delta_block_221 : cntP 5879 (6007 - 5879) = 10 := by decide +kernel
  have count_block_221 : Nat.count Nat.Prime 6007 = 783 :=
    count_step 5879 6007 773 10 (by decide) (by decide) count_774 delta_block_221
  have delta_block_222 : cntP 6007 (6135 - 6007) = 17 := by decide +kernel
  have count_block_222 : Nat.count Nat.Prime 6135 = 800 :=
    count_step 6007 6135 783 17 (by decide) (by decide) count_block_221 delta_block_222
  have delta_block_223 : cntP 6135 (6263 - 6135) = 13 := by decide +kernel
  have count_block_223 : Nat.count Nat.Prime 6263 = 813 :=
    count_step 6135 6263 800 13 (by decide) (by decide) count_block_222 delta_block_223
  have delta_block_224 : cntP 6263 (6359 - 6263) = 14 := by decide +kernel
  have count_828 : Nat.count Nat.Prime 6359 = 827 :=
    count_step 6263 6359 813 14 (by decide) (by decide) count_block_223 delta_block_224
  have delta_block_225 : cntP 6359 (6487 - 6359) = 14 := by decide +kernel
  have count_block_225 : Nat.count Nat.Prime 6487 = 841 :=
    count_step 6359 6487 827 14 (by decide) (by decide) count_828 delta_block_225
  have delta_block_226 : cntP 6487 (6615 - 6487) = 13 := by decide +kernel
  have count_block_226 : Nat.count Nat.Prime 6615 = 854 :=
    count_step 6487 6615 841 13 (by decide) (by decide) count_block_225 delta_block_226
  have delta_block_227 : cntP 6615 (6659 - 6615) = 3 := by decide +kernel
  have count_858 : Nat.count Nat.Prime 6659 = 857 :=
    count_step 6615 6659 854 3 (by decide) (by decide) count_block_226 delta_block_227
  have delta_block_228 : cntP 6659 (6787 - 6659) = 16 := by decide +kernel
  have count_block_228 : Nat.count Nat.Prime 6787 = 873 :=
    count_step 6659 6787 857 16 (by decide) (by decide) count_858 delta_block_228
  have delta_block_229 : cntP 6787 (6869 - 6787) = 10 := by decide +kernel
  have count_884 : Nat.count Nat.Prime 6869 = 883 :=
    count_step 6787 6869 873 10 (by decide) (by decide) count_block_228 delta_block_229
  have delta_block_230 : cntP 6869 (6997 - 6869) = 16 := by decide +kernel
  have count_block_230 : Nat.count Nat.Prime 6997 = 899 :=
    count_step 6869 6997 883 16 (by decide) (by decide) count_884 delta_block_230
  have delta_block_231 : cntP 6997 (7125 - 6997) = 13 := by decide +kernel
  have count_block_231 : Nat.count Nat.Prime 7125 = 912 :=
    count_step 6997 7125 899 13 (by decide) (by decide) count_block_230 delta_block_231
  have delta_block_232 : cntP 7125 (7253 - 7125) = 15 := by decide +kernel
  have count_block_232 : Nat.count Nat.Prime 7253 = 927 :=
    count_step 7125 7253 912 15 (by decide) (by decide) count_block_231 delta_block_232
  have delta_block_233 : cntP 7253 (7381 - 7253) = 11 := by decide +kernel
  have count_block_233 : Nat.count Nat.Prime 7381 = 938 :=
    count_step 7253 7381 927 11 (by decide) (by decide) count_block_232 delta_block_233
  have delta_block_234 : cntP 7381 (7509 - 7381) = 13 := by decide +kernel
  have count_block_234 : Nat.count Nat.Prime 7509 = 951 :=
    count_step 7381 7509 938 13 (by decide) (by decide) count_block_233 delta_block_234
  have delta_block_235 : cntP 7509 (7637 - 7509) = 17 := by decide +kernel
  have count_block_235 : Nat.count Nat.Prime 7637 = 968 :=
    count_step 7509 7637 951 17 (by decide) (by decide) count_block_234 delta_block_235
  have delta_block_236 : cntP 7637 (7669 - 7637) = 3 := by decide +kernel
  have count_972 : Nat.count Nat.Prime 7669 = 971 :=
    count_step 7637 7669 968 3 (by decide) (by decide) count_block_235 delta_block_236
  have delta_block_237 : cntP 7669 (7703 - 7669) = 6 := by decide +kernel
  have count_978 : Nat.count Nat.Prime 7703 = 977 :=
    count_step 7669 7703 971 6 (by decide) (by decide) count_972 delta_block_237
  have delta_block_238 : cntP 7703 (7757 - 7703) = 6 := by decide +kernel
  have count_984 : Nat.count Nat.Prime 7757 = 983 :=
    count_step 7703 7757 977 6 (by decide) (by decide) count_978 delta_block_238
  have delta_block_239 : cntP 7757 (7885 - 7757) = 14 := by decide +kernel
  have count_block_239 : Nat.count Nat.Prime 7885 = 997 :=
    count_step 7757 7885 983 14 (by decide) (by decide) count_984 delta_block_239
  have delta_block_240 : cntP 7885 (8013 - 7885) = 12 := by decide +kernel
  have count_block_240 : Nat.count Nat.Prime 8013 = 1009 :=
    count_step 7885 8013 997 12 (by decide) (by decide) count_block_239 delta_block_240
  have delta_block_241 : cntP 8013 (8141 - 8013) = 13 := by decide +kernel
  have count_block_241 : Nat.count Nat.Prime 8141 = 1022 :=
    count_step 8013 8141 1009 13 (by decide) (by decide) count_block_240 delta_block_241
  have delta_block_242 : cntP 8141 (8269 - 8141) = 14 := by decide +kernel
  have count_block_242 : Nat.count Nat.Prime 8269 = 1036 :=
    count_step 8141 8269 1022 14 (by decide) (by decide) count_block_241 delta_block_242
  have delta_block_243 : cntP 8269 (8387 - 8269) = 13 := by decide +kernel
  have count_1050 : Nat.count Nat.Prime 8387 = 1049 :=
    count_step 8269 8387 1036 13 (by decide) (by decide) count_block_242 delta_block_243
  have delta_block_244 : cntP 8387 (8515 - 8387) = 12 := by decide +kernel
  have count_block_244 : Nat.count Nat.Prime 8515 = 1061 :=
    count_step 8387 8515 1049 12 (by decide) (by decide) count_1050 delta_block_244
  have delta_block_245 : cntP 8515 (8537 - 8515) = 2 := by decide +kernel
  have count_1064 : Nat.count Nat.Prime 8537 = 1063 :=
    count_step 8515 8537 1061 2 (by decide) (by decide) count_block_244 delta_block_245
  have delta_block_246 : cntP 8537 (8665 - 8537) = 15 := by decide +kernel
  have count_block_246 : Nat.count Nat.Prime 8665 = 1078 :=
    count_step 8537 8665 1063 15 (by decide) (by decide) count_1064 delta_block_246
  have delta_block_247 : cntP 8665 (8793 - 8665) = 17 := by decide +kernel
  have count_block_247 : Nat.count Nat.Prime 8793 = 1095 :=
    count_step 8665 8793 1078 17 (by decide) (by decide) count_block_246 delta_block_247
  have delta_block_248 : cntP 8793 (8921 - 8793) = 13 := by decide +kernel
  have count_block_248 : Nat.count Nat.Prime 8921 = 1108 :=
    count_step 8793 8921 1095 13 (by decide) (by decide) count_block_247 delta_block_248
  have delta_block_249 : cntP 8921 (8929 - 8921) = 1 := by decide +kernel
  have count_1110 : Nat.count Nat.Prime 8929 = 1109 :=
    count_step 8921 8929 1108 1 (by decide) (by decide) count_block_248 delta_block_249
  have delta_block_250 : cntP 8929 (9057 - 8929) = 16 := by decide +kernel
  have count_block_250 : Nat.count Nat.Prime 9057 = 1125 :=
    count_step 8929 9057 1109 16 (by decide) (by decide) count_1110 delta_block_250
  have delta_block_251 : cntP 9057 (9185 - 9057) = 13 := by decide +kernel
  have count_block_251 : Nat.count Nat.Prime 9185 = 1138 :=
    count_step 9057 9185 1125 13 (by decide) (by decide) count_block_250 delta_block_251
  have delta_block_252 : cntP 9185 (9311 - 9185) = 13 := by decide +kernel
  have count_1152 : Nat.count Nat.Prime 9311 = 1151 :=
    count_step 9185 9311 1138 13 (by decide) (by decide) count_block_251 delta_block_252
  have delta_block_253 : cntP 9311 (9323 - 9311) = 2 := by decide +kernel
  have count_1154 : Nat.count Nat.Prime 9323 = 1153 :=
    count_step 9311 9323 1151 2 (by decide) (by decide) count_1152 delta_block_253
  have delta_block_254 : cntP 9323 (9451 - 9323) = 17 := by decide +kernel
  have count_block_254 : Nat.count Nat.Prime 9451 = 1170 :=
    count_step 9323 9451 1153 17 (by decide) (by decide) count_1154 delta_block_254
  have delta_block_255 : cntP 9451 (9547 - 9451) = 11 := by decide +kernel
  have count_1182 : Nat.count Nat.Prime 9547 = 1181 :=
    count_step 9451 9547 1170 11 (by decide) (by decide) count_block_254 delta_block_255
  have delta_block_256 : cntP 9547 (9675 - 9547) = 12 := by decide +kernel
  have count_block_256 : Nat.count Nat.Prime 9675 = 1193 :=
    count_step 9547 9675 1181 12 (by decide) (by decide) count_1182 delta_block_256
  have delta_block_257 : cntP 9675 (9803 - 9675) = 15 := by decide +kernel
  have count_block_257 : Nat.count Nat.Prime 9803 = 1208 :=
    count_step 9675 9803 1193 15 (by decide) (by decide) count_block_256 delta_block_257
  have delta_block_258 : cntP 9803 (9931 - 9803) = 16 := by decide +kernel
  have count_block_258 : Nat.count Nat.Prime 9931 = 1224 :=
    count_step 9803 9931 1208 16 (by decide) (by decide) count_block_257 delta_block_258
  have delta_block_259 : cntP 9931 (10059 - 9931) = 9 := by decide +kernel
  have count_block_259 : Nat.count Nat.Prime 10059 = 1233 :=
    count_step 9931 10059 1224 9 (by decide) (by decide) count_block_258 delta_block_259
  have delta_block_260 : cntP 10059 (10091 - 10059) = 4 := by decide +kernel
  have count_1238 : Nat.count Nat.Prime 10091 = 1237 :=
    count_step 10059 10091 1233 4 (by decide) (by decide) count_block_259 delta_block_260
  have delta_block_261 : cntP 10091 (10219 - 10091) = 16 := by decide +kernel
  have count_block_261 : Nat.count Nat.Prime 10219 = 1253 :=
    count_step 10091 10219 1237 16 (by decide) (by decide) count_1238 delta_block_261
  have delta_block_262 : cntP 10219 (10347 - 10219) = 17 := by decide +kernel
  have count_block_262 : Nat.count Nat.Prime 10347 = 1270 :=
    count_step 10219 10347 1253 17 (by decide) (by decide) count_block_261 delta_block_262
  have delta_block_263 : cntP 10347 (10453 - 10347) = 7 := by decide +kernel
  have count_1278 : Nat.count Nat.Prime 10453 = 1277 :=
    count_step 10347 10453 1270 7 (by decide) (by decide) count_block_262 delta_block_263
  have delta_block_264 : cntP 10453 (10499 - 10453) = 6 := by decide +kernel
  have count_1284 : Nat.count Nat.Prime 10499 = 1283 :=
    count_step 10453 10499 1277 6 (by decide) (by decide) count_1278 delta_block_264
  have delta_block_265 : cntP 10499 (10627 - 10499) = 12 := by decide +kernel
  have count_block_265 : Nat.count Nat.Prime 10627 = 1295 :=
    count_step 10499 10627 1283 12 (by decide) (by decide) count_1284 delta_block_265
  have delta_block_266 : cntP 10627 (10667 - 10627) = 6 := by decide +kernel
  have count_1302 : Nat.count Nat.Prime 10667 = 1301 :=
    count_step 10627 10667 1295 6 (by decide) (by decide) count_block_265 delta_block_266
  have delta_block_267 : cntP 10667 (10729 - 10667) = 6 := by decide +kernel
  have count_1308 : Nat.count Nat.Prime 10729 = 1307 :=
    count_step 10667 10729 1301 6 (by decide) (by decide) count_1302 delta_block_267
  have delta_block_268 : cntP 10729 (10857 - 10729) = 12 := by decide +kernel
  have count_block_268 : Nat.count Nat.Prime 10857 = 1319 :=
    count_step 10729 10857 1307 12 (by decide) (by decide) count_1308 delta_block_268
  have delta_block_269 : cntP 10857 (10985 - 10857) = 14 := by decide +kernel
  have count_block_269 : Nat.count Nat.Prime 10985 = 1333 :=
    count_step 10857 10985 1319 14 (by decide) (by decide) count_block_268 delta_block_269
  have delta_block_270 : cntP 10985 (11113 - 10985) = 12 := by decide +kernel
  have count_block_270 : Nat.count Nat.Prime 11113 = 1345 :=
    count_step 10985 11113 1333 12 (by decide) (by decide) count_block_269 delta_block_270
  have delta_block_271 : cntP 11113 (11241 - 11113) = 13 := by decide +kernel
  have count_block_271 : Nat.count Nat.Prime 11241 = 1358 :=
    count_step 11113 11241 1345 13 (by decide) (by decide) count_block_270 delta_block_271
  have delta_block_272 : cntP 11241 (11369 - 11241) = 14 := by decide +kernel
  have count_block_272 : Nat.count Nat.Prime 11369 = 1372 :=
    count_step 11241 11369 1358 14 (by decide) (by decide) count_block_271 delta_block_272
  have delta_block_273 : cntP 11369 (11383 - 11369) = 1 := by decide +kernel
  have count_1374 : Nat.count Nat.Prime 11383 = 1373 :=
    count_step 11369 11383 1372 1 (by decide) (by decide) count_block_272 delta_block_273
  have delta_block_274 : cntP 11383 (11511 - 11383) = 15 := by decide +kernel
  have count_block_274 : Nat.count Nat.Prime 11511 = 1388 :=
    count_step 11383 11511 1373 15 (by decide) (by decide) count_1374 delta_block_274
  have delta_block_275 : cntP 11511 (11639 - 11511) = 11 := by decide +kernel
  have count_block_275 : Nat.count Nat.Prime 11639 = 1399 :=
    count_step 11511 11639 1388 11 (by decide) (by decide) count_block_274 delta_block_275
  have delta_block_276 : cntP 11639 (11767 - 11639) = 10 := by decide +kernel
  have count_block_276 : Nat.count Nat.Prime 11767 = 1409 :=
    count_step 11639 11767 1399 10 (by decide) (by decide) count_block_275 delta_block_276
  have delta_block_277 : cntP 11767 (11777 - 11767) = 0 := by decide +kernel
  have count_1410 : Nat.count Nat.Prime 11777 = 1409 :=
    count_step 11767 11777 1409 0 (by decide) (by decide) count_block_276 delta_block_277
  have delta_block_278 : cntP 11777 (11905 - 11777) = 17 := by decide +kernel
  have count_block_278 : Nat.count Nat.Prime 11905 = 1426 :=
    count_step 11777 11905 1409 17 (by decide) (by decide) count_1410 delta_block_278
  have delta_block_279 : cntP 11905 (12011 - 11905) = 13 := by decide +kernel
  have count_1440 : Nat.count Nat.Prime 12011 = 1439 :=
    count_step 11905 12011 1426 13 (by decide) (by decide) count_block_278 delta_block_279
  have delta_block_280 : cntP 12011 (12139 - 12011) = 13 := by decide +kernel
  have count_block_280 : Nat.count Nat.Prime 12139 = 1452 :=
    count_step 12011 12139 1439 13 (by decide) (by decide) count_1440 delta_block_280
  have delta_block_281 : cntP 12139 (12267 - 12139) = 14 := by decide +kernel
  have count_block_281 : Nat.count Nat.Prime 12267 = 1466 :=
    count_step 12139 12267 1452 14 (by decide) (by decide) count_block_280 delta_block_281
  have delta_block_282 : cntP 12267 (12395 - 12267) = 13 := by decide +kernel
  have count_block_282 : Nat.count Nat.Prime 12395 = 1479 :=
    count_step 12267 12395 1466 13 (by decide) (by decide) count_block_281 delta_block_282
  have delta_block_283 : cntP 12395 (12523 - 12395) = 16 := by decide +kernel
  have count_block_283 : Nat.count Nat.Prime 12523 = 1495 :=
    count_step 12395 12523 1479 16 (by decide) (by decide) count_block_282 delta_block_283
  have delta_block_284 : cntP 12523 (12651 - 12523) = 16 := by decide +kernel
  have count_block_284 : Nat.count Nat.Prime 12651 = 1511 :=
    count_step 12523 12651 1495 16 (by decide) (by decide) count_block_283 delta_block_284
  have delta_block_285 : cntP 12651 (12779 - 12651) = 12 := by decide +kernel
  have count_block_285 : Nat.count Nat.Prime 12779 = 1523 :=
    count_step 12651 12779 1511 12 (by decide) (by decide) count_block_284 delta_block_285
  have delta_block_286 : cntP 12779 (12907 - 12779) = 12 := by decide +kernel
  have count_block_286 : Nat.count Nat.Prime 12907 = 1535 :=
    count_step 12779 12907 1523 12 (by decide) (by decide) count_block_285 delta_block_286
  have delta_block_287 : cntP 12907 (13007 - 12907) = 14 := by decide +kernel
  have count_1550 : Nat.count Nat.Prime 13007 = 1549 :=
    count_step 12907 13007 1535 14 (by decide) (by decide) count_block_286 delta_block_287
  have delta_block_288 : cntP 13007 (13109 - 13007) = 10 := by decide +kernel
  have count_1560 : Nat.count Nat.Prime 13109 = 1559 :=
    count_step 13007 13109 1549 10 (by decide) (by decide) count_1550 delta_block_288
  have delta_block_289 : cntP 13109 (13237 - 13109) = 14 := by decide +kernel
  have count_block_289 : Nat.count Nat.Prime 13237 = 1573 :=
    count_step 13109 13237 1559 14 (by decide) (by decide) count_1560 delta_block_289
  have delta_block_290 : cntP 13237 (13365 - 13237) = 12 := by decide +kernel
  have count_block_290 : Nat.count Nat.Prime 13365 = 1585 :=
    count_step 13237 13365 1573 12 (by decide) (by decide) count_block_289 delta_block_290
  have delta_block_291 : cntP 13365 (13493 - 13365) = 14 := by decide +kernel
  have count_block_291 : Nat.count Nat.Prime 13493 = 1599 :=
    count_step 13365 13493 1585 14 (by decide) (by decide) count_block_290 delta_block_291
  have delta_block_292 : cntP 13493 (13621 - 13493) = 11 := by decide +kernel
  have count_block_292 : Nat.count Nat.Prime 13621 = 1610 :=
    count_step 13493 13621 1599 11 (by decide) (by decide) count_block_291 delta_block_292
  have delta_block_293 : cntP 13621 (13749 - 13621) = 15 := by decide +kernel
  have count_block_293 : Nat.count Nat.Prime 13749 = 1625 :=
    count_step 13621 13749 1610 15 (by decide) (by decide) count_block_292 delta_block_293
  have delta_block_294 : cntP 13749 (13873 - 13749) = 12 := by decide +kernel
  have count_1638 : Nat.count Nat.Prime 13873 = 1637 :=
    count_step 13749 13873 1625 12 (by decide) (by decide) count_block_293 delta_block_294
  have delta_block_295 : cntP 13873 (14001 - 13873) = 15 := by decide +kernel
  have count_block_295 : Nat.count Nat.Prime 14001 = 1652 :=
    count_step 13873 14001 1637 15 (by decide) (by decide) count_1638 delta_block_295
  have delta_block_296 : cntP 14001 (14129 - 14001) = 11 := by decide +kernel
  have count_block_296 : Nat.count Nat.Prime 14129 = 1663 :=
    count_step 14001 14129 1652 11 (by decide) (by decide) count_block_295 delta_block_296
  have delta_block_297 : cntP 14129 (14257 - 14129) = 12 := by decide +kernel
  have count_block_297 : Nat.count Nat.Prime 14257 = 1675 :=
    count_step 14129 14257 1663 12 (by decide) (by decide) count_block_296 delta_block_297
  have delta_block_298 : cntP 14257 (14385 - 14257) = 9 := by decide +kernel
  have count_block_298 : Nat.count Nat.Prime 14385 = 1684 :=
    count_step 14257 14385 1675 9 (by decide) (by decide) count_block_297 delta_block_298
  have delta_block_299 : cntP 14385 (14447 - 14385) = 9 := by decide +kernel
  have count_1694 : Nat.count Nat.Prime 14447 = 1693 :=
    count_step 14385 14447 1684 9 (by decide) (by decide) count_block_298 delta_block_299
  have delta_block_300 : cntP 14447 (14489 - 14447) = 4 := by decide +kernel
  have count_1698 : Nat.count Nat.Prime 14489 = 1697 :=
    count_step 14447 14489 1693 4 (by decide) (by decide) count_1694 delta_block_300
  have delta_block_301 : cntP 14489 (14617 - 14489) = 13 := by decide +kernel
  have count_block_301 : Nat.count Nat.Prime 14617 = 1710 :=
    count_step 14489 14617 1697 13 (by decide) (by decide) count_1698 delta_block_301
  have delta_block_302 : cntP 14617 (14745 - 14617) = 16 := by decide +kernel
  have count_block_302 : Nat.count Nat.Prime 14745 = 1726 :=
    count_step 14617 14745 1710 16 (by decide) (by decide) count_block_301 delta_block_302
  have delta_block_303 : cntP 14745 (14873 - 14745) = 16 := by decide +kernel
  have count_block_303 : Nat.count Nat.Prime 14873 = 1742 :=
    count_step 14745 14873 1726 16 (by decide) (by decide) count_block_302 delta_block_303
  have delta_block_304 : cntP 14873 (15001 - 14873) = 12 := by decide +kernel
  have count_block_304 : Nat.count Nat.Prime 15001 = 1754 :=
    count_step 14873 15001 1742 12 (by decide) (by decide) count_block_303 delta_block_304
  have delta_block_305 : cntP 15001 (15129 - 15001) = 12 := by decide +kernel
  have count_block_305 : Nat.count Nat.Prime 15129 = 1766 :=
    count_step 15001 15129 1754 12 (by decide) (by decide) count_block_304 delta_block_305
  have delta_block_306 : cntP 15129 (15233 - 15129) = 11 := by decide +kernel
  have count_1778 : Nat.count Nat.Prime 15233 = 1777 :=
    count_step 15129 15233 1766 11 (by decide) (by decide) count_block_305 delta_block_306
  have delta_block_307 : cntP 15233 (15361 - 15233) = 17 := by decide +kernel
  have count_block_307 : Nat.count Nat.Prime 15361 = 1794 :=
    count_step 15233 15361 1777 17 (by decide) (by decide) count_1778 delta_block_307
  have delta_block_308 : cntP 15361 (15489 - 15361) = 14 := by decide +kernel
  have count_block_308 : Nat.count Nat.Prime 15489 = 1808 :=
    count_step 15361 15489 1794 14 (by decide) (by decide) count_block_307 delta_block_308
  have delta_block_309 : cntP 15489 (15617 - 15489) = 12 := by decide +kernel
  have count_block_309 : Nat.count Nat.Prime 15617 = 1820 :=
    count_step 15489 15617 1808 12 (by decide) (by decide) count_block_308 delta_block_309
  have delta_block_310 : cntP 15617 (15643 - 15617) = 3 := by decide +kernel
  have count_1824 : Nat.count Nat.Prime 15643 = 1823 :=
    count_step 15617 15643 1820 3 (by decide) (by decide) count_block_309 delta_block_310
  have delta_block_311 : cntP 15643 (15771 - 15643) = 16 := by decide +kernel
  have count_block_311 : Nat.count Nat.Prime 15771 = 1839 :=
    count_step 15643 15771 1823 16 (by decide) (by decide) count_1824 delta_block_311
  have delta_block_312 : cntP 15771 (15859 - 15771) = 8 := by decide +kernel
  have count_1848 : Nat.count Nat.Prime 15859 = 1847 :=
    count_step 15771 15859 1839 8 (by decide) (by decide) count_block_311 delta_block_312
  have delta_block_313 : cntP 15859 (15987 - 15859) = 14 := by decide +kernel
  have count_block_313 : Nat.count Nat.Prime 15987 = 1861 :=
    count_step 15859 15987 1847 14 (by decide) (by decide) count_1848 delta_block_313
  have delta_block_314 : cntP 15987 (16087 - 15987) = 10 := by decide +kernel
  have count_1872 : Nat.count Nat.Prime 16087 = 1871 :=
    count_step 15987 16087 1861 10 (by decide) (by decide) count_block_313 delta_block_314
  have delta_block_315 : cntP 16087 (16097 - 16087) = 2 := by decide +kernel
  have count_1874 : Nat.count Nat.Prime 16097 = 1873 :=
    count_step 16087 16097 1871 2 (by decide) (by decide) count_1872 delta_block_315
  have delta_block_316 : cntP 16097 (16225 - 16097) = 12 := by decide +kernel
  have count_block_316 : Nat.count Nat.Prime 16225 = 1885 :=
    count_step 16097 16225 1873 12 (by decide) (by decide) count_1874 delta_block_316
  have delta_block_317 : cntP 16225 (16353 - 16225) = 11 := by decide +kernel
  have count_block_317 : Nat.count Nat.Prime 16353 = 1896 :=
    count_step 16225 16353 1885 11 (by decide) (by decide) count_block_316 delta_block_317
  have delta_block_318 : cntP 16353 (16481 - 16353) = 13 := by decide +kernel
  have count_block_318 : Nat.count Nat.Prime 16481 = 1909 :=
    count_step 16353 16481 1896 13 (by decide) (by decide) count_block_317 delta_block_318
  have delta_block_319 : cntP 16481 (16529 - 16481) = 4 := by decide +kernel
  have count_1914 : Nat.count Nat.Prime 16529 = 1913 :=
    count_step 16481 16529 1909 4 (by decide) (by decide) count_block_318 delta_block_319
  have delta_block_320 : cntP 16529 (16657 - 16529) = 13 := by decide +kernel
  have count_block_320 : Nat.count Nat.Prime 16657 = 1926 :=
    count_step 16529 16657 1913 13 (by decide) (by decide) count_1914 delta_block_320
  have delta_block_321 : cntP 16657 (16785 - 16657) = 12 := by decide +kernel
  have count_block_321 : Nat.count Nat.Prime 16785 = 1938 :=
    count_step 16657 16785 1926 12 (by decide) (by decide) count_block_320 delta_block_321
  have delta_block_322 : cntP 16785 (16913 - 16785) = 12 := by decide +kernel
  have count_block_322 : Nat.count Nat.Prime 16913 = 1950 :=
    count_step 16785 16913 1938 12 (by decide) (by decide) count_block_321 delta_block_322
  have delta_block_323 : cntP 16913 (17041 - 16913) = 15 := by decide +kernel
  have count_block_323 : Nat.count Nat.Prime 17041 = 1965 :=
    count_step 16913 17041 1950 15 (by decide) (by decide) count_block_322 delta_block_323
  have delta_block_324 : cntP 17041 (17169 - 17041) = 12 := by decide +kernel
  have count_block_324 : Nat.count Nat.Prime 17169 = 1977 :=
    count_step 17041 17169 1965 12 (by decide) (by decide) count_block_323 delta_block_324
  have delta_block_325 : cntP 17169 (17297 - 17169) = 11 := by decide +kernel
  have count_block_325 : Nat.count Nat.Prime 17297 = 1988 :=
    count_step 17169 17297 1977 11 (by decide) (by decide) count_block_324 delta_block_325
  have delta_block_326 : cntP 17297 (17383 - 17297) = 9 := by decide +kernel
  have count_1998 : Nat.count Nat.Prime 17383 = 1997 :=
    count_step 17297 17383 1988 9 (by decide) (by decide) count_block_325 delta_block_326
  have delta_block_327 : cntP 17383 (17419 - 17383) = 6 := by decide +kernel
  have count_2004 : Nat.count Nat.Prime 17419 = 2003 :=
    count_step 17383 17419 1997 6 (by decide) (by decide) count_1998 delta_block_327
  have delta_block_328 : cntP 17419 (17489 - 17419) = 8 := by decide +kernel
  have count_2012 : Nat.count Nat.Prime 17489 = 2011 :=
    count_step 17419 17489 2003 8 (by decide) (by decide) count_2004 delta_block_328
  have delta_block_329 : cntP 17489 (17617 - 17489) = 14 := by decide +kernel
  have count_block_329 : Nat.count Nat.Prime 17617 = 2025 :=
    count_step 17489 17617 2011 14 (by decide) (by decide) count_2012 delta_block_329
  have delta_block_330 : cntP 17617 (17669 - 17617) = 4 := by decide +kernel
  have count_2030 : Nat.count Nat.Prime 17669 = 2029 :=
    count_step 17617 17669 2025 4 (by decide) (by decide) count_block_329 delta_block_330
  have delta_block_331 : cntP 17669 (17797 - 17669) = 13 := by decide +kernel
  have count_block_331 : Nat.count Nat.Prime 17797 = 2042 :=
    count_step 17669 17797 2029 13 (by decide) (by decide) count_2030 delta_block_331
  have delta_block_332 : cntP 17797 (17925 - 17797) = 13 := by decide +kernel
  have count_block_332 : Nat.count Nat.Prime 17925 = 2055 :=
    count_step 17797 17925 2042 13 (by decide) (by decide) count_block_331 delta_block_332
  have delta_block_333 : cntP 17925 (18053 - 17925) = 14 := by decide +kernel
  have count_block_333 : Nat.count Nat.Prime 18053 = 2069 :=
    count_step 17925 18053 2055 14 (by decide) (by decide) count_block_332 delta_block_333
  have delta_block_334 : cntP 18053 (18059 - 18053) = 0 := by decide +kernel
  have count_2070 : Nat.count Nat.Prime 18059 = 2069 :=
    count_step 18053 18059 2069 0 (by decide) (by decide) count_block_333 delta_block_334
  have delta_block_335 : cntP 18059 (18187 - 18059) = 14 := by decide +kernel
  have count_block_335 : Nat.count Nat.Prime 18187 = 2083 :=
    count_step 18059 18187 2069 14 (by decide) (by decide) count_2070 delta_block_335
  have delta_block_336 : cntP 18187 (18233 - 18187) = 6 := by decide +kernel
  have count_2090 : Nat.count Nat.Prime 18233 = 2089 :=
    count_step 18187 18233 2083 6 (by decide) (by decide) count_block_335 delta_block_336
  have delta_block_337 : cntP 18233 (18361 - 18233) = 14 := by decide +kernel
  have count_block_337 : Nat.count Nat.Prime 18361 = 2103 :=
    count_step 18233 18361 2089 14 (by decide) (by decide) count_2090 delta_block_337
  have delta_block_338 : cntP 18361 (18439 - 18361) = 8 := by decide +kernel
  have count_2112 : Nat.count Nat.Prime 18439 = 2111 :=
    count_step 18361 18439 2103 8 (by decide) (by decide) count_block_337 delta_block_338
  have delta_block_339 : cntP 18439 (18567 - 18439) = 14 := by decide +kernel
  have count_block_339 : Nat.count Nat.Prime 18567 = 2125 :=
    count_step 18439 18567 2111 14 (by decide) (by decide) count_2112 delta_block_339
  have delta_block_340 : cntP 18567 (18695 - 18567) = 9 := by decide +kernel
  have count_block_340 : Nat.count Nat.Prime 18695 = 2134 :=
    count_step 18567 18695 2125 9 (by decide) (by decide) count_block_339 delta_block_340
  have delta_block_341 : cntP 18695 (18823 - 18695) = 12 := by decide +kernel
  have count_block_341 : Nat.count Nat.Prime 18823 = 2146 :=
    count_step 18695 18823 2134 12 (by decide) (by decide) count_block_340 delta_block_341
  have delta_block_342 : cntP 18823 (18951 - 18823) = 9 := by decide +kernel
  have count_block_342 : Nat.count Nat.Prime 18951 = 2155 :=
    count_step 18823 18951 2146 9 (by decide) (by decide) count_block_341 delta_block_342
  have delta_block_343 : cntP 18951 (19031 - 18951) = 6 := by decide +kernel
  have count_2162 : Nat.count Nat.Prime 19031 = 2161 :=
    count_step 18951 19031 2155 6 (by decide) (by decide) count_block_342 delta_block_343
  have delta_block_344 : cntP 19031 (19159 - 19031) = 12 := by decide +kernel
  have count_block_344 : Nat.count Nat.Prime 19159 = 2173 :=
    count_step 19031 19159 2161 12 (by decide) (by decide) count_2162 delta_block_344
  have delta_block_345 : cntP 19159 (19287 - 19159) = 13 := by decide +kernel
  have count_block_345 : Nat.count Nat.Prime 19287 = 2186 :=
    count_step 19159 19287 2173 13 (by decide) (by decide) count_block_344 delta_block_345
  have delta_block_346 : cntP 19287 (19415 - 19287) = 11 := by decide +kernel
  have count_block_346 : Nat.count Nat.Prime 19415 = 2197 :=
    count_step 19287 19415 2186 11 (by decide) (by decide) count_block_345 delta_block_346
  have delta_block_347 : cntP 19415 (19543 - 19415) = 19 := by decide +kernel
  have count_block_347 : Nat.count Nat.Prime 19543 = 2216 :=
    count_step 19415 19543 2197 19 (by decide) (by decide) count_block_346 delta_block_347
  have delta_block_348 : cntP 19543 (19671 - 19543) = 10 := by decide +kernel
  have count_block_348 : Nat.count Nat.Prime 19671 = 2226 :=
    count_step 19543 19671 2216 10 (by decide) (by decide) count_block_347 delta_block_348
  have delta_block_349 : cntP 19671 (19799 - 19671) = 14 := by decide +kernel
  have count_block_349 : Nat.count Nat.Prime 19799 = 2240 :=
    count_step 19671 19799 2226 14 (by decide) (by decide) count_block_348 delta_block_349
  have delta_block_350 : cntP 19799 (19919 - 19799) = 11 := by decide +kernel
  have count_2252 : Nat.count Nat.Prime 19919 = 2251 :=
    count_step 19799 19919 2240 11 (by decide) (by decide) count_block_349 delta_block_350
  have delta_block_351 : cntP 19919 (20047 - 19919) = 15 := by decide +kernel
  have count_block_351 : Nat.count Nat.Prime 20047 = 2266 :=
    count_step 19919 20047 2251 15 (by decide) (by decide) count_2252 delta_block_351
  have delta_block_352 : cntP 20047 (20175 - 20047) = 16 := by decide +kernel
  have count_block_352 : Nat.count Nat.Prime 20175 = 2282 :=
    count_step 20047 20175 2266 16 (by decide) (by decide) count_block_351 delta_block_352
  have delta_block_353 : cntP 20175 (20303 - 20175) = 11 := by decide +kernel
  have count_block_353 : Nat.count Nat.Prime 20303 = 2293 :=
    count_step 20175 20303 2282 11 (by decide) (by decide) count_block_352 delta_block_353
  have delta_block_354 : cntP 20303 (20431 - 20303) = 14 := by decide +kernel
  have count_block_354 : Nat.count Nat.Prime 20431 = 2307 :=
    count_step 20303 20431 2293 14 (by decide) (by decide) count_block_353 delta_block_354
  have delta_block_355 : cntP 20431 (20559 - 20431) = 13 := by decide +kernel
  have count_block_355 : Nat.count Nat.Prime 20559 = 2320 :=
    count_step 20431 20559 2307 13 (by decide) (by decide) count_block_354 delta_block_355
  have delta_block_356 : cntP 20559 (20687 - 20559) = 9 := by decide +kernel
  have count_block_356 : Nat.count Nat.Prime 20687 = 2329 :=
    count_step 20559 20687 2320 9 (by decide) (by decide) count_block_355 delta_block_356
  have delta_block_357 : cntP 20687 (20789 - 20687) = 12 := by decide +kernel
  have count_2342 : Nat.count Nat.Prime 20789 = 2341 :=
    count_step 20687 20789 2329 12 (by decide) (by decide) count_block_356 delta_block_357
  have delta_block_358 : cntP 20789 (20879 - 20789) = 6 := by decide +kernel
  have count_2348 : Nat.count Nat.Prime 20879 = 2347 :=
    count_step 20789 20879 2341 6 (by decide) (by decide) count_2342 delta_block_358
  have delta_block_359 : cntP 20879 (20963 - 20879) = 10 := by decide +kernel
  have count_2358 : Nat.count Nat.Prime 20963 = 2357 :=
    count_step 20879 20963 2347 10 (by decide) (by decide) count_2348 delta_block_359
  have delta_block_360 : cntP 20963 (21091 - 20963) = 14 := by decide +kernel
  have count_block_360 : Nat.count Nat.Prime 21091 = 2371 :=
    count_step 20963 21091 2357 14 (by decide) (by decide) count_2358 delta_block_360
  have delta_block_361 : cntP 21091 (21101 - 21091) = 0 := by decide +kernel
  have count_2372 : Nat.count Nat.Prime 21101 = 2371 :=
    count_step 21091 21101 2371 0 (by decide) (by decide) count_block_360 delta_block_361
  have delta_block_362 : cntP 21101 (21229 - 21101) = 16 := by decide +kernel
  have count_block_362 : Nat.count Nat.Prime 21229 = 2387 :=
    count_step 21101 21229 2371 16 (by decide) (by decide) count_2372 delta_block_362
  have delta_block_363 : cntP 21229 (21357 - 21229) = 10 := by decide +kernel
  have count_block_363 : Nat.count Nat.Prime 21357 = 2397 :=
    count_step 21229 21357 2387 10 (by decide) (by decide) count_block_362 delta_block_363
  have delta_block_364 : cntP 21357 (21485 - 21357) = 11 := by decide +kernel
  have count_block_364 : Nat.count Nat.Prime 21485 = 2408 :=
    count_step 21357 21485 2397 11 (by decide) (by decide) count_block_363 delta_block_364
  have delta_block_365 : cntP 21485 (21499 - 21485) = 3 := by decide +kernel
  have count_2412 : Nat.count Nat.Prime 21499 = 2411 :=
    count_step 21485 21499 2408 3 (by decide) (by decide) count_block_364 delta_block_365
  have delta_block_366 : cntP 21499 (21627 - 21499) = 18 := by decide +kernel
  have count_block_366 : Nat.count Nat.Prime 21627 = 2429 :=
    count_step 21499 21627 2411 18 (by decide) (by decide) count_2412 delta_block_366
  have delta_block_367 : cntP 21627 (21755 - 21627) = 11 := by decide +kernel
  have count_block_367 : Nat.count Nat.Prime 21755 = 2440 :=
    count_step 21627 21755 2429 11 (by decide) (by decide) count_block_366 delta_block_367
  have delta_block_368 : cntP 21755 (21883 - 21755) = 15 := by decide +kernel
  have count_block_368 : Nat.count Nat.Prime 21883 = 2455 :=
    count_step 21755 21883 2440 15 (by decide) (by decide) count_block_367 delta_block_368
  have delta_block_369 : cntP 21883 (22011 - 21883) = 10 := by decide +kernel
  have count_block_369 : Nat.count Nat.Prime 22011 = 2465 :=
    count_step 21883 22011 2455 10 (by decide) (by decide) count_block_368 delta_block_369
  have delta_block_370 : cntP 22011 (22031 - 22011) = 2 := by decide +kernel
  have count_2468 : Nat.count Nat.Prime 22031 = 2467 :=
    count_step 22011 22031 2465 2 (by decide) (by decide) count_block_369 delta_block_370
  have delta_block_371 : cntP 22031 (22073 - 22031) = 6 := by decide +kernel
  have count_2474 : Nat.count Nat.Prime 22073 = 2473 :=
    count_step 22031 22073 2467 6 (by decide) (by decide) count_2468 delta_block_371
  have delta_block_372 : cntP 22073 (22201 - 22073) = 16 := by decide +kernel
  have count_block_372 : Nat.count Nat.Prime 22201 = 2489 :=
    count_step 22073 22201 2473 16 (by decide) (by decide) count_2474 delta_block_372
  have delta_block_373 : cntP 22201 (22329 - 22201) = 11 := by decide +kernel
  have count_block_373 : Nat.count Nat.Prime 22329 = 2500 :=
    count_step 22201 22329 2489 11 (by decide) (by decide) count_block_372 delta_block_373
  have delta_block_374 : cntP 22329 (22457 - 22329) = 12 := by decide +kernel
  have count_block_374 : Nat.count Nat.Prime 22457 = 2512 :=
    count_step 22329 22457 2500 12 (by decide) (by decide) count_block_373 delta_block_374
  have delta_block_375 : cntP 22457 (22585 - 22457) = 12 := by decide +kernel
  have count_block_375 : Nat.count Nat.Prime 22585 = 2524 :=
    count_step 22457 22585 2512 12 (by decide) (by decide) count_block_374 delta_block_375
  have delta_block_376 : cntP 22585 (22713 - 22585) = 13 := by decide +kernel
  have count_block_376 : Nat.count Nat.Prime 22713 = 2537 :=
    count_step 22585 22713 2524 13 (by decide) (by decide) count_block_375 delta_block_376
  have delta_block_377 : cntP 22713 (22817 - 22713) = 12 := by decide +kernel
  have count_2550 : Nat.count Nat.Prime 22817 = 2549 :=
    count_step 22713 22817 2537 12 (by decide) (by decide) count_block_376 delta_block_377
  have delta_block_378 : cntP 22817 (22859 - 22817) = 2 := by decide +kernel
  have count_2552 : Nat.count Nat.Prime 22859 = 2551 :=
    count_step 22817 22859 2549 2 (by decide) (by decide) count_2550 delta_block_378
  have delta_block_379 : cntP 22859 (22987 - 22859) = 12 := by decide +kernel
  have count_block_379 : Nat.count Nat.Prime 22987 = 2563 :=
    count_step 22859 22987 2551 12 (by decide) (by decide) count_2552 delta_block_379
  have delta_block_380 : cntP 22987 (23099 - 22987) = 16 := by decide +kernel
  have count_2580 : Nat.count Nat.Prime 23099 = 2579 :=
    count_step 22987 23099 2563 16 (by decide) (by decide) count_block_379 delta_block_380
  have delta_block_381 : cntP 23099 (23227 - 23099) = 12 := by decide +kernel
  have count_2592 : Nat.count Nat.Prime 23227 = 2591 :=
    count_step 23099 23227 2579 12 (by decide) (by decide) count_2580 delta_block_381
  have delta_block_382 : cntP 23227 (23355 - 23227) = 12 := by decide +kernel
  have count_block_382 : Nat.count Nat.Prime 23355 = 2603 :=
    count_step 23227 23355 2591 12 (by decide) (by decide) count_2592 delta_block_382
  have delta_block_383 : cntP 23355 (23483 - 23355) = 9 := by decide +kernel
  have count_block_383 : Nat.count Nat.Prime 23483 = 2612 :=
    count_step 23355 23483 2603 9 (by decide) (by decide) count_block_382 delta_block_383
  have delta_block_384 : cntP 23483 (23567 - 23483) = 9 := by decide +kernel
  have count_2622 : Nat.count Nat.Prime 23567 = 2621 :=
    count_step 23483 23567 2612 9 (by decide) (by decide) count_block_383 delta_block_384
  have delta_block_385 : cntP 23567 (23695 - 23567) = 16 := by decide +kernel
  have count_block_385 : Nat.count Nat.Prime 23695 = 2637 :=
    count_step 23567 23695 2621 16 (by decide) (by decide) count_2622 delta_block_385
  have delta_block_386 : cntP 23695 (23823 - 23695) = 12 := by decide +kernel
  have count_block_386 : Nat.count Nat.Prime 23823 = 2649 :=
    count_step 23695 23823 2637 12 (by decide) (by decide) count_block_385 delta_block_386
  have delta_block_387 : cntP 23823 (23951 - 23823) = 14 := by decide +kernel
  have count_block_387 : Nat.count Nat.Prime 23951 = 2663 :=
    count_step 23823 23951 2649 14 (by decide) (by decide) count_block_386 delta_block_387
  have delta_block_388 : cntP 23951 (24079 - 23951) = 15 := by decide +kernel
  have count_block_388 : Nat.count Nat.Prime 24079 = 2678 :=
    count_step 23951 24079 2663 15 (by decide) (by decide) count_block_387 delta_block_388
  have delta_block_389 : cntP 24079 (24207 - 24079) = 16 := by decide +kernel
  have count_block_389 : Nat.count Nat.Prime 24207 = 2694 :=
    count_step 24079 24207 2678 16 (by decide) (by decide) count_block_388 delta_block_389
  have delta_block_390 : cntP 24207 (24281 - 24207) = 5 := by decide +kernel
  have count_2700 : Nat.count Nat.Prime 24281 = 2699 :=
    count_step 24207 24281 2694 5 (by decide) (by decide) count_block_389 delta_block_390
  have delta_block_391 : cntP 24281 (24409 - 24281) = 10 := by decide +kernel
  have count_block_391 : Nat.count Nat.Prime 24409 = 2709 :=
    count_step 24281 24409 2699 10 (by decide) (by decide) count_2700 delta_block_391
  have delta_block_392 : cntP 24409 (24537 - 24409) = 13 := by decide +kernel
  have count_block_392 : Nat.count Nat.Prime 24537 = 2722 :=
    count_step 24409 24537 2709 13 (by decide) (by decide) count_block_391 delta_block_392
  have delta_block_393 : cntP 24537 (24665 - 24537) = 8 := by decide +kernel
  have count_block_393 : Nat.count Nat.Prime 24665 = 2730 :=
    count_step 24537 24665 2722 8 (by decide) (by decide) count_block_392 delta_block_393
  have delta_block_394 : cntP 24665 (24677 - 24665) = 1 := by decide +kernel
  have count_2732 : Nat.count Nat.Prime 24677 = 2731 :=
    count_step 24665 24677 2730 1 (by decide) (by decide) count_block_393 delta_block_394
  have delta_block_395 : cntP 24677 (24805 - 24677) = 12 := by decide +kernel
  have count_block_395 : Nat.count Nat.Prime 24805 = 2743 :=
    count_step 24677 24805 2731 12 (by decide) (by decide) count_2732 delta_block_395
  have delta_block_396 : cntP 24805 (24919 - 24805) = 10 := by decide +kernel
  have count_2754 : Nat.count Nat.Prime 24919 = 2753 :=
    count_step 24805 24919 2743 10 (by decide) (by decide) count_block_395 delta_block_396
  have delta_block_397 : cntP 24919 (25047 - 24919) = 13 := by decide +kernel
  have count_block_397 : Nat.count Nat.Prime 25047 = 2766 :=
    count_step 24919 25047 2753 13 (by decide) (by decide) count_2754 delta_block_397
  have delta_block_398 : cntP 25047 (25169 - 25047) = 11 := by decide +kernel
  have count_2778 : Nat.count Nat.Prime 25169 = 2777 :=
    count_step 25047 25169 2766 11 (by decide) (by decide) count_block_397 delta_block_398
  have delta_block_399 : cntP 25169 (25297 - 25169) = 11 := by decide +kernel
  have count_block_399 : Nat.count Nat.Prime 25297 = 2788 :=
    count_step 25169 25297 2777 11 (by decide) (by decide) count_2778 delta_block_399
  have delta_block_400 : cntP 25297 (25425 - 25297) = 15 := by decide +kernel
  have count_block_400 : Nat.count Nat.Prime 25425 = 2803 :=
    count_step 25297 25425 2788 15 (by decide) (by decide) count_block_399 delta_block_400
  have delta_block_401 : cntP 25425 (25553 - 25425) = 10 := by decide +kernel
  have count_block_401 : Nat.count Nat.Prime 25553 = 2813 :=
    count_step 25425 25553 2803 10 (by decide) (by decide) count_block_400 delta_block_401
  have delta_block_402 : cntP 25553 (25681 - 25553) = 16 := by decide +kernel
  have count_block_402 : Nat.count Nat.Prime 25681 = 2829 :=
    count_step 25553 25681 2813 16 (by decide) (by decide) count_block_401 delta_block_402
  have delta_block_403 : cntP 25681 (25809 - 25681) = 12 := by decide +kernel
  have count_block_403 : Nat.count Nat.Prime 25809 = 2841 :=
    count_step 25681 25809 2829 12 (by decide) (by decide) count_block_402 delta_block_403
  have delta_block_404 : cntP 25809 (25937 - 25809) = 12 := by decide +kernel
  have count_block_404 : Nat.count Nat.Prime 25937 = 2853 :=
    count_step 25809 25937 2841 12 (by decide) (by decide) count_block_403 delta_block_404
  have delta_block_405 : cntP 25937 (26017 - 25937) = 8 := by decide +kernel
  have count_2862 : Nat.count Nat.Prime 26017 = 2861 :=
    count_step 25937 26017 2853 8 (by decide) (by decide) count_block_404 delta_block_405
  have delta_block_406 : cntP 26017 (26145 - 26017) = 12 := by decide +kernel
  have count_block_406 : Nat.count Nat.Prime 26145 = 2873 :=
    count_step 26017 26145 2861 12 (by decide) (by decide) count_2862 delta_block_406
  have delta_block_407 : cntP 26145 (26273 - 26145) = 15 := by decide +kernel
  have count_block_407 : Nat.count Nat.Prime 26273 = 2888 :=
    count_step 26145 26273 2873 15 (by decide) (by decide) count_block_406 delta_block_407
  have delta_block_408 : cntP 26273 (26401 - 26273) = 12 := by decide +kernel
  have count_block_408 : Nat.count Nat.Prime 26401 = 2900 :=
    count_step 26273 26401 2888 12 (by decide) (by decide) count_block_407 delta_block_408
  have delta_block_409 : cntP 26401 (26529 - 26401) = 12 := by decide +kernel
  have count_block_409 : Nat.count Nat.Prime 26529 = 2912 :=
    count_step 26401 26529 2900 12 (by decide) (by decide) count_block_408 delta_block_409
  have delta_block_410 : cntP 26529 (26657 - 26529) = 10 := by decide +kernel
  have count_block_410 : Nat.count Nat.Prime 26657 = 2922 :=
    count_step 26529 26657 2912 10 (by decide) (by decide) count_block_409 delta_block_410
  have delta_block_411 : cntP 26657 (26785 - 26657) = 17 := by decide +kernel
  have count_block_411 : Nat.count Nat.Prime 26785 = 2939 :=
    count_step 26657 26785 2922 17 (by decide) (by decide) count_block_410 delta_block_411
  have delta_block_412 : cntP 26785 (26801 - 26785) = 0 := by decide +kernel
  have count_2940 : Nat.count Nat.Prime 26801 = 2939 :=
    count_step 26785 26801 2939 0 (by decide) (by decide) count_block_411 delta_block_412
  have delta_block_413 : cntP 26801 (26927 - 26801) = 14 := by decide +kernel
  have count_2954 : Nat.count Nat.Prime 26927 = 2953 :=
    count_step 26801 26927 2939 14 (by decide) (by decide) count_2940 delta_block_413
  have delta_block_414 : cntP 26927 (26959 - 26927) = 4 := by decide +kernel
  have count_2958 : Nat.count Nat.Prime 26959 = 2957 :=
    count_step 26927 26959 2953 4 (by decide) (by decide) count_2954 delta_block_414
  have delta_block_415 : cntP 26959 (27077 - 26959) = 12 := by decide +kernel
  have count_2970 : Nat.count Nat.Prime 27077 = 2969 :=
    count_step 26959 27077 2957 12 (by decide) (by decide) count_2958 delta_block_415
  have delta_block_416 : cntP 27077 (27205 - 27077) = 10 := by decide +kernel
  have count_block_416 : Nat.count Nat.Prime 27205 = 2979 :=
    count_step 27077 27205 2969 10 (by decide) (by decide) count_2970 delta_block_416
  have delta_block_417 : cntP 27205 (27333 - 27205) = 11 := by decide +kernel
  have count_block_417 : Nat.count Nat.Prime 27333 = 2990 :=
    count_step 27205 27333 2979 11 (by decide) (by decide) count_block_416 delta_block_417
  have delta_block_418 : cntP 27333 (27449 - 27333) = 9 := by decide +kernel
  have count_3000 : Nat.count Nat.Prime 27449 = 2999 :=
    count_step 27333 27449 2990 9 (by decide) (by decide) count_block_417 delta_block_418
  have delta_block_419 : cntP 27449 (27577 - 27449) = 11 := by decide +kernel
  have count_block_419 : Nat.count Nat.Prime 27577 = 3010 :=
    count_step 27449 27577 2999 11 (by decide) (by decide) count_3000 delta_block_419
  have delta_block_420 : cntP 27577 (27705 - 27577) = 12 := by decide +kernel
  have count_block_420 : Nat.count Nat.Prime 27705 = 3022 :=
    count_step 27577 27705 3010 12 (by decide) (by decide) count_block_419 delta_block_420
  have delta_block_421 : cntP 27705 (27833 - 27705) = 18 := by decide +kernel
  have count_block_421 : Nat.count Nat.Prime 27833 = 3040 :=
    count_step 27705 27833 3022 18 (by decide) (by decide) count_block_420 delta_block_421
  have delta_block_422 : cntP 27833 (27851 - 27833) = 1 := by decide +kernel
  have count_3042 : Nat.count Nat.Prime 27851 = 3041 :=
    count_step 27833 27851 3040 1 (by decide) (by decide) count_block_421 delta_block_422
  have delta_block_423 : cntP 27851 (27979 - 27851) = 12 := by decide +kernel
  have count_block_423 : Nat.count Nat.Prime 27979 = 3053 :=
    count_step 27851 27979 3041 12 (by decide) (by decide) count_3042 delta_block_423
  have delta_block_424 : cntP 27979 (28107 - 27979) = 13 := by decide +kernel
  have count_block_424 : Nat.count Nat.Prime 28107 = 3066 :=
    count_step 27979 28107 3053 13 (by decide) (by decide) count_block_423 delta_block_424
  have delta_block_425 : cntP 28107 (28235 - 28107) = 11 := by decide +kernel
  have count_block_425 : Nat.count Nat.Prime 28235 = 3077 :=
    count_step 28107 28235 3066 11 (by decide) (by decide) count_block_424 delta_block_425
  have delta_block_426 : cntP 28235 (28309 - 28235) = 6 := by decide +kernel
  have count_3084 : Nat.count Nat.Prime 28309 = 3083 :=
    count_step 28235 28309 3077 6 (by decide) (by decide) count_block_425 delta_block_426
  have delta_block_427 : cntP 28309 (28437 - 28309) = 11 := by decide +kernel
  have count_block_427 : Nat.count Nat.Prime 28437 = 3094 :=
    count_step 28309 28437 3083 11 (by decide) (by decide) count_3084 delta_block_427
  have delta_block_428 : cntP 28437 (28565 - 28437) = 13 := by decide +kernel
  have count_block_428 : Nat.count Nat.Prime 28565 = 3107 :=
    count_step 28437 28565 3094 13 (by decide) (by decide) count_block_427 delta_block_428
  have delta_block_429 : cntP 28565 (28649 - 28565) = 12 := by decide +kernel
  have count_3120 : Nat.count Nat.Prime 28649 = 3119 :=
    count_step 28565 28649 3107 12 (by decide) (by decide) count_block_428 delta_block_429
  have delta_block_430 : cntP 28649 (28777 - 28649) = 15 := by decide +kernel
  have count_block_430 : Nat.count Nat.Prime 28777 = 3134 :=
    count_step 28649 28777 3119 15 (by decide) (by decide) count_3120 delta_block_430
  have delta_block_431 : cntP 28777 (28905 - 28777) = 12 := by decide +kernel
  have count_block_431 : Nat.count Nat.Prime 28905 = 3146 :=
    count_step 28777 28905 3134 12 (by decide) (by decide) count_block_430 delta_block_431
  have delta_block_432 : cntP 28905 (29033 - 28905) = 12 := by decide +kernel
  have count_block_432 : Nat.count Nat.Prime 29033 = 3158 :=
    count_step 28905 29033 3146 12 (by decide) (by decide) count_block_431 delta_block_432
  have delta_block_433 : cntP 29033 (29161 - 29033) = 11 := by decide +kernel
  have count_block_433 : Nat.count Nat.Prime 29161 = 3169 :=
    count_step 29033 29161 3158 11 (by decide) (by decide) count_block_432 delta_block_433
  have delta_block_434 : cntP 29161 (29289 - 29161) = 13 := by decide +kernel
  have count_block_434 : Nat.count Nat.Prime 29289 = 3182 :=
    count_step 29161 29289 3169 13 (by decide) (by decide) count_block_433 delta_block_434
  have delta_block_435 : cntP 29289 (29387 - 29289) = 9 := by decide +kernel
  have count_3192 : Nat.count Nat.Prime 29387 = 3191 :=
    count_step 29289 29387 3182 9 (by decide) (by decide) count_block_434 delta_block_435
  have delta_block_436 : cntP 29387 (29515 - 29387) = 13 := by decide +kernel
  have count_block_436 : Nat.count Nat.Prime 29515 = 3204 :=
    count_step 29387 29515 3191 13 (by decide) (by decide) count_3192 delta_block_436
  have delta_block_437 : cntP 29515 (29573 - 29515) = 5 := by decide +kernel
  have count_3210 : Nat.count Nat.Prime 29573 = 3209 :=
    count_step 29515 29573 3204 5 (by decide) (by decide) count_block_436 delta_block_437
  have delta_block_438 : cntP 29573 (29701 - 29573) = 12 := by decide +kernel
  have count_block_438 : Nat.count Nat.Prime 29701 = 3221 :=
    count_step 29573 29701 3209 12 (by decide) (by decide) count_3210 delta_block_438
  have delta_block_439 : cntP 29701 (29717 - 29701) = 0 := by decide +kernel
  have count_3222 : Nat.count Nat.Prime 29717 = 3221 :=
    count_step 29701 29717 3221 0 (by decide) (by decide) count_block_438 delta_block_439
  have delta_block_440 : cntP 29717 (29819 - 29717) = 8 := by decide +kernel
  have count_3230 : Nat.count Nat.Prime 29819 = 3229 :=
    count_step 29717 29819 3221 8 (by decide) (by decide) count_3222 delta_block_440
  have delta_block_441 : cntP 29819 (29947 - 29819) = 12 := by decide +kernel
  have count_block_441 : Nat.count Nat.Prime 29947 = 3241 :=
    count_step 29819 29947 3229 12 (by decide) (by decide) count_3230 delta_block_441
  have delta_block_442 : cntP 29947 (30075 - 29947) = 10 := by decide +kernel
  have count_block_442 : Nat.count Nat.Prime 30075 = 3251 :=
    count_step 29947 30075 3241 10 (by decide) (by decide) count_block_441 delta_block_442
  have delta_block_443 : cntP 30075 (30119 - 30075) = 6 := by decide +kernel
  have count_3258 : Nat.count Nat.Prime 30119 = 3257 :=
    count_step 30075 30119 3251 6 (by decide) (by decide) count_block_442 delta_block_443
  have delta_block_444 : cntP 30119 (30247 - 30119) = 13 := by decide +kernel
  have count_block_444 : Nat.count Nat.Prime 30247 = 3270 :=
    count_step 30119 30247 3257 13 (by decide) (by decide) count_3258 delta_block_444
  have delta_block_445 : cntP 30247 (30375 - 30247) = 12 := by decide +kernel
  have count_block_445 : Nat.count Nat.Prime 30375 = 3282 :=
    count_step 30247 30375 3270 12 (by decide) (by decide) count_block_444 delta_block_445
  have delta_block_446 : cntP 30375 (30503 - 30375) = 11 := by decide +kernel
  have count_block_446 : Nat.count Nat.Prime 30503 = 3293 :=
    count_step 30375 30503 3282 11 (by decide) (by decide) count_block_445 delta_block_446
  have delta_block_447 : cntP 30503 (30631 - 30503) = 9 := by decide +kernel
  have count_block_447 : Nat.count Nat.Prime 30631 = 3302 :=
    count_step 30503 30631 3293 9 (by decide) (by decide) count_block_446 delta_block_447
  have delta_block_448 : cntP 30631 (30759 - 30631) = 14 := by decide +kernel
  have count_block_448 : Nat.count Nat.Prime 30759 = 3316 :=
    count_step 30631 30759 3302 14 (by decide) (by decide) count_block_447 delta_block_448
  have delta_block_449 : cntP 30759 (30803 - 30759) = 3 := by decide +kernel
  have count_3320 : Nat.count Nat.Prime 30803 = 3319 :=
    count_step 30759 30803 3316 3 (by decide) (by decide) count_block_448 delta_block_449
  have delta_block_450 : cntP 30803 (30931 - 30803) = 14 := by decide +kernel
  have count_block_450 : Nat.count Nat.Prime 30931 = 3333 :=
    count_step 30803 30931 3319 14 (by decide) (by decide) count_3320 delta_block_450
  have delta_block_451 : cntP 30931 (31059 - 30931) = 12 := by decide +kernel
  have count_block_451 : Nat.count Nat.Prime 31059 = 3345 :=
    count_step 30931 31059 3333 12 (by decide) (by decide) count_block_450 delta_block_451
  have delta_block_452 : cntP 31059 (31183 - 31059) = 14 := by decide +kernel
  have count_3360 : Nat.count Nat.Prime 31183 = 3359 :=
    count_step 31059 31183 3345 14 (by decide) (by decide) count_block_451 delta_block_452
  have delta_block_453 : cntP 31183 (31311 - 31183) = 15 := by decide +kernel
  have count_block_453 : Nat.count Nat.Prime 31311 = 3374 :=
    count_step 31183 31311 3359 15 (by decide) (by decide) count_3360 delta_block_453
  have delta_block_454 : cntP 31311 (31439 - 31311) = 11 := by decide +kernel
  have count_block_454 : Nat.count Nat.Prime 31439 = 3385 :=
    count_step 31311 31439 3374 11 (by decide) (by decide) count_block_453 delta_block_454
  have delta_block_455 : cntP 31439 (31567 - 31439) = 11 := by decide +kernel
  have count_block_455 : Nat.count Nat.Prime 31567 = 3396 :=
    count_step 31439 31567 3385 11 (by decide) (by decide) count_block_454 delta_block_455
  have delta_block_456 : cntP 31567 (31695 - 31567) = 12 := by decide +kernel
  have count_block_456 : Nat.count Nat.Prime 31695 = 3408 :=
    count_step 31567 31695 3396 12 (by decide) (by decide) count_block_455 delta_block_456
  have delta_block_457 : cntP 31695 (31823 - 31695) = 12 := by decide +kernel
  have count_block_457 : Nat.count Nat.Prime 31823 = 3420 :=
    count_step 31695 31823 3408 12 (by decide) (by decide) count_block_456 delta_block_457
  have delta_block_458 : cntP 31823 (31951 - 31823) = 7 := by decide +kernel
  have count_block_458 : Nat.count Nat.Prime 31951 = 3427 :=
    count_step 31823 31951 3420 7 (by decide) (by decide) count_block_457 delta_block_458
  have delta_block_459 : cntP 31951 (32079 - 31951) = 15 := by decide +kernel
  have count_block_459 : Nat.count Nat.Prime 32079 = 3442 :=
    count_step 31951 32079 3427 15 (by decide) (by decide) count_block_458 delta_block_459
  have delta_block_460 : cntP 32079 (32207 - 32079) = 13 := by decide +kernel
  have count_block_460 : Nat.count Nat.Prime 32207 = 3455 :=
    count_step 32079 32207 3442 13 (by decide) (by decide) count_block_459 delta_block_460
  have delta_block_461 : cntP 32207 (32297 - 32207) = 6 := by decide +kernel
  have count_3462 : Nat.count Nat.Prime 32297 = 3461 :=
    count_step 32207 32297 3455 6 (by decide) (by decide) count_block_460 delta_block_461
  have delta_block_462 : cntP 32297 (32425 - 32297) = 19 := by decide +kernel
  have count_block_462 : Nat.count Nat.Prime 32425 = 3480 :=
    count_step 32297 32425 3461 19 (by decide) (by decide) count_3462 delta_block_462
  have delta_block_463 : cntP 32425 (32553 - 32425) = 12 := by decide +kernel
  have count_block_463 : Nat.count Nat.Prime 32553 = 3492 :=
    count_step 32425 32553 3480 12 (by decide) (by decide) count_block_462 delta_block_463
  have delta_block_464 : cntP 32553 (32609 - 32553) = 7 := by decide +kernel
  have count_3500 : Nat.count Nat.Prime 32609 = 3499 :=
    count_step 32553 32609 3492 7 (by decide) (by decide) count_block_463 delta_block_464
  have delta_block_465 : cntP 32609 (32737 - 32609) = 12 := by decide +kernel
  have count_block_465 : Nat.count Nat.Prime 32737 = 3511 :=
    count_step 32609 32737 3499 12 (by decide) (by decide) count_3500 delta_block_465
  have delta_block_466 : cntP 32737 (32801 - 32737) = 6 := by decide +kernel
  have count_3518 : Nat.count Nat.Prime 32801 = 3517 :=
    count_step 32737 32801 3511 6 (by decide) (by decide) count_block_465 delta_block_466
  have delta_block_467 : cntP 32801 (32929 - 32801) = 11 := by decide +kernel
  have count_block_467 : Nat.count Nat.Prime 32929 = 3528 :=
    count_step 32801 32929 3517 11 (by decide) (by decide) count_3518 delta_block_467
  have delta_block_468 : cntP 32929 (32939 - 32929) = 1 := by decide +kernel
  have count_3530 : Nat.count Nat.Prime 32939 = 3529 :=
    count_step 32929 32939 3528 1 (by decide) (by decide) count_block_467 delta_block_468
  have delta_block_469 : cntP 32939 (33023 - 32939) = 10 := by decide +kernel
  have count_3540 : Nat.count Nat.Prime 33023 = 3539 :=
    count_step 32939 33023 3529 10 (by decide) (by decide) count_3530 delta_block_469
  have delta_block_470 : cntP 33023 (33151 - 33023) = 13 := by decide +kernel
  have count_block_470 : Nat.count Nat.Prime 33151 = 3552 :=
    count_step 33023 33151 3539 13 (by decide) (by decide) count_3540 delta_block_470
  have delta_block_471 : cntP 33151 (33279 - 33151) = 10 := by decide +kernel
  have count_block_471 : Nat.count Nat.Prime 33279 = 3562 :=
    count_step 33151 33279 3552 10 (by decide) (by decide) count_block_470 delta_block_471
  have delta_block_472 : cntP 33279 (33407 - 33279) = 15 := by decide +kernel
  have count_block_472 : Nat.count Nat.Prime 33407 = 3577 :=
    count_step 33279 33407 3562 15 (by decide) (by decide) count_block_471 delta_block_472
  have delta_block_473 : cntP 33407 (33535 - 33407) = 13 := by decide +kernel
  have count_block_473 : Nat.count Nat.Prime 33535 = 3590 :=
    count_step 33407 33535 3577 13 (by decide) (by decide) count_block_472 delta_block_473
  have delta_block_474 : cntP 33535 (33577 - 33535) = 3 := by decide +kernel
  have count_3594 : Nat.count Nat.Prime 33577 = 3593 :=
    count_step 33535 33577 3590 3 (by decide) (by decide) count_block_473 delta_block_474
  have delta_block_475 : cntP 33577 (33705 - 33577) = 16 := by decide +kernel
  have count_block_475 : Nat.count Nat.Prime 33705 = 3609 :=
    count_step 33577 33705 3593 16 (by decide) (by decide) count_3594 delta_block_475
  have delta_block_476 : cntP 33705 (33833 - 33705) = 15 := by decide +kernel
  have count_block_476 : Nat.count Nat.Prime 33833 = 3624 :=
    count_step 33705 33833 3609 15 (by decide) (by decide) count_block_475 delta_block_476
  have delta_block_477 : cntP 33833 (33961 - 33833) = 11 := by decide +kernel
  have count_block_477 : Nat.count Nat.Prime 33961 = 3635 :=
    count_step 33833 33961 3624 11 (by decide) (by decide) count_block_476 delta_block_477
  have delta_block_478 : cntP 33961 (34089 - 33961) = 9 := by decide +kernel
  have count_block_478 : Nat.count Nat.Prime 34089 = 3644 :=
    count_step 33961 34089 3635 9 (by decide) (by decide) count_block_477 delta_block_478
  have delta_block_479 : cntP 34089 (34217 - 34089) = 11 := by decide +kernel
  have count_block_479 : Nat.count Nat.Prime 34217 = 3655 :=
    count_step 34089 34217 3644 11 (by decide) (by decide) count_block_478 delta_block_479
  have delta_block_480 : cntP 34217 (34345 - 34217) = 15 := by decide +kernel
  have count_block_480 : Nat.count Nat.Prime 34345 = 3670 :=
    count_step 34217 34345 3655 15 (by decide) (by decide) count_block_479 delta_block_480
  have delta_block_481 : cntP 34345 (34473 - 34345) = 12 := by decide +kernel
  have count_block_481 : Nat.count Nat.Prime 34473 = 3682 :=
    count_step 34345 34473 3670 12 (by decide) (by decide) count_block_480 delta_block_481
  have delta_block_482 : cntP 34473 (34601 - 34473) = 13 := by decide +kernel
  have count_block_482 : Nat.count Nat.Prime 34601 = 3695 :=
    count_step 34473 34601 3682 13 (by decide) (by decide) count_block_481 delta_block_482
  have delta_block_483 : cntP 34601 (34729 - 34601) = 13 := by decide +kernel
  have count_block_483 : Nat.count Nat.Prime 34729 = 3708 :=
    count_step 34601 34729 3695 13 (by decide) (by decide) count_block_482 delta_block_483
  have delta_block_484 : cntP 34729 (34739 - 34729) = 1 := by decide +kernel
  have count_3710 : Nat.count Nat.Prime 34739 = 3709 :=
    count_step 34729 34739 3708 1 (by decide) (by decide) count_block_483 delta_block_484
  have delta_block_485 : cntP 34739 (34847 - 34739) = 10 := by decide +kernel
  have count_3720 : Nat.count Nat.Prime 34847 = 3719 :=
    count_step 34739 34847 3709 10 (by decide) (by decide) count_3710 delta_block_485
  have delta_block_486 : cntP 34847 (34975 - 34847) = 12 := by decide +kernel
  have count_block_486 : Nat.count Nat.Prime 34975 = 3731 :=
    count_step 34847 34975 3719 12 (by decide) (by decide) count_3720 delta_block_486
  have delta_block_487 : cntP 34975 (35103 - 34975) = 11 := by decide +kernel
  have count_block_487 : Nat.count Nat.Prime 35103 = 3742 :=
    count_step 34975 35103 3731 11 (by decide) (by decide) count_block_486 delta_block_487
  have delta_block_488 : cntP 35103 (35231 - 35103) = 12 := by decide +kernel
  have count_block_488 : Nat.count Nat.Prime 35231 = 3754 :=
    count_step 35103 35231 3742 12 (by decide) (by decide) count_block_487 delta_block_488
  have delta_block_489 : cntP 35231 (35317 - 35231) = 7 := by decide +kernel
  have count_3762 : Nat.count Nat.Prime 35317 = 3761 :=
    count_step 35231 35317 3754 7 (by decide) (by decide) count_block_488 delta_block_489
  have delta_block_490 : cntP 35317 (35445 - 35317) = 13 := by decide +kernel
  have count_block_490 : Nat.count Nat.Prime 35445 = 3774 :=
    count_step 35317 35445 3761 13 (by decide) (by decide) count_3762 delta_block_490
  have delta_block_491 : cntP 35445 (35573 - 35445) = 13 := by decide +kernel
  have count_block_491 : Nat.count Nat.Prime 35573 = 3787 :=
    count_step 35445 35573 3774 13 (by decide) (by decide) count_block_490 delta_block_491
  have delta_block_492 : cntP 35573 (35701 - 35573) = 8 := by decide +kernel
  have count_block_492 : Nat.count Nat.Prime 35701 = 3795 :=
    count_step 35573 35701 3787 8 (by decide) (by decide) count_block_491 delta_block_492
  have delta_block_493 : cntP 35701 (35803 - 35701) = 8 := by decide +kernel
  have count_3804 : Nat.count Nat.Prime 35803 = 3803 :=
    count_step 35701 35803 3795 8 (by decide) (by decide) count_block_492 delta_block_493
  have delta_block_494 : cntP 35803 (35931 - 35803) = 13 := by decide +kernel
  have count_block_494 : Nat.count Nat.Prime 35931 = 3816 :=
    count_step 35803 35931 3803 13 (by decide) (by decide) count_3804 delta_block_494
  have delta_block_495 : cntP 35931 (36059 - 35931) = 13 := by decide +kernel
  have count_block_495 : Nat.count Nat.Prime 36059 = 3829 :=
    count_step 35931 36059 3816 13 (by decide) (by decide) count_block_494 delta_block_495
  have delta_block_496 : cntP 36059 (36187 - 36059) = 11 := by decide +kernel
  have count_block_496 : Nat.count Nat.Prime 36187 = 3840 :=
    count_step 36059 36187 3829 11 (by decide) (by decide) count_block_495 delta_block_496
  have delta_block_497 : cntP 36187 (36263 - 36187) = 7 := by decide +kernel
  have count_3848 : Nat.count Nat.Prime 36263 = 3847 :=
    count_step 36187 36263 3840 7 (by decide) (by decide) count_block_496 delta_block_497
  have delta_block_498 : cntP 36263 (36299 - 36263) = 4 := by decide +kernel
  have count_3852 : Nat.count Nat.Prime 36299 = 3851 :=
    count_step 36263 36299 3847 4 (by decide) (by decide) count_3848 delta_block_498
  have delta_block_499 : cntP 36299 (36427 - 36299) = 10 := by decide +kernel
  have count_block_499 : Nat.count Nat.Prime 36427 = 3861 :=
    count_step 36299 36427 3851 10 (by decide) (by decide) count_3852 delta_block_499
  have delta_block_500 : cntP 36427 (36555 - 36427) = 14 := by decide +kernel
  have count_block_500 : Nat.count Nat.Prime 36555 = 3875 :=
    count_step 36427 36555 3861 14 (by decide) (by decide) count_block_499 delta_block_500
  have delta_block_501 : cntP 36555 (36683 - 36555) = 13 := by decide +kernel
  have count_block_501 : Nat.count Nat.Prime 36683 = 3888 :=
    count_step 36555 36683 3875 13 (by decide) (by decide) count_block_500 delta_block_501
  have delta_block_502 : cntP 36683 (36811 - 36683) = 16 := by decide +kernel
  have count_block_502 : Nat.count Nat.Prime 36811 = 3904 :=
    count_step 36683 36811 3888 16 (by decide) (by decide) count_block_501 delta_block_502
  have delta_block_503 : cntP 36811 (36931 - 36811) = 13 := by decide +kernel
  have count_3918 : Nat.count Nat.Prime 36931 = 3917 :=
    count_step 36811 36931 3904 13 (by decide) (by decide) count_block_502 delta_block_503
  have delta_block_504 : cntP 36931 (36947 - 36931) = 2 := by decide +kernel
  have count_3920 : Nat.count Nat.Prime 36947 = 3919 :=
    count_step 36931 36947 3917 2 (by decide) (by decide) count_3918 delta_block_504
  have delta_block_505 : cntP 36947 (37003 - 36947) = 4 := by decide +kernel
  have count_3924 : Nat.count Nat.Prime 37003 = 3923 :=
    count_step 36947 37003 3919 4 (by decide) (by decide) count_3920 delta_block_505
  have delta_block_506 : cntP 37003 (37131 - 37003) = 12 := by decide +kernel
  have count_block_506 : Nat.count Nat.Prime 37131 = 3935 :=
    count_step 37003 37131 3923 12 (by decide) (by decide) count_3924 delta_block_506
  have delta_block_507 : cntP 37131 (37259 - 37131) = 11 := by decide +kernel
  have count_block_507 : Nat.count Nat.Prime 37259 = 3946 :=
    count_step 37131 37259 3935 11 (by decide) (by decide) count_block_506 delta_block_507
  have delta_block_508 : cntP 37259 (37387 - 37259) = 13 := by decide +kernel
  have count_block_508 : Nat.count Nat.Prime 37387 = 3959 :=
    count_step 37259 37387 3946 13 (by decide) (by decide) count_block_507 delta_block_508
  have delta_block_509 : cntP 37387 (37515 - 37387) = 12 := by decide +kernel
  have count_block_509 : Nat.count Nat.Prime 37515 = 3971 :=
    count_step 37387 37515 3959 12 (by decide) (by decide) count_block_508 delta_block_509
  have delta_block_510 : cntP 37515 (37643 - 37515) = 15 := by decide +kernel
  have count_block_510 : Nat.count Nat.Prime 37643 = 3986 :=
    count_step 37515 37643 3971 15 (by decide) (by decide) count_block_509 delta_block_510
  have delta_block_511 : cntP 37643 (37771 - 37643) = 9 := by decide +kernel
  have count_block_511 : Nat.count Nat.Prime 37771 = 3995 :=
    count_step 37643 37771 3986 9 (by decide) (by decide) count_block_510 delta_block_511
  have delta_block_512 : cntP 37771 (37847 - 37771) = 6 := by decide +kernel
  have count_4002 : Nat.count Nat.Prime 37847 = 4001 :=
    count_step 37771 37847 3995 6 (by decide) (by decide) count_block_511 delta_block_512
  have delta_block_513 : cntP 37847 (37975 - 37847) = 12 := by decide +kernel
  have count_block_513 : Nat.count Nat.Prime 37975 = 4013 :=
    count_step 37847 37975 4001 12 (by decide) (by decide) count_4002 delta_block_513
  have delta_block_514 : cntP 37975 (38103 - 37975) = 10 := by decide +kernel
  have count_block_514 : Nat.count Nat.Prime 38103 = 4023 :=
    count_step 37975 38103 4013 10 (by decide) (by decide) count_block_513 delta_block_514
  have delta_block_515 : cntP 38103 (38231 - 38103) = 11 := by decide +kernel
  have count_block_515 : Nat.count Nat.Prime 38231 = 4034 :=
    count_step 38103 38231 4023 11 (by decide) (by decide) count_block_514 delta_block_515
  have delta_block_516 : cntP 38231 (38359 - 38231) = 15 := by decide +kernel
  have count_block_516 : Nat.count Nat.Prime 38359 = 4049 :=
    count_step 38231 38359 4034 15 (by decide) (by decide) count_block_515 delta_block_516
  have delta_block_517 : cntP 38359 (38487 - 38359) = 9 := by decide +kernel
  have count_block_517 : Nat.count Nat.Prime 38487 = 4058 :=
    count_step 38359 38487 4049 9 (by decide) (by decide) count_block_516 delta_block_517
  have delta_block_518 : cntP 38487 (38615 - 38487) = 10 := by decide +kernel
  have count_block_518 : Nat.count Nat.Prime 38615 = 4068 :=
    count_step 38487 38615 4058 10 (by decide) (by decide) count_block_517 delta_block_518
  have delta_block_519 : cntP 38615 (38713 - 38615) = 11 := by decide +kernel
  have count_4080 : Nat.count Nat.Prime 38713 = 4079 :=
    count_step 38615 38713 4068 11 (by decide) (by decide) count_block_518 delta_block_519
  have delta_block_520 : cntP 38713 (38841 - 38713) = 13 := by decide +kernel
  have count_block_520 : Nat.count Nat.Prime 38841 = 4092 :=
    count_step 38713 38841 4079 13 (by decide) (by decide) count_4080 delta_block_520
  have delta_block_521 : cntP 38841 (38969 - 38841) = 12 := by decide +kernel
  have count_block_521 : Nat.count Nat.Prime 38969 = 4104 :=
    count_step 38841 38969 4092 12 (by decide) (by decide) count_block_520 delta_block_521
  have delta_block_522 : cntP 38969 (39047 - 38969) = 7 := by decide +kernel
  have count_4112 : Nat.count Nat.Prime 39047 = 4111 :=
    count_step 38969 39047 4104 7 (by decide) (by decide) count_block_521 delta_block_522
  have delta_block_523 : cntP 39047 (39175 - 39047) = 13 := by decide +kernel
  have count_block_523 : Nat.count Nat.Prime 39175 = 4124 :=
    count_step 39047 39175 4111 13 (by decide) (by decide) count_4112 delta_block_523
  have delta_block_524 : cntP 39175 (39303 - 39175) = 13 := by decide +kernel
  have count_block_524 : Nat.count Nat.Prime 39303 = 4137 :=
    count_step 39175 39303 4124 13 (by decide) (by decide) count_block_523 delta_block_524
  have delta_block_525 : cntP 39303 (39431 - 39303) = 13 := by decide +kernel
  have count_block_525 : Nat.count Nat.Prime 39431 = 4150 :=
    count_step 39303 39431 4137 13 (by decide) (by decide) count_block_524 delta_block_525
  have delta_block_526 : cntP 39431 (39511 - 39431) = 7 := by decide +kernel
  have count_4158 : Nat.count Nat.Prime 39511 = 4157 :=
    count_step 39431 39511 4150 7 (by decide) (by decide) count_block_525 delta_block_526
  have delta_block_527 : cntP 39511 (39639 - 39511) = 11 := by decide +kernel
  have count_block_527 : Nat.count Nat.Prime 39639 = 4168 :=
    count_step 39511 39639 4157 11 (by decide) (by decide) count_4158 delta_block_527
  have delta_block_528 : cntP 39639 (39767 - 39639) = 11 := by decide +kernel
  have count_block_528 : Nat.count Nat.Prime 39767 = 4179 :=
    count_step 39639 39767 4168 11 (by decide) (by decide) count_block_527 delta_block_528
  have delta_block_529 : cntP 39767 (39895 - 39767) = 16 := by decide +kernel
  have count_block_529 : Nat.count Nat.Prime 39895 = 4195 :=
    count_step 39767 39895 4179 16 (by decide) (by decide) count_block_528 delta_block_529
  have delta_block_530 : cntP 39895 (40023 - 39895) = 10 := by decide +kernel
  have count_block_530 : Nat.count Nat.Prime 40023 = 4205 :=
    count_step 39895 40023 4195 10 (by decide) (by decide) count_block_529 delta_block_530
  have delta_block_531 : cntP 40023 (40151 - 40023) = 11 := by decide +kernel
  have count_block_531 : Nat.count Nat.Prime 40151 = 4216 :=
    count_step 40023 40151 4205 11 (by decide) (by decide) count_block_530 delta_block_531
  have delta_block_532 : cntP 40151 (40153 - 40151) = 1 := by decide +kernel
  have count_4218 : Nat.count Nat.Prime 40153 = 4217 :=
    count_step 40151 40153 4216 1 (by decide) (by decide) count_block_531 delta_block_532
  have delta_block_533 : cntP 40153 (40169 - 40153) = 2 := by decide +kernel
  have count_4220 : Nat.count Nat.Prime 40169 = 4219 :=
    count_step 40153 40169 4217 2 (by decide) (by decide) count_4218 delta_block_533
  have delta_block_534 : cntP 40169 (40297 - 40169) = 12 := by decide +kernel
  have count_block_534 : Nat.count Nat.Prime 40297 = 4231 :=
    count_step 40169 40297 4219 12 (by decide) (by decide) count_4220 delta_block_534
  have delta_block_535 : cntP 40297 (40425 - 40297) = 6 := by decide +kernel
  have count_block_535 : Nat.count Nat.Prime 40425 = 4237 :=
    count_step 40297 40425 4231 6 (by decide) (by decide) count_block_534 delta_block_535
  have delta_block_536 : cntP 40425 (40553 - 40425) = 14 := by decide +kernel
  have count_block_536 : Nat.count Nat.Prime 40553 = 4251 :=
    count_step 40425 40553 4237 14 (by decide) (by decide) count_block_535 delta_block_536
  have delta_block_537 : cntP 40553 (40681 - 40553) = 9 := by decide +kernel
  have count_block_537 : Nat.count Nat.Prime 40681 = 4260 :=
    count_step 40553 40681 4251 9 (by decide) (by decide) count_block_536 delta_block_537
  have delta_block_538 : cntP 40681 (40697 - 40681) = 1 := by decide +kernel
  have count_4262 : Nat.count Nat.Prime 40697 = 4261 :=
    count_step 40681 40697 4260 1 (by decide) (by decide) count_block_537 delta_block_538
  have delta_block_539 : cntP 40697 (40825 - 40697) = 13 := by decide +kernel
  have count_block_539 : Nat.count Nat.Prime 40825 = 4274 :=
    count_step 40697 40825 4261 13 (by decide) (by decide) count_4262 delta_block_539
  have delta_block_540 : cntP 40825 (40953 - 40825) = 14 := by decide +kernel
  have count_block_540 : Nat.count Nat.Prime 40953 = 4288 :=
    count_step 40825 40953 4274 14 (by decide) (by decide) count_block_539 delta_block_540
  have delta_block_541 : cntP 40953 (40973 - 40953) = 1 := by decide +kernel
  have count_4290 : Nat.count Nat.Prime 40973 = 4289 :=
    count_step 40953 40973 4288 1 (by decide) (by decide) count_block_540 delta_block_541
  have delta_block_542 : cntP 40973 (41101 - 40973) = 11 := by decide +kernel
  have count_block_542 : Nat.count Nat.Prime 41101 = 4300 :=
    count_step 40973 41101 4289 11 (by decide) (by decide) count_4290 delta_block_542
  have delta_block_543 : cntP 41101 (41229 - 41101) = 16 := by decide +kernel
  have count_block_543 : Nat.count Nat.Prime 41229 = 4316 :=
    count_step 41101 41229 4300 16 (by decide) (by decide) count_block_542 delta_block_543
  have delta_block_544 : cntP 41229 (41357 - 41229) = 11 := by decide +kernel
  have count_block_544 : Nat.count Nat.Prime 41357 = 4327 :=
    count_step 41229 41357 4316 11 (by decide) (by decide) count_block_543 delta_block_544
  have delta_block_545 : cntP 41357 (41479 - 41357) = 10 := by decide +kernel
  have count_4338 : Nat.count Nat.Prime 41479 = 4337 :=
    count_step 41357 41479 4327 10 (by decide) (by decide) count_block_544 delta_block_545
  have delta_block_546 : cntP 41479 (41603 - 41479) = 12 := by decide +kernel
  have count_4350 : Nat.count Nat.Prime 41603 = 4349 :=
    count_step 41479 41603 4337 12 (by decide) (by decide) count_4338 delta_block_546
  have delta_block_547 : cntP 41603 (41729 - 41603) = 14 := by decide +kernel
  have count_4364 : Nat.count Nat.Prime 41729 = 4363 :=
    count_step 41603 41729 4349 14 (by decide) (by decide) count_4350 delta_block_547
  have delta_block_548 : cntP 41729 (41857 - 41729) = 12 := by decide +kernel
  have count_block_548 : Nat.count Nat.Prime 41857 = 4375 :=
    count_step 41729 41857 4363 12 (by decide) (by decide) count_4364 delta_block_548
  have delta_block_549 : cntP 41857 (41985 - 41857) = 16 := by decide +kernel
  have count_block_549 : Nat.count Nat.Prime 41985 = 4391 :=
    count_step 41857 41985 4375 16 (by decide) (by decide) count_block_548 delta_block_549
  have delta_block_550 : cntP 41985 (42113 - 41985) = 12 := by decide +kernel
  have count_block_550 : Nat.count Nat.Prime 42113 = 4403 :=
    count_step 41985 42113 4391 12 (by decide) (by decide) count_block_549 delta_block_550
  have delta_block_551 : cntP 42113 (42241 - 42113) = 14 := by decide +kernel
  have count_block_551 : Nat.count Nat.Prime 42241 = 4417 :=
    count_step 42113 42241 4403 14 (by decide) (by decide) count_block_550 delta_block_551
  have delta_block_552 : cntP 42241 (42323 - 42241) = 6 := by decide +kernel
  have count_4424 : Nat.count Nat.Prime 42323 = 4423 :=
    count_step 42241 42323 4417 6 (by decide) (by decide) count_block_551 delta_block_552
  have delta_block_553 : cntP 42323 (42451 - 42323) = 15 := by decide +kernel
  have count_block_553 : Nat.count Nat.Prime 42451 = 4438 :=
    count_step 42323 42451 4423 15 (by decide) (by decide) count_4424 delta_block_553
  have delta_block_554 : cntP 42451 (42509 - 42451) = 9 := by decide +kernel
  have count_4448 : Nat.count Nat.Prime 42509 = 4447 :=
    count_step 42451 42509 4438 9 (by decide) (by decide) count_block_553 delta_block_554
  have delta_block_555 : cntP 42509 (42637 - 42509) = 8 := by decide +kernel
  have count_block_555 : Nat.count Nat.Prime 42637 = 4455 :=
    count_step 42509 42637 4447 8 (by decide) (by decide) count_4448 delta_block_555
  have delta_block_556 : cntP 42637 (42765 - 42637) = 16 := by decide +kernel
  have count_block_556 : Nat.count Nat.Prime 42765 = 4471 :=
    count_step 42637 42765 4455 16 (by decide) (by decide) count_block_555 delta_block_556
  have delta_block_557 : cntP 42765 (42893 - 42765) = 12 := by decide +kernel
  have count_block_557 : Nat.count Nat.Prime 42893 = 4483 :=
    count_step 42765 42893 4471 12 (by decide) (by decide) count_block_556 delta_block_557
  have delta_block_558 : cntP 42893 (43021 - 42893) = 14 := by decide +kernel
  have count_block_558 : Nat.count Nat.Prime 43021 = 4497 :=
    count_step 42893 43021 4483 14 (by decide) (by decide) count_block_557 delta_block_558
  have delta_block_559 : cntP 43021 (43149 - 43021) = 9 := by decide +kernel
  have count_block_559 : Nat.count Nat.Prime 43149 = 4506 :=
    count_step 43021 43149 4497 9 (by decide) (by decide) count_block_558 delta_block_559
  have delta_block_560 : cntP 43149 (43277 - 43149) = 10 := by decide +kernel
  have count_block_560 : Nat.count Nat.Prime 43277 = 4516 :=
    count_step 43149 43277 4506 10 (by decide) (by decide) count_block_559 delta_block_560
  have delta_block_561 : cntP 43277 (43291 - 43277) = 1 := by decide +kernel
  have count_4518 : Nat.count Nat.Prime 43291 = 4517 :=
    count_step 43277 43291 4516 1 (by decide) (by decide) count_block_560 delta_block_561
  have delta_block_562 : cntP 43291 (43419 - 43291) = 10 := by decide +kernel
  have count_block_562 : Nat.count Nat.Prime 43419 = 4527 :=
    count_step 43291 43419 4517 10 (by decide) (by decide) count_4518 delta_block_562
  have delta_block_563 : cntP 43419 (43547 - 43419) = 10 := by decide +kernel
  have count_block_563 : Nat.count Nat.Prime 43547 = 4537 :=
    count_step 43419 43547 4527 10 (by decide) (by decide) count_block_562 delta_block_563
  have delta_block_564 : cntP 43547 (43675 - 43547) = 14 := by decide +kernel
  have count_block_564 : Nat.count Nat.Prime 43675 = 4551 :=
    count_step 43547 43675 4537 14 (by decide) (by decide) count_block_563 delta_block_564
  have delta_block_565 : cntP 43675 (43803 - 43675) = 13 := by decide +kernel
  have count_block_565 : Nat.count Nat.Prime 43803 = 4564 :=
    count_step 43675 43803 4551 13 (by decide) (by decide) count_block_564 delta_block_565
  have delta_block_566 : cntP 43803 (43931 - 43803) = 5 := by decide +kernel
  have count_block_566 : Nat.count Nat.Prime 43931 = 4569 :=
    count_step 43803 43931 4564 5 (by decide) (by decide) count_block_565 delta_block_566
  have delta_block_567 : cntP 43931 (44059 - 43931) = 16 := by decide +kernel
  have count_block_567 : Nat.count Nat.Prime 44059 = 4585 :=
    count_step 43931 44059 4569 16 (by decide) (by decide) count_block_566 delta_block_567
  have delta_block_568 : cntP 44059 (44187 - 44059) = 13 := by decide +kernel
  have count_block_568 : Nat.count Nat.Prime 44187 = 4598 :=
    count_step 44059 44187 4585 13 (by decide) (by decide) count_block_567 delta_block_568
  have delta_block_569 : cntP 44187 (44315 - 44187) = 14 := by decide +kernel
  have count_block_569 : Nat.count Nat.Prime 44315 = 4612 :=
    count_step 44187 44315 4598 14 (by decide) (by decide) count_block_568 delta_block_569
  have delta_block_570 : cntP 44315 (44443 - 44315) = 7 := by decide +kernel
  have count_block_570 : Nat.count Nat.Prime 44443 = 4619 :=
    count_step 44315 44443 4612 7 (by decide) (by decide) count_block_569 delta_block_570
  have delta_block_571 : cntP 44443 (44571 - 44443) = 14 := by decide +kernel
  have count_block_571 : Nat.count Nat.Prime 44571 = 4633 :=
    count_step 44443 44571 4619 14 (by decide) (by decide) count_block_570 delta_block_571
  have delta_block_572 : cntP 44571 (44623 - 44571) = 4 := by decide +kernel
  have count_4638 : Nat.count Nat.Prime 44623 = 4637 :=
    count_step 44571 44623 4633 4 (by decide) (by decide) count_block_571 delta_block_572
  have delta_block_573 : cntP 44623 (44751 - 44623) = 13 := by decide +kernel
  have count_block_573 : Nat.count Nat.Prime 44751 = 4650 :=
    count_step 44623 44751 4637 13 (by decide) (by decide) count_4638 delta_block_573
  have delta_block_574 : cntP 44751 (44879 - 44751) = 12 := by decide +kernel
  have count_block_574 : Nat.count Nat.Prime 44879 = 4662 :=
    count_step 44751 44879 4650 12 (by decide) (by decide) count_block_573 delta_block_574
  have delta_block_575 : cntP 44879 (45007 - 44879) = 13 := by decide +kernel
  have count_block_575 : Nat.count Nat.Prime 45007 = 4675 :=
    count_step 44879 45007 4662 13 (by decide) (by decide) count_block_574 delta_block_575
  have delta_block_576 : cntP 45007 (45135 - 45007) = 10 := by decide +kernel
  have count_block_576 : Nat.count Nat.Prime 45135 = 4685 :=
    count_step 45007 45135 4675 10 (by decide) (by decide) count_block_575 delta_block_576
  have delta_block_577 : cntP 45135 (45263 - 45135) = 10 := by decide +kernel
  have count_block_577 : Nat.count Nat.Prime 45263 = 4695 :=
    count_step 45135 45263 4685 10 (by decide) (by decide) count_block_576 delta_block_577
  have delta_block_578 : cntP 45263 (45391 - 45263) = 14 := by decide +kernel
  have count_block_578 : Nat.count Nat.Prime 45391 = 4709 :=
    count_step 45263 45391 4695 14 (by decide) (by decide) count_block_577 delta_block_578
  have delta_block_579 : cntP 45391 (45519 - 45391) = 9 := by decide +kernel
  have count_block_579 : Nat.count Nat.Prime 45519 = 4718 :=
    count_step 45391 45519 4709 9 (by decide) (by decide) count_block_578 delta_block_579
  have delta_block_580 : cntP 45519 (45647 - 45519) = 12 := by decide +kernel
  have count_block_580 : Nat.count Nat.Prime 45647 = 4730 :=
    count_step 45519 45647 4718 12 (by decide) (by decide) count_block_579 delta_block_580
  have delta_block_581 : cntP 45647 (45775 - 45647) = 12 := by decide +kernel
  have count_block_581 : Nat.count Nat.Prime 45775 = 4742 :=
    count_step 45647 45775 4730 12 (by decide) (by decide) count_block_580 delta_block_581
  have delta_block_582 : cntP 45775 (45903 - 45775) = 12 := by decide +kernel
  have count_block_582 : Nat.count Nat.Prime 45903 = 4754 :=
    count_step 45775 45903 4742 12 (by decide) (by decide) count_block_581 delta_block_582
  have delta_block_583 : cntP 45903 (46031 - 45903) = 9 := by decide +kernel
  have count_block_583 : Nat.count Nat.Prime 46031 = 4763 :=
    count_step 45903 46031 4754 9 (by decide) (by decide) count_block_582 delta_block_583
  have delta_block_584 : cntP 46031 (46159 - 46031) = 12 := by decide +kernel
  have count_block_584 : Nat.count Nat.Prime 46159 = 4775 :=
    count_step 46031 46159 4763 12 (by decide) (by decide) count_block_583 delta_block_584
  have delta_block_585 : cntP 46159 (46287 - 46159) = 12 := by decide +kernel
  have count_block_585 : Nat.count Nat.Prime 46287 = 4787 :=
    count_step 46159 46287 4775 12 (by decide) (by decide) count_block_584 delta_block_585
  have delta_block_586 : cntP 46287 (46415 - 46287) = 10 := by decide +kernel
  have count_block_586 : Nat.count Nat.Prime 46415 = 4797 :=
    count_step 46287 46415 4787 10 (by decide) (by decide) count_block_585 delta_block_586
  have delta_block_587 : cntP 46415 (46543 - 46415) = 12 := by decide +kernel
  have count_block_587 : Nat.count Nat.Prime 46543 = 4809 :=
    count_step 46415 46543 4797 12 (by decide) (by decide) count_block_586 delta_block_587
  have delta_block_588 : cntP 46543 (46671 - 46543) = 13 := by decide +kernel
  have count_block_588 : Nat.count Nat.Prime 46671 = 4822 :=
    count_step 46543 46671 4809 13 (by decide) (by decide) count_block_587 delta_block_588
  have delta_block_589 : cntP 46671 (46799 - 46671) = 12 := by decide +kernel
  have count_block_589 : Nat.count Nat.Prime 46799 = 4834 :=
    count_step 46671 46799 4822 12 (by decide) (by decide) count_block_588 delta_block_589
  have delta_block_590 : cntP 46799 (46927 - 46799) = 13 := by decide +kernel
  have count_block_590 : Nat.count Nat.Prime 46927 = 4847 :=
    count_step 46799 46927 4834 13 (by decide) (by decide) count_block_589 delta_block_590
  have delta_block_591 : cntP 46927 (47055 - 46927) = 7 := by decide +kernel
  have count_block_591 : Nat.count Nat.Prime 47055 = 4854 :=
    count_step 46927 47055 4847 7 (by decide) (by decide) count_block_590 delta_block_591
  have delta_block_592 : cntP 47055 (47129 - 47055) = 7 := by decide +kernel
  have count_4862 : Nat.count Nat.Prime 47129 = 4861 :=
    count_step 47055 47129 4854 7 (by decide) (by decide) count_block_591 delta_block_592
  have delta_block_593 : cntP 47129 (47257 - 47129) = 11 := by decide +kernel
  have count_block_593 : Nat.count Nat.Prime 47257 = 4872 :=
    count_step 47129 47257 4861 11 (by decide) (by decide) count_4862 delta_block_593
  have delta_block_594 : cntP 47257 (47385 - 47257) = 13 := by decide +kernel
  have count_block_594 : Nat.count Nat.Prime 47385 = 4885 :=
    count_step 47257 47385 4872 13 (by decide) (by decide) count_block_593 delta_block_594
  have delta_block_595 : cntP 47385 (47513 - 47385) = 12 := by decide +kernel
  have count_block_595 : Nat.count Nat.Prime 47513 = 4897 :=
    count_step 47385 47513 4885 12 (by decide) (by decide) count_block_594 delta_block_595
  have delta_block_596 : cntP 47513 (47641 - 47513) = 14 := by decide +kernel
  have count_block_596 : Nat.count Nat.Prime 47641 = 4911 :=
    count_step 47513 47641 4897 14 (by decide) (by decide) count_block_595 delta_block_596
  have delta_block_597 : cntP 47641 (47769 - 47641) = 12 := by decide +kernel
  have count_block_597 : Nat.count Nat.Prime 47769 = 4923 :=
    count_step 47641 47769 4911 12 (by decide) (by decide) count_block_596 delta_block_597
  have delta_block_598 : cntP 47769 (47897 - 47769) = 12 := by decide +kernel
  have count_block_598 : Nat.count Nat.Prime 47897 = 4935 :=
    count_step 47769 47897 4923 12 (by decide) (by decide) count_block_597 delta_block_598
  have delta_block_599 : cntP 47897 (48025 - 47897) = 13 := by decide +kernel
  have count_block_599 : Nat.count Nat.Prime 48025 = 4948 :=
    count_step 47897 48025 4935 13 (by decide) (by decide) count_block_598 delta_block_599
  have delta_block_600 : cntP 48025 (48153 - 48025) = 9 := by decide +kernel
  have count_block_600 : Nat.count Nat.Prime 48153 = 4957 :=
    count_step 48025 48153 4948 9 (by decide) (by decide) count_block_599 delta_block_600
  have delta_block_601 : cntP 48153 (48281 - 48153) = 11 := by decide +kernel
  have count_block_601 : Nat.count Nat.Prime 48281 = 4968 :=
    count_step 48153 48281 4957 11 (by decide) (by decide) count_block_600 delta_block_601
  have delta_block_602 : cntP 48281 (48409 - 48281) = 11 := by decide +kernel
  have count_block_602 : Nat.count Nat.Prime 48409 = 4979 :=
    count_step 48281 48409 4968 11 (by decide) (by decide) count_block_601 delta_block_602
  have delta_block_603 : cntP 48409 (48537 - 48409) = 14 := by decide +kernel
  have count_block_603 : Nat.count Nat.Prime 48537 = 4993 :=
    count_step 48409 48537 4979 14 (by decide) (by decide) count_block_602 delta_block_603
  have delta_block_604 : cntP 48537 (48611 - 48537) = 6 := by decide +kernel
  have count_5000 : Nat.count Nat.Prime 48611 = 4999 :=
    count_step 48537 48611 4993 6 (by decide) (by decide) count_block_603 delta_block_604
  have delta_block_605 : cntP 48611 (48739 - 48611) = 11 := by decide +kernel
  have count_block_605 : Nat.count Nat.Prime 48739 = 5010 :=
    count_step 48611 48739 4999 11 (by decide) (by decide) count_5000 delta_block_605
  have delta_block_606 : cntP 48739 (48857 - 48739) = 13 := by decide +kernel
  have count_5024 : Nat.count Nat.Prime 48857 = 5023 :=
    count_step 48739 48857 5010 13 (by decide) (by decide) count_block_605 delta_block_606
  exact ⟨⟨⟨⟨⟨⟨⟨⟨count_1, count_3⟩, ⟨count_4, count_5⟩⟩, ⟨⟨count_6, count_7⟩, ⟨count_8, ⟨count_9, count_10⟩⟩⟩⟩, ⟨⟨⟨count_11, count_12⟩, ⟨count_13, ⟨count_14, count_15⟩⟩⟩, ⟨⟨count_16, count_17⟩, ⟨count_18, ⟨count_19, count_20⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_21, count_22⟩, ⟨count_23, count_24⟩⟩, ⟨⟨count_25, count_26⟩, ⟨count_27, ⟨count_28, count_29⟩⟩⟩⟩, ⟨⟨⟨count_30, count_31⟩, ⟨count_32, ⟨count_33, count_34⟩⟩⟩, ⟨⟨count_35, count_36⟩, ⟨count_37, ⟨count_38, count_39⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨count_40, count_41⟩, ⟨count_42, count_43⟩⟩, ⟨⟨count_44, count_45⟩, ⟨count_46, ⟨count_47, count_48⟩⟩⟩⟩, ⟨⟨⟨count_49, count_50⟩, ⟨count_51, ⟨count_52, count_53⟩⟩⟩, ⟨⟨count_54, count_55⟩, ⟨count_56, ⟨count_57, count_58⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_59, count_60⟩, ⟨count_61, count_62⟩⟩, ⟨⟨count_63, count_64⟩, ⟨count_65, ⟨count_66, count_67⟩⟩⟩⟩, ⟨⟨⟨count_68, count_69⟩, ⟨count_70, ⟨count_71, count_72⟩⟩⟩, ⟨⟨count_73, count_74⟩, ⟨count_75, ⟨count_76, count_77⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨count_78, count_79⟩, ⟨count_80, count_81⟩⟩, ⟨⟨count_82, count_83⟩, ⟨count_84, ⟨count_85, count_86⟩⟩⟩⟩, ⟨⟨⟨count_87, count_88⟩, ⟨count_89, ⟨count_90, count_91⟩⟩⟩, ⟨⟨count_92, count_93⟩, ⟨count_94, ⟨count_95, count_96⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_97, count_98⟩, ⟨count_99, count_100⟩⟩, ⟨⟨count_101, count_102⟩, ⟨count_103, ⟨count_104, count_105⟩⟩⟩⟩, ⟨⟨⟨count_106, count_107⟩, ⟨count_108, ⟨count_109, count_110⟩⟩⟩, ⟨⟨count_111, count_112⟩, ⟨count_113, ⟨count_114, count_115⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨count_116, count_117⟩, ⟨count_118, count_119⟩⟩, ⟨⟨count_120, count_121⟩, ⟨count_122, ⟨count_123, count_124⟩⟩⟩⟩, ⟨⟨⟨count_126, count_127⟩, ⟨count_128, ⟨count_129, count_131⟩⟩⟩, ⟨⟨count_132, count_133⟩, ⟨count_134, ⟨count_135, count_136⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_141, count_143⟩, ⟨count_144, count_145⟩⟩, ⟨⟨count_147, count_148⟩, ⟨count_149, ⟨count_150, count_151⟩⟩⟩⟩, ⟨⟨⟨count_152, count_153⟩, ⟨count_155, ⟨count_156, count_158⟩⟩⟩, ⟨⟨count_159, count_160⟩, ⟨count_161, ⟨count_162, count_163⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨count_166, count_167⟩, ⟨count_170, count_171⟩⟩, ⟨⟨count_176, count_180⟩, ⟨count_188, ⟨count_189, count_190⟩⟩⟩⟩, ⟨⟨⟨count_191, count_192⟩, ⟨count_193, ⟨count_198, count_200⟩⟩⟩, ⟨⟨count_203, count_204⟩, ⟨count_212, ⟨count_227, count_228⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_241, count_260⟩, ⟨count_270, count_282⟩⟩, ⟨⟨count_285, count_312⟩, ⟨count_350, ⟨count_384, count_410⟩⟩⟩⟩, ⟨⟨⟨count_420, count_434⟩, ⟨count_450, ⟨count_458, count_462⟩⟩⟩, ⟨⟨count_492, count_504⟩, ⟨count_510, ⟨count_522, count_564⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨count_572, count_588⟩, ⟨count_594, count_600⟩⟩, ⟨⟨count_618, count_720⟩, ⟨count_740, ⟨count_744, count_762⟩⟩⟩⟩, ⟨⟨⟨count_774, count_828⟩, ⟨count_858, ⟨count_884, count_972⟩⟩⟩, ⟨⟨count_978, count_984⟩, ⟨count_1050, ⟨count_1064, count_1110⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_1152, count_1154⟩, ⟨count_1182, count_1238⟩⟩, ⟨⟨count_1278, count_1284⟩, ⟨count_1302, ⟨count_1308, count_1374⟩⟩⟩⟩, ⟨⟨⟨count_1410, count_1440⟩, ⟨count_1550, ⟨count_1560, count_1638⟩⟩⟩, ⟨⟨count_1694, count_1698⟩, ⟨count_1778, ⟨count_1824, count_1848⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨count_1872, count_1874⟩, ⟨count_1914, count_1998⟩⟩, ⟨⟨count_2004, count_2012⟩, ⟨count_2030, ⟨count_2070, count_2090⟩⟩⟩⟩, ⟨⟨⟨count_2112, count_2162⟩, ⟨count_2252, ⟨count_2342, count_2348⟩⟩⟩, ⟨⟨count_2358, count_2372⟩, ⟨count_2412, ⟨count_2468, count_2474⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_2550, count_2552⟩, ⟨count_2580, count_2592⟩⟩, ⟨⟨count_2622, count_2700⟩, ⟨count_2732, ⟨count_2754, count_2778⟩⟩⟩⟩, ⟨⟨⟨count_2862, count_2940⟩, ⟨count_2954, ⟨count_2958, count_2970⟩⟩⟩, ⟨⟨count_3000, count_3042⟩, ⟨count_3084, ⟨count_3120, count_3192⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨count_3210, count_3222⟩, ⟨count_3230, count_3258⟩⟩, ⟨⟨count_3320, count_3360⟩, ⟨count_3462, ⟨count_3500, count_3518⟩⟩⟩⟩, ⟨⟨⟨count_3530, count_3540⟩, ⟨count_3594, ⟨count_3710, count_3720⟩⟩⟩, ⟨⟨count_3762, count_3804⟩, ⟨count_3848, ⟨count_3852, count_3918⟩⟩⟩⟩⟩, ⟨⟨⟨⟨count_3920, count_3924⟩, ⟨count_4002, ⟨count_4080, count_4112⟩⟩⟩, ⟨⟨count_4158, count_4218⟩, ⟨count_4220, ⟨count_4262, count_4290⟩⟩⟩⟩, ⟨⟨⟨count_4338, count_4350⟩, ⟨count_4364, ⟨count_4424, count_4448⟩⟩⟩, ⟨⟨count_4518, count_4638⟩, ⟨count_4862, ⟨count_5000, count_5024⟩⟩⟩⟩⟩⟩⟩⟩⟩

lemma count_1 : Nat.count Nat.Prime 2 = 0 := count_all.1.1.1.1.1.1.1.1

lemma count_3 : Nat.count Nat.Prime 5 = 2 := count_all.1.1.1.1.1.1.1.2

lemma count_4 : Nat.count Nat.Prime 7 = 3 := count_all.1.1.1.1.1.1.2.1

lemma count_5 : Nat.count Nat.Prime 11 = 4 := count_all.1.1.1.1.1.1.2.2

lemma count_6 : Nat.count Nat.Prime 13 = 5 := count_all.1.1.1.1.1.2.1.1

lemma count_7 : Nat.count Nat.Prime 17 = 6 := count_all.1.1.1.1.1.2.1.2

lemma count_8 : Nat.count Nat.Prime 19 = 7 := count_all.1.1.1.1.1.2.2.1

lemma count_9 : Nat.count Nat.Prime 23 = 8 := count_all.1.1.1.1.1.2.2.2.1

lemma count_10 : Nat.count Nat.Prime 29 = 9 := count_all.1.1.1.1.1.2.2.2.2

lemma count_11 : Nat.count Nat.Prime 31 = 10 := count_all.1.1.1.1.2.1.1.1

lemma count_12 : Nat.count Nat.Prime 37 = 11 := count_all.1.1.1.1.2.1.1.2

lemma count_13 : Nat.count Nat.Prime 41 = 12 := count_all.1.1.1.1.2.1.2.1

lemma count_14 : Nat.count Nat.Prime 43 = 13 := count_all.1.1.1.1.2.1.2.2.1

lemma count_15 : Nat.count Nat.Prime 47 = 14 := count_all.1.1.1.1.2.1.2.2.2

lemma count_16 : Nat.count Nat.Prime 53 = 15 := count_all.1.1.1.1.2.2.1.1

lemma count_17 : Nat.count Nat.Prime 59 = 16 := count_all.1.1.1.1.2.2.1.2

lemma count_18 : Nat.count Nat.Prime 61 = 17 := count_all.1.1.1.1.2.2.2.1

lemma count_19 : Nat.count Nat.Prime 67 = 18 := count_all.1.1.1.1.2.2.2.2.1

lemma count_20 : Nat.count Nat.Prime 71 = 19 := count_all.1.1.1.1.2.2.2.2.2

lemma count_21 : Nat.count Nat.Prime 73 = 20 := count_all.1.1.1.2.1.1.1.1

lemma count_22 : Nat.count Nat.Prime 79 = 21 := count_all.1.1.1.2.1.1.1.2

lemma count_23 : Nat.count Nat.Prime 83 = 22 := count_all.1.1.1.2.1.1.2.1

lemma count_24 : Nat.count Nat.Prime 89 = 23 := count_all.1.1.1.2.1.1.2.2

lemma count_25 : Nat.count Nat.Prime 97 = 24 := count_all.1.1.1.2.1.2.1.1

lemma count_26 : Nat.count Nat.Prime 101 = 25 := count_all.1.1.1.2.1.2.1.2

lemma count_27 : Nat.count Nat.Prime 103 = 26 := count_all.1.1.1.2.1.2.2.1

lemma count_28 : Nat.count Nat.Prime 107 = 27 := count_all.1.1.1.2.1.2.2.2.1

lemma count_29 : Nat.count Nat.Prime 109 = 28 := count_all.1.1.1.2.1.2.2.2.2

lemma count_30 : Nat.count Nat.Prime 113 = 29 := count_all.1.1.1.2.2.1.1.1

lemma count_31 : Nat.count Nat.Prime 127 = 30 := count_all.1.1.1.2.2.1.1.2

lemma count_32 : Nat.count Nat.Prime 131 = 31 := count_all.1.1.1.2.2.1.2.1

lemma count_33 : Nat.count Nat.Prime 137 = 32 := count_all.1.1.1.2.2.1.2.2.1

lemma count_34 : Nat.count Nat.Prime 139 = 33 := count_all.1.1.1.2.2.1.2.2.2

lemma count_35 : Nat.count Nat.Prime 149 = 34 := count_all.1.1.1.2.2.2.1.1

lemma count_36 : Nat.count Nat.Prime 151 = 35 := count_all.1.1.1.2.2.2.1.2

lemma count_37 : Nat.count Nat.Prime 157 = 36 := count_all.1.1.1.2.2.2.2.1

lemma count_38 : Nat.count Nat.Prime 163 = 37 := count_all.1.1.1.2.2.2.2.2.1

lemma count_39 : Nat.count Nat.Prime 167 = 38 := count_all.1.1.1.2.2.2.2.2.2

lemma count_40 : Nat.count Nat.Prime 173 = 39 := count_all.1.1.2.1.1.1.1.1

lemma count_41 : Nat.count Nat.Prime 179 = 40 := count_all.1.1.2.1.1.1.1.2

lemma count_42 : Nat.count Nat.Prime 181 = 41 := count_all.1.1.2.1.1.1.2.1

lemma count_43 : Nat.count Nat.Prime 191 = 42 := count_all.1.1.2.1.1.1.2.2

lemma count_44 : Nat.count Nat.Prime 193 = 43 := count_all.1.1.2.1.1.2.1.1

lemma count_45 : Nat.count Nat.Prime 197 = 44 := count_all.1.1.2.1.1.2.1.2

lemma count_46 : Nat.count Nat.Prime 199 = 45 := count_all.1.1.2.1.1.2.2.1

lemma count_47 : Nat.count Nat.Prime 211 = 46 := count_all.1.1.2.1.1.2.2.2.1

lemma count_48 : Nat.count Nat.Prime 223 = 47 := count_all.1.1.2.1.1.2.2.2.2

lemma count_49 : Nat.count Nat.Prime 227 = 48 := count_all.1.1.2.1.2.1.1.1

lemma count_50 : Nat.count Nat.Prime 229 = 49 := count_all.1.1.2.1.2.1.1.2

lemma count_51 : Nat.count Nat.Prime 233 = 50 := count_all.1.1.2.1.2.1.2.1

lemma count_52 : Nat.count Nat.Prime 239 = 51 := count_all.1.1.2.1.2.1.2.2.1

lemma count_53 : Nat.count Nat.Prime 241 = 52 := count_all.1.1.2.1.2.1.2.2.2

lemma count_54 : Nat.count Nat.Prime 251 = 53 := count_all.1.1.2.1.2.2.1.1

lemma count_55 : Nat.count Nat.Prime 257 = 54 := count_all.1.1.2.1.2.2.1.2

lemma count_56 : Nat.count Nat.Prime 263 = 55 := count_all.1.1.2.1.2.2.2.1

lemma count_57 : Nat.count Nat.Prime 269 = 56 := count_all.1.1.2.1.2.2.2.2.1

lemma count_58 : Nat.count Nat.Prime 271 = 57 := count_all.1.1.2.1.2.2.2.2.2

lemma count_59 : Nat.count Nat.Prime 277 = 58 := count_all.1.1.2.2.1.1.1.1

lemma count_60 : Nat.count Nat.Prime 281 = 59 := count_all.1.1.2.2.1.1.1.2

lemma count_61 : Nat.count Nat.Prime 283 = 60 := count_all.1.1.2.2.1.1.2.1

lemma count_62 : Nat.count Nat.Prime 293 = 61 := count_all.1.1.2.2.1.1.2.2

lemma count_63 : Nat.count Nat.Prime 307 = 62 := count_all.1.1.2.2.1.2.1.1

lemma count_64 : Nat.count Nat.Prime 311 = 63 := count_all.1.1.2.2.1.2.1.2

lemma count_65 : Nat.count Nat.Prime 313 = 64 := count_all.1.1.2.2.1.2.2.1

lemma count_66 : Nat.count Nat.Prime 317 = 65 := count_all.1.1.2.2.1.2.2.2.1

lemma count_67 : Nat.count Nat.Prime 331 = 66 := count_all.1.1.2.2.1.2.2.2.2

lemma count_68 : Nat.count Nat.Prime 337 = 67 := count_all.1.1.2.2.2.1.1.1

lemma count_69 : Nat.count Nat.Prime 347 = 68 := count_all.1.1.2.2.2.1.1.2

lemma count_70 : Nat.count Nat.Prime 349 = 69 := count_all.1.1.2.2.2.1.2.1

lemma count_71 : Nat.count Nat.Prime 353 = 70 := count_all.1.1.2.2.2.1.2.2.1

lemma count_72 : Nat.count Nat.Prime 359 = 71 := count_all.1.1.2.2.2.1.2.2.2

lemma count_73 : Nat.count Nat.Prime 367 = 72 := count_all.1.1.2.2.2.2.1.1

lemma count_74 : Nat.count Nat.Prime 373 = 73 := count_all.1.1.2.2.2.2.1.2

lemma count_75 : Nat.count Nat.Prime 379 = 74 := count_all.1.1.2.2.2.2.2.1

lemma count_76 : Nat.count Nat.Prime 383 = 75 := count_all.1.1.2.2.2.2.2.2.1

lemma count_77 : Nat.count Nat.Prime 389 = 76 := count_all.1.1.2.2.2.2.2.2.2

lemma count_78 : Nat.count Nat.Prime 397 = 77 := count_all.1.2.1.1.1.1.1.1

lemma count_79 : Nat.count Nat.Prime 401 = 78 := count_all.1.2.1.1.1.1.1.2

lemma count_80 : Nat.count Nat.Prime 409 = 79 := count_all.1.2.1.1.1.1.2.1

lemma count_81 : Nat.count Nat.Prime 419 = 80 := count_all.1.2.1.1.1.1.2.2

lemma count_82 : Nat.count Nat.Prime 421 = 81 := count_all.1.2.1.1.1.2.1.1

lemma count_83 : Nat.count Nat.Prime 431 = 82 := count_all.1.2.1.1.1.2.1.2

lemma count_84 : Nat.count Nat.Prime 433 = 83 := count_all.1.2.1.1.1.2.2.1

lemma count_85 : Nat.count Nat.Prime 439 = 84 := count_all.1.2.1.1.1.2.2.2.1

lemma count_86 : Nat.count Nat.Prime 443 = 85 := count_all.1.2.1.1.1.2.2.2.2

lemma count_87 : Nat.count Nat.Prime 449 = 86 := count_all.1.2.1.1.2.1.1.1

lemma count_88 : Nat.count Nat.Prime 457 = 87 := count_all.1.2.1.1.2.1.1.2

lemma count_89 : Nat.count Nat.Prime 461 = 88 := count_all.1.2.1.1.2.1.2.1

lemma count_90 : Nat.count Nat.Prime 463 = 89 := count_all.1.2.1.1.2.1.2.2.1

lemma count_91 : Nat.count Nat.Prime 467 = 90 := count_all.1.2.1.1.2.1.2.2.2

lemma count_92 : Nat.count Nat.Prime 479 = 91 := count_all.1.2.1.1.2.2.1.1

lemma count_93 : Nat.count Nat.Prime 487 = 92 := count_all.1.2.1.1.2.2.1.2

lemma count_94 : Nat.count Nat.Prime 491 = 93 := count_all.1.2.1.1.2.2.2.1

lemma count_95 : Nat.count Nat.Prime 499 = 94 := count_all.1.2.1.1.2.2.2.2.1

lemma count_96 : Nat.count Nat.Prime 503 = 95 := count_all.1.2.1.1.2.2.2.2.2

lemma count_97 : Nat.count Nat.Prime 509 = 96 := count_all.1.2.1.2.1.1.1.1

lemma count_98 : Nat.count Nat.Prime 521 = 97 := count_all.1.2.1.2.1.1.1.2

lemma count_99 : Nat.count Nat.Prime 523 = 98 := count_all.1.2.1.2.1.1.2.1

lemma count_100 : Nat.count Nat.Prime 541 = 99 := count_all.1.2.1.2.1.1.2.2

lemma count_101 : Nat.count Nat.Prime 547 = 100 := count_all.1.2.1.2.1.2.1.1

lemma count_102 : Nat.count Nat.Prime 557 = 101 := count_all.1.2.1.2.1.2.1.2

lemma count_103 : Nat.count Nat.Prime 563 = 102 := count_all.1.2.1.2.1.2.2.1

lemma count_104 : Nat.count Nat.Prime 569 = 103 := count_all.1.2.1.2.1.2.2.2.1

lemma count_105 : Nat.count Nat.Prime 571 = 104 := count_all.1.2.1.2.1.2.2.2.2

lemma count_106 : Nat.count Nat.Prime 577 = 105 := count_all.1.2.1.2.2.1.1.1

lemma count_107 : Nat.count Nat.Prime 587 = 106 := count_all.1.2.1.2.2.1.1.2

lemma count_108 : Nat.count Nat.Prime 593 = 107 := count_all.1.2.1.2.2.1.2.1

lemma count_109 : Nat.count Nat.Prime 599 = 108 := count_all.1.2.1.2.2.1.2.2.1

lemma count_110 : Nat.count Nat.Prime 601 = 109 := count_all.1.2.1.2.2.1.2.2.2

lemma count_111 : Nat.count Nat.Prime 607 = 110 := count_all.1.2.1.2.2.2.1.1

lemma count_112 : Nat.count Nat.Prime 613 = 111 := count_all.1.2.1.2.2.2.1.2

lemma count_113 : Nat.count Nat.Prime 617 = 112 := count_all.1.2.1.2.2.2.2.1

lemma count_114 : Nat.count Nat.Prime 619 = 113 := count_all.1.2.1.2.2.2.2.2.1

lemma count_115 : Nat.count Nat.Prime 631 = 114 := count_all.1.2.1.2.2.2.2.2.2

lemma count_116 : Nat.count Nat.Prime 641 = 115 := count_all.1.2.2.1.1.1.1.1

lemma count_117 : Nat.count Nat.Prime 643 = 116 := count_all.1.2.2.1.1.1.1.2

lemma count_118 : Nat.count Nat.Prime 647 = 117 := count_all.1.2.2.1.1.1.2.1

lemma count_119 : Nat.count Nat.Prime 653 = 118 := count_all.1.2.2.1.1.1.2.2

lemma count_120 : Nat.count Nat.Prime 659 = 119 := count_all.1.2.2.1.1.2.1.1

lemma count_121 : Nat.count Nat.Prime 661 = 120 := count_all.1.2.2.1.1.2.1.2

lemma count_122 : Nat.count Nat.Prime 673 = 121 := count_all.1.2.2.1.1.2.2.1

lemma count_123 : Nat.count Nat.Prime 677 = 122 := count_all.1.2.2.1.1.2.2.2.1

lemma count_124 : Nat.count Nat.Prime 683 = 123 := count_all.1.2.2.1.1.2.2.2.2

lemma count_126 : Nat.count Nat.Prime 701 = 125 := count_all.1.2.2.1.2.1.1.1

lemma count_127 : Nat.count Nat.Prime 709 = 126 := count_all.1.2.2.1.2.1.1.2

lemma count_128 : Nat.count Nat.Prime 719 = 127 := count_all.1.2.2.1.2.1.2.1

lemma count_129 : Nat.count Nat.Prime 727 = 128 := count_all.1.2.2.1.2.1.2.2.1

lemma count_131 : Nat.count Nat.Prime 739 = 130 := count_all.1.2.2.1.2.1.2.2.2

lemma count_132 : Nat.count Nat.Prime 743 = 131 := count_all.1.2.2.1.2.2.1.1

lemma count_133 : Nat.count Nat.Prime 751 = 132 := count_all.1.2.2.1.2.2.1.2

lemma count_134 : Nat.count Nat.Prime 757 = 133 := count_all.1.2.2.1.2.2.2.1

lemma count_135 : Nat.count Nat.Prime 761 = 134 := count_all.1.2.2.1.2.2.2.2.1

lemma count_136 : Nat.count Nat.Prime 769 = 135 := count_all.1.2.2.1.2.2.2.2.2

lemma count_141 : Nat.count Nat.Prime 811 = 140 := count_all.1.2.2.2.1.1.1.1

lemma count_143 : Nat.count Nat.Prime 823 = 142 := count_all.1.2.2.2.1.1.1.2

lemma count_144 : Nat.count Nat.Prime 827 = 143 := count_all.1.2.2.2.1.1.2.1

lemma count_145 : Nat.count Nat.Prime 829 = 144 := count_all.1.2.2.2.1.1.2.2

lemma count_147 : Nat.count Nat.Prime 853 = 146 := count_all.1.2.2.2.1.2.1.1

lemma count_148 : Nat.count Nat.Prime 857 = 147 := count_all.1.2.2.2.1.2.1.2

lemma count_149 : Nat.count Nat.Prime 859 = 148 := count_all.1.2.2.2.1.2.2.1

lemma count_150 : Nat.count Nat.Prime 863 = 149 := count_all.1.2.2.2.1.2.2.2.1

lemma count_151 : Nat.count Nat.Prime 877 = 150 := count_all.1.2.2.2.1.2.2.2.2

lemma count_152 : Nat.count Nat.Prime 881 = 151 := count_all.1.2.2.2.2.1.1.1

lemma count_153 : Nat.count Nat.Prime 883 = 152 := count_all.1.2.2.2.2.1.1.2

lemma count_155 : Nat.count Nat.Prime 907 = 154 := count_all.1.2.2.2.2.1.2.1

lemma count_156 : Nat.count Nat.Prime 911 = 155 := count_all.1.2.2.2.2.1.2.2.1

lemma count_158 : Nat.count Nat.Prime 929 = 157 := count_all.1.2.2.2.2.1.2.2.2

lemma count_159 : Nat.count Nat.Prime 937 = 158 := count_all.1.2.2.2.2.2.1.1

lemma count_160 : Nat.count Nat.Prime 941 = 159 := count_all.1.2.2.2.2.2.1.2

lemma count_161 : Nat.count Nat.Prime 947 = 160 := count_all.1.2.2.2.2.2.2.1

lemma count_162 : Nat.count Nat.Prime 953 = 161 := count_all.1.2.2.2.2.2.2.2.1

lemma count_163 : Nat.count Nat.Prime 967 = 162 := count_all.1.2.2.2.2.2.2.2.2

lemma count_166 : Nat.count Nat.Prime 983 = 165 := count_all.2.1.1.1.1.1.1.1

lemma count_167 : Nat.count Nat.Prime 991 = 166 := count_all.2.1.1.1.1.1.1.2

lemma count_170 : Nat.count Nat.Prime 1013 = 169 := count_all.2.1.1.1.1.1.2.1

lemma count_171 : Nat.count Nat.Prime 1019 = 170 := count_all.2.1.1.1.1.1.2.2

lemma count_176 : Nat.count Nat.Prime 1049 = 175 := count_all.2.1.1.1.1.2.1.1

lemma count_180 : Nat.count Nat.Prime 1069 = 179 := count_all.2.1.1.1.1.2.1.2

lemma count_188 : Nat.count Nat.Prime 1123 = 187 := count_all.2.1.1.1.1.2.2.1

lemma count_189 : Nat.count Nat.Prime 1129 = 188 := count_all.2.1.1.1.1.2.2.2.1

lemma count_190 : Nat.count Nat.Prime 1151 = 189 := count_all.2.1.1.1.1.2.2.2.2

lemma count_191 : Nat.count Nat.Prime 1153 = 190 := count_all.2.1.1.1.2.1.1.1

lemma count_192 : Nat.count Nat.Prime 1163 = 191 := count_all.2.1.1.1.2.1.1.2

lemma count_193 : Nat.count Nat.Prime 1171 = 192 := count_all.2.1.1.1.2.1.2.1

lemma count_198 : Nat.count Nat.Prime 1213 = 197 := count_all.2.1.1.1.2.1.2.2.1

lemma count_200 : Nat.count Nat.Prime 1223 = 199 := count_all.2.1.1.1.2.1.2.2.2

lemma count_203 : Nat.count Nat.Prime 1237 = 202 := count_all.2.1.1.1.2.2.1.1

lemma count_204 : Nat.count Nat.Prime 1249 = 203 := count_all.2.1.1.1.2.2.1.2

lemma count_212 : Nat.count Nat.Prime 1301 = 211 := count_all.2.1.1.1.2.2.2.1

lemma count_227 : Nat.count Nat.Prime 1433 = 226 := count_all.2.1.1.1.2.2.2.2.1

lemma count_228 : Nat.count Nat.Prime 1439 = 227 := count_all.2.1.1.1.2.2.2.2.2

lemma count_241 : Nat.count Nat.Prime 1523 = 240 := count_all.2.1.1.2.1.1.1.1

lemma count_260 : Nat.count Nat.Prime 1657 = 259 := count_all.2.1.1.2.1.1.1.2

lemma count_270 : Nat.count Nat.Prime 1733 = 269 := count_all.2.1.1.2.1.1.2.1

lemma count_282 : Nat.count Nat.Prime 1831 = 281 := count_all.2.1.1.2.1.1.2.2

lemma count_285 : Nat.count Nat.Prime 1867 = 284 := count_all.2.1.1.2.1.2.1.1

lemma count_312 : Nat.count Nat.Prime 2069 = 311 := count_all.2.1.1.2.1.2.1.2

lemma count_350 : Nat.count Nat.Prime 2357 = 349 := count_all.2.1.1.2.1.2.2.1

lemma count_384 : Nat.count Nat.Prime 2657 = 383 := count_all.2.1.1.2.1.2.2.2.1

lemma count_410 : Nat.count Nat.Prime 2819 = 409 := count_all.2.1.1.2.1.2.2.2.2

lemma count_420 : Nat.count Nat.Prime 2903 = 419 := count_all.2.1.1.2.2.1.1.1

lemma count_434 : Nat.count Nat.Prime 3023 = 433 := count_all.2.1.1.2.2.1.1.2

lemma count_450 : Nat.count Nat.Prime 3181 = 449 := count_all.2.1.1.2.2.1.2.1

lemma count_458 : Nat.count Nat.Prime 3251 = 457 := count_all.2.1.1.2.2.1.2.2.1

lemma count_462 : Nat.count Nat.Prime 3271 = 461 := count_all.2.1.1.2.2.1.2.2.2

lemma count_492 : Nat.count Nat.Prime 3527 = 491 := count_all.2.1.1.2.2.2.1.1

lemma count_504 : Nat.count Nat.Prime 3607 = 503 := count_all.2.1.1.2.2.2.1.2

lemma count_510 : Nat.count Nat.Prime 3643 = 509 := count_all.2.1.1.2.2.2.2.1

lemma count_522 : Nat.count Nat.Prime 3739 = 521 := count_all.2.1.1.2.2.2.2.2.1

lemma count_564 : Nat.count Nat.Prime 4093 = 563 := count_all.2.1.1.2.2.2.2.2.2

lemma count_572 : Nat.count Nat.Prime 4157 = 571 := count_all.2.1.2.1.1.1.1.1

lemma count_588 : Nat.count Nat.Prime 4283 = 587 := count_all.2.1.2.1.1.1.1.2

lemma count_594 : Nat.count Nat.Prime 4349 = 593 := count_all.2.1.2.1.1.1.2.1

lemma count_600 : Nat.count Nat.Prime 4409 = 599 := count_all.2.1.2.1.1.1.2.2

lemma count_618 : Nat.count Nat.Prime 4561 = 617 := count_all.2.1.2.1.1.2.1.1

lemma count_720 : Nat.count Nat.Prime 5443 = 719 := count_all.2.1.2.1.1.2.1.2

lemma count_740 : Nat.count Nat.Prime 5639 = 739 := count_all.2.1.2.1.1.2.2.1

lemma count_744 : Nat.count Nat.Prime 5653 = 743 := count_all.2.1.2.1.1.2.2.2.1

lemma count_762 : Nat.count Nat.Prime 5807 = 761 := count_all.2.1.2.1.1.2.2.2.2

lemma count_774 : Nat.count Nat.Prime 5879 = 773 := count_all.2.1.2.1.2.1.1.1

lemma count_828 : Nat.count Nat.Prime 6359 = 827 := count_all.2.1.2.1.2.1.1.2

lemma count_858 : Nat.count Nat.Prime 6659 = 857 := count_all.2.1.2.1.2.1.2.1

lemma count_884 : Nat.count Nat.Prime 6869 = 883 := count_all.2.1.2.1.2.1.2.2.1

lemma count_972 : Nat.count Nat.Prime 7669 = 971 := count_all.2.1.2.1.2.1.2.2.2

lemma count_978 : Nat.count Nat.Prime 7703 = 977 := count_all.2.1.2.1.2.2.1.1

lemma count_984 : Nat.count Nat.Prime 7757 = 983 := count_all.2.1.2.1.2.2.1.2

lemma count_1050 : Nat.count Nat.Prime 8387 = 1049 := count_all.2.1.2.1.2.2.2.1

lemma count_1064 : Nat.count Nat.Prime 8537 = 1063 := count_all.2.1.2.1.2.2.2.2.1

lemma count_1110 : Nat.count Nat.Prime 8929 = 1109 := count_all.2.1.2.1.2.2.2.2.2

lemma count_1152 : Nat.count Nat.Prime 9311 = 1151 := count_all.2.1.2.2.1.1.1.1

lemma count_1154 : Nat.count Nat.Prime 9323 = 1153 := count_all.2.1.2.2.1.1.1.2

lemma count_1182 : Nat.count Nat.Prime 9547 = 1181 := count_all.2.1.2.2.1.1.2.1

lemma count_1238 : Nat.count Nat.Prime 10091 = 1237 := count_all.2.1.2.2.1.1.2.2

lemma count_1278 : Nat.count Nat.Prime 10453 = 1277 := count_all.2.1.2.2.1.2.1.1

lemma count_1284 : Nat.count Nat.Prime 10499 = 1283 := count_all.2.1.2.2.1.2.1.2

lemma count_1302 : Nat.count Nat.Prime 10667 = 1301 := count_all.2.1.2.2.1.2.2.1

lemma count_1308 : Nat.count Nat.Prime 10729 = 1307 := count_all.2.1.2.2.1.2.2.2.1

lemma count_1374 : Nat.count Nat.Prime 11383 = 1373 := count_all.2.1.2.2.1.2.2.2.2

lemma count_1410 : Nat.count Nat.Prime 11777 = 1409 := count_all.2.1.2.2.2.1.1.1

lemma count_1440 : Nat.count Nat.Prime 12011 = 1439 := count_all.2.1.2.2.2.1.1.2

lemma count_1550 : Nat.count Nat.Prime 13007 = 1549 := count_all.2.1.2.2.2.1.2.1

lemma count_1560 : Nat.count Nat.Prime 13109 = 1559 := count_all.2.1.2.2.2.1.2.2.1

lemma count_1638 : Nat.count Nat.Prime 13873 = 1637 := count_all.2.1.2.2.2.1.2.2.2

lemma count_1694 : Nat.count Nat.Prime 14447 = 1693 := count_all.2.1.2.2.2.2.1.1

lemma count_1698 : Nat.count Nat.Prime 14489 = 1697 := count_all.2.1.2.2.2.2.1.2

lemma count_1778 : Nat.count Nat.Prime 15233 = 1777 := count_all.2.1.2.2.2.2.2.1

lemma count_1824 : Nat.count Nat.Prime 15643 = 1823 := count_all.2.1.2.2.2.2.2.2.1

lemma count_1848 : Nat.count Nat.Prime 15859 = 1847 := count_all.2.1.2.2.2.2.2.2.2

lemma count_1872 : Nat.count Nat.Prime 16087 = 1871 := count_all.2.2.1.1.1.1.1.1

lemma count_1874 : Nat.count Nat.Prime 16097 = 1873 := count_all.2.2.1.1.1.1.1.2

lemma count_1914 : Nat.count Nat.Prime 16529 = 1913 := count_all.2.2.1.1.1.1.2.1

lemma count_1998 : Nat.count Nat.Prime 17383 = 1997 := count_all.2.2.1.1.1.1.2.2

lemma count_2004 : Nat.count Nat.Prime 17419 = 2003 := count_all.2.2.1.1.1.2.1.1

lemma count_2012 : Nat.count Nat.Prime 17489 = 2011 := count_all.2.2.1.1.1.2.1.2

lemma count_2030 : Nat.count Nat.Prime 17669 = 2029 := count_all.2.2.1.1.1.2.2.1

lemma count_2070 : Nat.count Nat.Prime 18059 = 2069 := count_all.2.2.1.1.1.2.2.2.1

lemma count_2090 : Nat.count Nat.Prime 18233 = 2089 := count_all.2.2.1.1.1.2.2.2.2

lemma count_2112 : Nat.count Nat.Prime 18439 = 2111 := count_all.2.2.1.1.2.1.1.1

lemma count_2162 : Nat.count Nat.Prime 19031 = 2161 := count_all.2.2.1.1.2.1.1.2

lemma count_2252 : Nat.count Nat.Prime 19919 = 2251 := count_all.2.2.1.1.2.1.2.1

lemma count_2342 : Nat.count Nat.Prime 20789 = 2341 := count_all.2.2.1.1.2.1.2.2.1

lemma count_2348 : Nat.count Nat.Prime 20879 = 2347 := count_all.2.2.1.1.2.1.2.2.2

lemma count_2358 : Nat.count Nat.Prime 20963 = 2357 := count_all.2.2.1.1.2.2.1.1

lemma count_2372 : Nat.count Nat.Prime 21101 = 2371 := count_all.2.2.1.1.2.2.1.2

lemma count_2412 : Nat.count Nat.Prime 21499 = 2411 := count_all.2.2.1.1.2.2.2.1

lemma count_2468 : Nat.count Nat.Prime 22031 = 2467 := count_all.2.2.1.1.2.2.2.2.1

lemma count_2474 : Nat.count Nat.Prime 22073 = 2473 := count_all.2.2.1.1.2.2.2.2.2

lemma count_2550 : Nat.count Nat.Prime 22817 = 2549 := count_all.2.2.1.2.1.1.1.1

lemma count_2552 : Nat.count Nat.Prime 22859 = 2551 := count_all.2.2.1.2.1.1.1.2

lemma count_2580 : Nat.count Nat.Prime 23099 = 2579 := count_all.2.2.1.2.1.1.2.1

lemma count_2592 : Nat.count Nat.Prime 23227 = 2591 := count_all.2.2.1.2.1.1.2.2

lemma count_2622 : Nat.count Nat.Prime 23567 = 2621 := count_all.2.2.1.2.1.2.1.1

lemma count_2700 : Nat.count Nat.Prime 24281 = 2699 := count_all.2.2.1.2.1.2.1.2

lemma count_2732 : Nat.count Nat.Prime 24677 = 2731 := count_all.2.2.1.2.1.2.2.1

lemma count_2754 : Nat.count Nat.Prime 24919 = 2753 := count_all.2.2.1.2.1.2.2.2.1

lemma count_2778 : Nat.count Nat.Prime 25169 = 2777 := count_all.2.2.1.2.1.2.2.2.2

lemma count_2862 : Nat.count Nat.Prime 26017 = 2861 := count_all.2.2.1.2.2.1.1.1

lemma count_2940 : Nat.count Nat.Prime 26801 = 2939 := count_all.2.2.1.2.2.1.1.2

lemma count_2954 : Nat.count Nat.Prime 26927 = 2953 := count_all.2.2.1.2.2.1.2.1

lemma count_2958 : Nat.count Nat.Prime 26959 = 2957 := count_all.2.2.1.2.2.1.2.2.1

lemma count_2970 : Nat.count Nat.Prime 27077 = 2969 := count_all.2.2.1.2.2.1.2.2.2

lemma count_3000 : Nat.count Nat.Prime 27449 = 2999 := count_all.2.2.1.2.2.2.1.1

lemma count_3042 : Nat.count Nat.Prime 27851 = 3041 := count_all.2.2.1.2.2.2.1.2

lemma count_3084 : Nat.count Nat.Prime 28309 = 3083 := count_all.2.2.1.2.2.2.2.1

lemma count_3120 : Nat.count Nat.Prime 28649 = 3119 := count_all.2.2.1.2.2.2.2.2.1

lemma count_3192 : Nat.count Nat.Prime 29387 = 3191 := count_all.2.2.1.2.2.2.2.2.2

lemma count_3210 : Nat.count Nat.Prime 29573 = 3209 := count_all.2.2.2.1.1.1.1.1

lemma count_3222 : Nat.count Nat.Prime 29717 = 3221 := count_all.2.2.2.1.1.1.1.2

lemma count_3230 : Nat.count Nat.Prime 29819 = 3229 := count_all.2.2.2.1.1.1.2.1

lemma count_3258 : Nat.count Nat.Prime 30119 = 3257 := count_all.2.2.2.1.1.1.2.2

lemma count_3320 : Nat.count Nat.Prime 30803 = 3319 := count_all.2.2.2.1.1.2.1.1

lemma count_3360 : Nat.count Nat.Prime 31183 = 3359 := count_all.2.2.2.1.1.2.1.2

lemma count_3462 : Nat.count Nat.Prime 32297 = 3461 := count_all.2.2.2.1.1.2.2.1

lemma count_3500 : Nat.count Nat.Prime 32609 = 3499 := count_all.2.2.2.1.1.2.2.2.1

lemma count_3518 : Nat.count Nat.Prime 32801 = 3517 := count_all.2.2.2.1.1.2.2.2.2

lemma count_3530 : Nat.count Nat.Prime 32939 = 3529 := count_all.2.2.2.1.2.1.1.1

lemma count_3540 : Nat.count Nat.Prime 33023 = 3539 := count_all.2.2.2.1.2.1.1.2

lemma count_3594 : Nat.count Nat.Prime 33577 = 3593 := count_all.2.2.2.1.2.1.2.1

lemma count_3710 : Nat.count Nat.Prime 34739 = 3709 := count_all.2.2.2.1.2.1.2.2.1

lemma count_3720 : Nat.count Nat.Prime 34847 = 3719 := count_all.2.2.2.1.2.1.2.2.2

lemma count_3762 : Nat.count Nat.Prime 35317 = 3761 := count_all.2.2.2.1.2.2.1.1

lemma count_3804 : Nat.count Nat.Prime 35803 = 3803 := count_all.2.2.2.1.2.2.1.2

lemma count_3848 : Nat.count Nat.Prime 36263 = 3847 := count_all.2.2.2.1.2.2.2.1

lemma count_3852 : Nat.count Nat.Prime 36299 = 3851 := count_all.2.2.2.1.2.2.2.2.1

lemma count_3918 : Nat.count Nat.Prime 36931 = 3917 := count_all.2.2.2.1.2.2.2.2.2

lemma count_3920 : Nat.count Nat.Prime 36947 = 3919 := count_all.2.2.2.2.1.1.1.1

lemma count_3924 : Nat.count Nat.Prime 37003 = 3923 := count_all.2.2.2.2.1.1.1.2

lemma count_4002 : Nat.count Nat.Prime 37847 = 4001 := count_all.2.2.2.2.1.1.2.1

lemma count_4080 : Nat.count Nat.Prime 38713 = 4079 := count_all.2.2.2.2.1.1.2.2.1

lemma count_4112 : Nat.count Nat.Prime 39047 = 4111 := count_all.2.2.2.2.1.1.2.2.2

lemma count_4158 : Nat.count Nat.Prime 39511 = 4157 := count_all.2.2.2.2.1.2.1.1

lemma count_4218 : Nat.count Nat.Prime 40153 = 4217 := count_all.2.2.2.2.1.2.1.2

lemma count_4220 : Nat.count Nat.Prime 40169 = 4219 := count_all.2.2.2.2.1.2.2.1

lemma count_4262 : Nat.count Nat.Prime 40697 = 4261 := count_all.2.2.2.2.1.2.2.2.1

lemma count_4290 : Nat.count Nat.Prime 40973 = 4289 := count_all.2.2.2.2.1.2.2.2.2

lemma count_4338 : Nat.count Nat.Prime 41479 = 4337 := count_all.2.2.2.2.2.1.1.1

lemma count_4350 : Nat.count Nat.Prime 41603 = 4349 := count_all.2.2.2.2.2.1.1.2

lemma count_4364 : Nat.count Nat.Prime 41729 = 4363 := count_all.2.2.2.2.2.1.2.1

lemma count_4424 : Nat.count Nat.Prime 42323 = 4423 := count_all.2.2.2.2.2.1.2.2.1

lemma count_4448 : Nat.count Nat.Prime 42509 = 4447 := count_all.2.2.2.2.2.1.2.2.2

lemma count_4518 : Nat.count Nat.Prime 43291 = 4517 := count_all.2.2.2.2.2.2.1.1

lemma count_4638 : Nat.count Nat.Prime 44623 = 4637 := count_all.2.2.2.2.2.2.1.2

lemma count_4862 : Nat.count Nat.Prime 47129 = 4861 := count_all.2.2.2.2.2.2.2.1

lemma count_5000 : Nat.count Nat.Prime 48611 = 4999 := count_all.2.2.2.2.2.2.2.2.1

lemma count_5024 : Nat.count Nat.Prime 48857 = 5023 := count_all.2.2.2.2.2.2.2.2.2

end NthCert

theorem nth_1 : Nat.nth Nat.Prime (1 - 1) = 2 := by
  rw [show 1 - 1 = Nat.count Nat.Prime 2 from NthCert.count_1.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2 (by decide)).mp (by decide +kernel))

theorem nth_3 : Nat.nth Nat.Prime (3 - 1) = 5 := by
  rw [show 3 - 1 = Nat.count Nat.Prime 5 from NthCert.count_3.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5 (by decide)).mp (by decide +kernel))

theorem nth_4 : Nat.nth Nat.Prime (4 - 1) = 7 := by
  rw [show 4 - 1 = Nat.count Nat.Prime 7 from NthCert.count_4.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7 (by decide)).mp (by decide +kernel))

theorem nth_5 : Nat.nth Nat.Prime (5 - 1) = 11 := by
  rw [show 5 - 1 = Nat.count Nat.Prime 11 from NthCert.count_5.symm]
  exact Nat.nth_count ((NthCert.isP_iff 11 (by decide)).mp (by decide +kernel))

theorem nth_6 : Nat.nth Nat.Prime (6 - 1) = 13 := by
  rw [show 6 - 1 = Nat.count Nat.Prime 13 from NthCert.count_6.symm]
  exact Nat.nth_count ((NthCert.isP_iff 13 (by decide)).mp (by decide +kernel))

theorem nth_7 : Nat.nth Nat.Prime (7 - 1) = 17 := by
  rw [show 7 - 1 = Nat.count Nat.Prime 17 from NthCert.count_7.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17 (by decide)).mp (by decide +kernel))

theorem nth_8 : Nat.nth Nat.Prime (8 - 1) = 19 := by
  rw [show 8 - 1 = Nat.count Nat.Prime 19 from NthCert.count_8.symm]
  exact Nat.nth_count ((NthCert.isP_iff 19 (by decide)).mp (by decide +kernel))

theorem nth_9 : Nat.nth Nat.Prime (9 - 1) = 23 := by
  rw [show 9 - 1 = Nat.count Nat.Prime 23 from NthCert.count_9.symm]
  exact Nat.nth_count ((NthCert.isP_iff 23 (by decide)).mp (by decide +kernel))

theorem nth_10 : Nat.nth Nat.Prime (10 - 1) = 29 := by
  rw [show 10 - 1 = Nat.count Nat.Prime 29 from NthCert.count_10.symm]
  exact Nat.nth_count ((NthCert.isP_iff 29 (by decide)).mp (by decide +kernel))

theorem nth_11 : Nat.nth Nat.Prime (11 - 1) = 31 := by
  rw [show 11 - 1 = Nat.count Nat.Prime 31 from NthCert.count_11.symm]
  exact Nat.nth_count ((NthCert.isP_iff 31 (by decide)).mp (by decide +kernel))

theorem nth_12 : Nat.nth Nat.Prime (12 - 1) = 37 := by
  rw [show 12 - 1 = Nat.count Nat.Prime 37 from NthCert.count_12.symm]
  exact Nat.nth_count ((NthCert.isP_iff 37 (by decide)).mp (by decide +kernel))

theorem nth_13 : Nat.nth Nat.Prime (13 - 1) = 41 := by
  rw [show 13 - 1 = Nat.count Nat.Prime 41 from NthCert.count_13.symm]
  exact Nat.nth_count ((NthCert.isP_iff 41 (by decide)).mp (by decide +kernel))

theorem nth_14 : Nat.nth Nat.Prime (14 - 1) = 43 := by
  rw [show 14 - 1 = Nat.count Nat.Prime 43 from NthCert.count_14.symm]
  exact Nat.nth_count ((NthCert.isP_iff 43 (by decide)).mp (by decide +kernel))

theorem nth_15 : Nat.nth Nat.Prime (15 - 1) = 47 := by
  rw [show 15 - 1 = Nat.count Nat.Prime 47 from NthCert.count_15.symm]
  exact Nat.nth_count ((NthCert.isP_iff 47 (by decide)).mp (by decide +kernel))

theorem nth_16 : Nat.nth Nat.Prime (16 - 1) = 53 := by
  rw [show 16 - 1 = Nat.count Nat.Prime 53 from NthCert.count_16.symm]
  exact Nat.nth_count ((NthCert.isP_iff 53 (by decide)).mp (by decide +kernel))

theorem nth_17 : Nat.nth Nat.Prime (17 - 1) = 59 := by
  rw [show 17 - 1 = Nat.count Nat.Prime 59 from NthCert.count_17.symm]
  exact Nat.nth_count ((NthCert.isP_iff 59 (by decide)).mp (by decide +kernel))

theorem nth_18 : Nat.nth Nat.Prime (18 - 1) = 61 := by
  rw [show 18 - 1 = Nat.count Nat.Prime 61 from NthCert.count_18.symm]
  exact Nat.nth_count ((NthCert.isP_iff 61 (by decide)).mp (by decide +kernel))

theorem nth_19 : Nat.nth Nat.Prime (19 - 1) = 67 := by
  rw [show 19 - 1 = Nat.count Nat.Prime 67 from NthCert.count_19.symm]
  exact Nat.nth_count ((NthCert.isP_iff 67 (by decide)).mp (by decide +kernel))

theorem nth_20 : Nat.nth Nat.Prime (20 - 1) = 71 := by
  rw [show 20 - 1 = Nat.count Nat.Prime 71 from NthCert.count_20.symm]
  exact Nat.nth_count ((NthCert.isP_iff 71 (by decide)).mp (by decide +kernel))

theorem nth_21 : Nat.nth Nat.Prime (21 - 1) = 73 := by
  rw [show 21 - 1 = Nat.count Nat.Prime 73 from NthCert.count_21.symm]
  exact Nat.nth_count ((NthCert.isP_iff 73 (by decide)).mp (by decide +kernel))

theorem nth_22 : Nat.nth Nat.Prime (22 - 1) = 79 := by
  rw [show 22 - 1 = Nat.count Nat.Prime 79 from NthCert.count_22.symm]
  exact Nat.nth_count ((NthCert.isP_iff 79 (by decide)).mp (by decide +kernel))

theorem nth_23 : Nat.nth Nat.Prime (23 - 1) = 83 := by
  rw [show 23 - 1 = Nat.count Nat.Prime 83 from NthCert.count_23.symm]
  exact Nat.nth_count ((NthCert.isP_iff 83 (by decide)).mp (by decide +kernel))

theorem nth_24 : Nat.nth Nat.Prime (24 - 1) = 89 := by
  rw [show 24 - 1 = Nat.count Nat.Prime 89 from NthCert.count_24.symm]
  exact Nat.nth_count ((NthCert.isP_iff 89 (by decide)).mp (by decide +kernel))

theorem nth_25 : Nat.nth Nat.Prime (25 - 1) = 97 := by
  rw [show 25 - 1 = Nat.count Nat.Prime 97 from NthCert.count_25.symm]
  exact Nat.nth_count ((NthCert.isP_iff 97 (by decide)).mp (by decide +kernel))

theorem nth_26 : Nat.nth Nat.Prime (26 - 1) = 101 := by
  rw [show 26 - 1 = Nat.count Nat.Prime 101 from NthCert.count_26.symm]
  exact Nat.nth_count ((NthCert.isP_iff 101 (by decide)).mp (by decide +kernel))

theorem nth_27 : Nat.nth Nat.Prime (27 - 1) = 103 := by
  rw [show 27 - 1 = Nat.count Nat.Prime 103 from NthCert.count_27.symm]
  exact Nat.nth_count ((NthCert.isP_iff 103 (by decide)).mp (by decide +kernel))

theorem nth_28 : Nat.nth Nat.Prime (28 - 1) = 107 := by
  rw [show 28 - 1 = Nat.count Nat.Prime 107 from NthCert.count_28.symm]
  exact Nat.nth_count ((NthCert.isP_iff 107 (by decide)).mp (by decide +kernel))

theorem nth_29 : Nat.nth Nat.Prime (29 - 1) = 109 := by
  rw [show 29 - 1 = Nat.count Nat.Prime 109 from NthCert.count_29.symm]
  exact Nat.nth_count ((NthCert.isP_iff 109 (by decide)).mp (by decide +kernel))

theorem nth_30 : Nat.nth Nat.Prime (30 - 1) = 113 := by
  rw [show 30 - 1 = Nat.count Nat.Prime 113 from NthCert.count_30.symm]
  exact Nat.nth_count ((NthCert.isP_iff 113 (by decide)).mp (by decide +kernel))

theorem nth_31 : Nat.nth Nat.Prime (31 - 1) = 127 := by
  rw [show 31 - 1 = Nat.count Nat.Prime 127 from NthCert.count_31.symm]
  exact Nat.nth_count ((NthCert.isP_iff 127 (by decide)).mp (by decide +kernel))

theorem nth_32 : Nat.nth Nat.Prime (32 - 1) = 131 := by
  rw [show 32 - 1 = Nat.count Nat.Prime 131 from NthCert.count_32.symm]
  exact Nat.nth_count ((NthCert.isP_iff 131 (by decide)).mp (by decide +kernel))

theorem nth_33 : Nat.nth Nat.Prime (33 - 1) = 137 := by
  rw [show 33 - 1 = Nat.count Nat.Prime 137 from NthCert.count_33.symm]
  exact Nat.nth_count ((NthCert.isP_iff 137 (by decide)).mp (by decide +kernel))

theorem nth_34 : Nat.nth Nat.Prime (34 - 1) = 139 := by
  rw [show 34 - 1 = Nat.count Nat.Prime 139 from NthCert.count_34.symm]
  exact Nat.nth_count ((NthCert.isP_iff 139 (by decide)).mp (by decide +kernel))

theorem nth_35 : Nat.nth Nat.Prime (35 - 1) = 149 := by
  rw [show 35 - 1 = Nat.count Nat.Prime 149 from NthCert.count_35.symm]
  exact Nat.nth_count ((NthCert.isP_iff 149 (by decide)).mp (by decide +kernel))

theorem nth_36 : Nat.nth Nat.Prime (36 - 1) = 151 := by
  rw [show 36 - 1 = Nat.count Nat.Prime 151 from NthCert.count_36.symm]
  exact Nat.nth_count ((NthCert.isP_iff 151 (by decide)).mp (by decide +kernel))

theorem nth_37 : Nat.nth Nat.Prime (37 - 1) = 157 := by
  rw [show 37 - 1 = Nat.count Nat.Prime 157 from NthCert.count_37.symm]
  exact Nat.nth_count ((NthCert.isP_iff 157 (by decide)).mp (by decide +kernel))

theorem nth_38 : Nat.nth Nat.Prime (38 - 1) = 163 := by
  rw [show 38 - 1 = Nat.count Nat.Prime 163 from NthCert.count_38.symm]
  exact Nat.nth_count ((NthCert.isP_iff 163 (by decide)).mp (by decide +kernel))

theorem nth_39 : Nat.nth Nat.Prime (39 - 1) = 167 := by
  rw [show 39 - 1 = Nat.count Nat.Prime 167 from NthCert.count_39.symm]
  exact Nat.nth_count ((NthCert.isP_iff 167 (by decide)).mp (by decide +kernel))

theorem nth_40 : Nat.nth Nat.Prime (40 - 1) = 173 := by
  rw [show 40 - 1 = Nat.count Nat.Prime 173 from NthCert.count_40.symm]
  exact Nat.nth_count ((NthCert.isP_iff 173 (by decide)).mp (by decide +kernel))

theorem nth_41 : Nat.nth Nat.Prime (41 - 1) = 179 := by
  rw [show 41 - 1 = Nat.count Nat.Prime 179 from NthCert.count_41.symm]
  exact Nat.nth_count ((NthCert.isP_iff 179 (by decide)).mp (by decide +kernel))

theorem nth_42 : Nat.nth Nat.Prime (42 - 1) = 181 := by
  rw [show 42 - 1 = Nat.count Nat.Prime 181 from NthCert.count_42.symm]
  exact Nat.nth_count ((NthCert.isP_iff 181 (by decide)).mp (by decide +kernel))

theorem nth_43 : Nat.nth Nat.Prime (43 - 1) = 191 := by
  rw [show 43 - 1 = Nat.count Nat.Prime 191 from NthCert.count_43.symm]
  exact Nat.nth_count ((NthCert.isP_iff 191 (by decide)).mp (by decide +kernel))

theorem nth_44 : Nat.nth Nat.Prime (44 - 1) = 193 := by
  rw [show 44 - 1 = Nat.count Nat.Prime 193 from NthCert.count_44.symm]
  exact Nat.nth_count ((NthCert.isP_iff 193 (by decide)).mp (by decide +kernel))

theorem nth_45 : Nat.nth Nat.Prime (45 - 1) = 197 := by
  rw [show 45 - 1 = Nat.count Nat.Prime 197 from NthCert.count_45.symm]
  exact Nat.nth_count ((NthCert.isP_iff 197 (by decide)).mp (by decide +kernel))

theorem nth_46 : Nat.nth Nat.Prime (46 - 1) = 199 := by
  rw [show 46 - 1 = Nat.count Nat.Prime 199 from NthCert.count_46.symm]
  exact Nat.nth_count ((NthCert.isP_iff 199 (by decide)).mp (by decide +kernel))

theorem nth_47 : Nat.nth Nat.Prime (47 - 1) = 211 := by
  rw [show 47 - 1 = Nat.count Nat.Prime 211 from NthCert.count_47.symm]
  exact Nat.nth_count ((NthCert.isP_iff 211 (by decide)).mp (by decide +kernel))

theorem nth_48 : Nat.nth Nat.Prime (48 - 1) = 223 := by
  rw [show 48 - 1 = Nat.count Nat.Prime 223 from NthCert.count_48.symm]
  exact Nat.nth_count ((NthCert.isP_iff 223 (by decide)).mp (by decide +kernel))

theorem nth_49 : Nat.nth Nat.Prime (49 - 1) = 227 := by
  rw [show 49 - 1 = Nat.count Nat.Prime 227 from NthCert.count_49.symm]
  exact Nat.nth_count ((NthCert.isP_iff 227 (by decide)).mp (by decide +kernel))

theorem nth_50 : Nat.nth Nat.Prime (50 - 1) = 229 := by
  rw [show 50 - 1 = Nat.count Nat.Prime 229 from NthCert.count_50.symm]
  exact Nat.nth_count ((NthCert.isP_iff 229 (by decide)).mp (by decide +kernel))

theorem nth_51 : Nat.nth Nat.Prime (51 - 1) = 233 := by
  rw [show 51 - 1 = Nat.count Nat.Prime 233 from NthCert.count_51.symm]
  exact Nat.nth_count ((NthCert.isP_iff 233 (by decide)).mp (by decide +kernel))

theorem nth_52 : Nat.nth Nat.Prime (52 - 1) = 239 := by
  rw [show 52 - 1 = Nat.count Nat.Prime 239 from NthCert.count_52.symm]
  exact Nat.nth_count ((NthCert.isP_iff 239 (by decide)).mp (by decide +kernel))

theorem nth_53 : Nat.nth Nat.Prime (53 - 1) = 241 := by
  rw [show 53 - 1 = Nat.count Nat.Prime 241 from NthCert.count_53.symm]
  exact Nat.nth_count ((NthCert.isP_iff 241 (by decide)).mp (by decide +kernel))

theorem nth_54 : Nat.nth Nat.Prime (54 - 1) = 251 := by
  rw [show 54 - 1 = Nat.count Nat.Prime 251 from NthCert.count_54.symm]
  exact Nat.nth_count ((NthCert.isP_iff 251 (by decide)).mp (by decide +kernel))

theorem nth_55 : Nat.nth Nat.Prime (55 - 1) = 257 := by
  rw [show 55 - 1 = Nat.count Nat.Prime 257 from NthCert.count_55.symm]
  exact Nat.nth_count ((NthCert.isP_iff 257 (by decide)).mp (by decide +kernel))

theorem nth_56 : Nat.nth Nat.Prime (56 - 1) = 263 := by
  rw [show 56 - 1 = Nat.count Nat.Prime 263 from NthCert.count_56.symm]
  exact Nat.nth_count ((NthCert.isP_iff 263 (by decide)).mp (by decide +kernel))

theorem nth_57 : Nat.nth Nat.Prime (57 - 1) = 269 := by
  rw [show 57 - 1 = Nat.count Nat.Prime 269 from NthCert.count_57.symm]
  exact Nat.nth_count ((NthCert.isP_iff 269 (by decide)).mp (by decide +kernel))

theorem nth_58 : Nat.nth Nat.Prime (58 - 1) = 271 := by
  rw [show 58 - 1 = Nat.count Nat.Prime 271 from NthCert.count_58.symm]
  exact Nat.nth_count ((NthCert.isP_iff 271 (by decide)).mp (by decide +kernel))

theorem nth_59 : Nat.nth Nat.Prime (59 - 1) = 277 := by
  rw [show 59 - 1 = Nat.count Nat.Prime 277 from NthCert.count_59.symm]
  exact Nat.nth_count ((NthCert.isP_iff 277 (by decide)).mp (by decide +kernel))

theorem nth_60 : Nat.nth Nat.Prime (60 - 1) = 281 := by
  rw [show 60 - 1 = Nat.count Nat.Prime 281 from NthCert.count_60.symm]
  exact Nat.nth_count ((NthCert.isP_iff 281 (by decide)).mp (by decide +kernel))

theorem nth_61 : Nat.nth Nat.Prime (61 - 1) = 283 := by
  rw [show 61 - 1 = Nat.count Nat.Prime 283 from NthCert.count_61.symm]
  exact Nat.nth_count ((NthCert.isP_iff 283 (by decide)).mp (by decide +kernel))

theorem nth_62 : Nat.nth Nat.Prime (62 - 1) = 293 := by
  rw [show 62 - 1 = Nat.count Nat.Prime 293 from NthCert.count_62.symm]
  exact Nat.nth_count ((NthCert.isP_iff 293 (by decide)).mp (by decide +kernel))

theorem nth_63 : Nat.nth Nat.Prime (63 - 1) = 307 := by
  rw [show 63 - 1 = Nat.count Nat.Prime 307 from NthCert.count_63.symm]
  exact Nat.nth_count ((NthCert.isP_iff 307 (by decide)).mp (by decide +kernel))

theorem nth_64 : Nat.nth Nat.Prime (64 - 1) = 311 := by
  rw [show 64 - 1 = Nat.count Nat.Prime 311 from NthCert.count_64.symm]
  exact Nat.nth_count ((NthCert.isP_iff 311 (by decide)).mp (by decide +kernel))

theorem nth_65 : Nat.nth Nat.Prime (65 - 1) = 313 := by
  rw [show 65 - 1 = Nat.count Nat.Prime 313 from NthCert.count_65.symm]
  exact Nat.nth_count ((NthCert.isP_iff 313 (by decide)).mp (by decide +kernel))

theorem nth_66 : Nat.nth Nat.Prime (66 - 1) = 317 := by
  rw [show 66 - 1 = Nat.count Nat.Prime 317 from NthCert.count_66.symm]
  exact Nat.nth_count ((NthCert.isP_iff 317 (by decide)).mp (by decide +kernel))

theorem nth_67 : Nat.nth Nat.Prime (67 - 1) = 331 := by
  rw [show 67 - 1 = Nat.count Nat.Prime 331 from NthCert.count_67.symm]
  exact Nat.nth_count ((NthCert.isP_iff 331 (by decide)).mp (by decide +kernel))

theorem nth_68 : Nat.nth Nat.Prime (68 - 1) = 337 := by
  rw [show 68 - 1 = Nat.count Nat.Prime 337 from NthCert.count_68.symm]
  exact Nat.nth_count ((NthCert.isP_iff 337 (by decide)).mp (by decide +kernel))

theorem nth_69 : Nat.nth Nat.Prime (69 - 1) = 347 := by
  rw [show 69 - 1 = Nat.count Nat.Prime 347 from NthCert.count_69.symm]
  exact Nat.nth_count ((NthCert.isP_iff 347 (by decide)).mp (by decide +kernel))

theorem nth_70 : Nat.nth Nat.Prime (70 - 1) = 349 := by
  rw [show 70 - 1 = Nat.count Nat.Prime 349 from NthCert.count_70.symm]
  exact Nat.nth_count ((NthCert.isP_iff 349 (by decide)).mp (by decide +kernel))

theorem nth_71 : Nat.nth Nat.Prime (71 - 1) = 353 := by
  rw [show 71 - 1 = Nat.count Nat.Prime 353 from NthCert.count_71.symm]
  exact Nat.nth_count ((NthCert.isP_iff 353 (by decide)).mp (by decide +kernel))

theorem nth_72 : Nat.nth Nat.Prime (72 - 1) = 359 := by
  rw [show 72 - 1 = Nat.count Nat.Prime 359 from NthCert.count_72.symm]
  exact Nat.nth_count ((NthCert.isP_iff 359 (by decide)).mp (by decide +kernel))

theorem nth_73 : Nat.nth Nat.Prime (73 - 1) = 367 := by
  rw [show 73 - 1 = Nat.count Nat.Prime 367 from NthCert.count_73.symm]
  exact Nat.nth_count ((NthCert.isP_iff 367 (by decide)).mp (by decide +kernel))

theorem nth_74 : Nat.nth Nat.Prime (74 - 1) = 373 := by
  rw [show 74 - 1 = Nat.count Nat.Prime 373 from NthCert.count_74.symm]
  exact Nat.nth_count ((NthCert.isP_iff 373 (by decide)).mp (by decide +kernel))

theorem nth_75 : Nat.nth Nat.Prime (75 - 1) = 379 := by
  rw [show 75 - 1 = Nat.count Nat.Prime 379 from NthCert.count_75.symm]
  exact Nat.nth_count ((NthCert.isP_iff 379 (by decide)).mp (by decide +kernel))

theorem nth_76 : Nat.nth Nat.Prime (76 - 1) = 383 := by
  rw [show 76 - 1 = Nat.count Nat.Prime 383 from NthCert.count_76.symm]
  exact Nat.nth_count ((NthCert.isP_iff 383 (by decide)).mp (by decide +kernel))

theorem nth_77 : Nat.nth Nat.Prime (77 - 1) = 389 := by
  rw [show 77 - 1 = Nat.count Nat.Prime 389 from NthCert.count_77.symm]
  exact Nat.nth_count ((NthCert.isP_iff 389 (by decide)).mp (by decide +kernel))

theorem nth_78 : Nat.nth Nat.Prime (78 - 1) = 397 := by
  rw [show 78 - 1 = Nat.count Nat.Prime 397 from NthCert.count_78.symm]
  exact Nat.nth_count ((NthCert.isP_iff 397 (by decide)).mp (by decide +kernel))

theorem nth_79 : Nat.nth Nat.Prime (79 - 1) = 401 := by
  rw [show 79 - 1 = Nat.count Nat.Prime 401 from NthCert.count_79.symm]
  exact Nat.nth_count ((NthCert.isP_iff 401 (by decide)).mp (by decide +kernel))

theorem nth_80 : Nat.nth Nat.Prime (80 - 1) = 409 := by
  rw [show 80 - 1 = Nat.count Nat.Prime 409 from NthCert.count_80.symm]
  exact Nat.nth_count ((NthCert.isP_iff 409 (by decide)).mp (by decide +kernel))

theorem nth_81 : Nat.nth Nat.Prime (81 - 1) = 419 := by
  rw [show 81 - 1 = Nat.count Nat.Prime 419 from NthCert.count_81.symm]
  exact Nat.nth_count ((NthCert.isP_iff 419 (by decide)).mp (by decide +kernel))

theorem nth_82 : Nat.nth Nat.Prime (82 - 1) = 421 := by
  rw [show 82 - 1 = Nat.count Nat.Prime 421 from NthCert.count_82.symm]
  exact Nat.nth_count ((NthCert.isP_iff 421 (by decide)).mp (by decide +kernel))

theorem nth_83 : Nat.nth Nat.Prime (83 - 1) = 431 := by
  rw [show 83 - 1 = Nat.count Nat.Prime 431 from NthCert.count_83.symm]
  exact Nat.nth_count ((NthCert.isP_iff 431 (by decide)).mp (by decide +kernel))

theorem nth_84 : Nat.nth Nat.Prime (84 - 1) = 433 := by
  rw [show 84 - 1 = Nat.count Nat.Prime 433 from NthCert.count_84.symm]
  exact Nat.nth_count ((NthCert.isP_iff 433 (by decide)).mp (by decide +kernel))

theorem nth_85 : Nat.nth Nat.Prime (85 - 1) = 439 := by
  rw [show 85 - 1 = Nat.count Nat.Prime 439 from NthCert.count_85.symm]
  exact Nat.nth_count ((NthCert.isP_iff 439 (by decide)).mp (by decide +kernel))

theorem nth_86 : Nat.nth Nat.Prime (86 - 1) = 443 := by
  rw [show 86 - 1 = Nat.count Nat.Prime 443 from NthCert.count_86.symm]
  exact Nat.nth_count ((NthCert.isP_iff 443 (by decide)).mp (by decide +kernel))

theorem nth_87 : Nat.nth Nat.Prime (87 - 1) = 449 := by
  rw [show 87 - 1 = Nat.count Nat.Prime 449 from NthCert.count_87.symm]
  exact Nat.nth_count ((NthCert.isP_iff 449 (by decide)).mp (by decide +kernel))

theorem nth_88 : Nat.nth Nat.Prime (88 - 1) = 457 := by
  rw [show 88 - 1 = Nat.count Nat.Prime 457 from NthCert.count_88.symm]
  exact Nat.nth_count ((NthCert.isP_iff 457 (by decide)).mp (by decide +kernel))

theorem nth_89 : Nat.nth Nat.Prime (89 - 1) = 461 := by
  rw [show 89 - 1 = Nat.count Nat.Prime 461 from NthCert.count_89.symm]
  exact Nat.nth_count ((NthCert.isP_iff 461 (by decide)).mp (by decide +kernel))

theorem nth_90 : Nat.nth Nat.Prime (90 - 1) = 463 := by
  rw [show 90 - 1 = Nat.count Nat.Prime 463 from NthCert.count_90.symm]
  exact Nat.nth_count ((NthCert.isP_iff 463 (by decide)).mp (by decide +kernel))

theorem nth_91 : Nat.nth Nat.Prime (91 - 1) = 467 := by
  rw [show 91 - 1 = Nat.count Nat.Prime 467 from NthCert.count_91.symm]
  exact Nat.nth_count ((NthCert.isP_iff 467 (by decide)).mp (by decide +kernel))

theorem nth_92 : Nat.nth Nat.Prime (92 - 1) = 479 := by
  rw [show 92 - 1 = Nat.count Nat.Prime 479 from NthCert.count_92.symm]
  exact Nat.nth_count ((NthCert.isP_iff 479 (by decide)).mp (by decide +kernel))

theorem nth_93 : Nat.nth Nat.Prime (93 - 1) = 487 := by
  rw [show 93 - 1 = Nat.count Nat.Prime 487 from NthCert.count_93.symm]
  exact Nat.nth_count ((NthCert.isP_iff 487 (by decide)).mp (by decide +kernel))

theorem nth_94 : Nat.nth Nat.Prime (94 - 1) = 491 := by
  rw [show 94 - 1 = Nat.count Nat.Prime 491 from NthCert.count_94.symm]
  exact Nat.nth_count ((NthCert.isP_iff 491 (by decide)).mp (by decide +kernel))

theorem nth_95 : Nat.nth Nat.Prime (95 - 1) = 499 := by
  rw [show 95 - 1 = Nat.count Nat.Prime 499 from NthCert.count_95.symm]
  exact Nat.nth_count ((NthCert.isP_iff 499 (by decide)).mp (by decide +kernel))

theorem nth_96 : Nat.nth Nat.Prime (96 - 1) = 503 := by
  rw [show 96 - 1 = Nat.count Nat.Prime 503 from NthCert.count_96.symm]
  exact Nat.nth_count ((NthCert.isP_iff 503 (by decide)).mp (by decide +kernel))

theorem nth_97 : Nat.nth Nat.Prime (97 - 1) = 509 := by
  rw [show 97 - 1 = Nat.count Nat.Prime 509 from NthCert.count_97.symm]
  exact Nat.nth_count ((NthCert.isP_iff 509 (by decide)).mp (by decide +kernel))

theorem nth_98 : Nat.nth Nat.Prime (98 - 1) = 521 := by
  rw [show 98 - 1 = Nat.count Nat.Prime 521 from NthCert.count_98.symm]
  exact Nat.nth_count ((NthCert.isP_iff 521 (by decide)).mp (by decide +kernel))

theorem nth_99 : Nat.nth Nat.Prime (99 - 1) = 523 := by
  rw [show 99 - 1 = Nat.count Nat.Prime 523 from NthCert.count_99.symm]
  exact Nat.nth_count ((NthCert.isP_iff 523 (by decide)).mp (by decide +kernel))

theorem nth_100 : Nat.nth Nat.Prime (100 - 1) = 541 := by
  rw [show 100 - 1 = Nat.count Nat.Prime 541 from NthCert.count_100.symm]
  exact Nat.nth_count ((NthCert.isP_iff 541 (by decide)).mp (by decide +kernel))

theorem nth_101 : Nat.nth Nat.Prime (101 - 1) = 547 := by
  rw [show 101 - 1 = Nat.count Nat.Prime 547 from NthCert.count_101.symm]
  exact Nat.nth_count ((NthCert.isP_iff 547 (by decide)).mp (by decide +kernel))

theorem nth_102 : Nat.nth Nat.Prime (102 - 1) = 557 := by
  rw [show 102 - 1 = Nat.count Nat.Prime 557 from NthCert.count_102.symm]
  exact Nat.nth_count ((NthCert.isP_iff 557 (by decide)).mp (by decide +kernel))

theorem nth_103 : Nat.nth Nat.Prime (103 - 1) = 563 := by
  rw [show 103 - 1 = Nat.count Nat.Prime 563 from NthCert.count_103.symm]
  exact Nat.nth_count ((NthCert.isP_iff 563 (by decide)).mp (by decide +kernel))

theorem nth_104 : Nat.nth Nat.Prime (104 - 1) = 569 := by
  rw [show 104 - 1 = Nat.count Nat.Prime 569 from NthCert.count_104.symm]
  exact Nat.nth_count ((NthCert.isP_iff 569 (by decide)).mp (by decide +kernel))

theorem nth_105 : Nat.nth Nat.Prime (105 - 1) = 571 := by
  rw [show 105 - 1 = Nat.count Nat.Prime 571 from NthCert.count_105.symm]
  exact Nat.nth_count ((NthCert.isP_iff 571 (by decide)).mp (by decide +kernel))

theorem nth_106 : Nat.nth Nat.Prime (106 - 1) = 577 := by
  rw [show 106 - 1 = Nat.count Nat.Prime 577 from NthCert.count_106.symm]
  exact Nat.nth_count ((NthCert.isP_iff 577 (by decide)).mp (by decide +kernel))

theorem nth_107 : Nat.nth Nat.Prime (107 - 1) = 587 := by
  rw [show 107 - 1 = Nat.count Nat.Prime 587 from NthCert.count_107.symm]
  exact Nat.nth_count ((NthCert.isP_iff 587 (by decide)).mp (by decide +kernel))

theorem nth_108 : Nat.nth Nat.Prime (108 - 1) = 593 := by
  rw [show 108 - 1 = Nat.count Nat.Prime 593 from NthCert.count_108.symm]
  exact Nat.nth_count ((NthCert.isP_iff 593 (by decide)).mp (by decide +kernel))

theorem nth_109 : Nat.nth Nat.Prime (109 - 1) = 599 := by
  rw [show 109 - 1 = Nat.count Nat.Prime 599 from NthCert.count_109.symm]
  exact Nat.nth_count ((NthCert.isP_iff 599 (by decide)).mp (by decide +kernel))

theorem nth_110 : Nat.nth Nat.Prime (110 - 1) = 601 := by
  rw [show 110 - 1 = Nat.count Nat.Prime 601 from NthCert.count_110.symm]
  exact Nat.nth_count ((NthCert.isP_iff 601 (by decide)).mp (by decide +kernel))

theorem nth_111 : Nat.nth Nat.Prime (111 - 1) = 607 := by
  rw [show 111 - 1 = Nat.count Nat.Prime 607 from NthCert.count_111.symm]
  exact Nat.nth_count ((NthCert.isP_iff 607 (by decide)).mp (by decide +kernel))

theorem nth_112 : Nat.nth Nat.Prime (112 - 1) = 613 := by
  rw [show 112 - 1 = Nat.count Nat.Prime 613 from NthCert.count_112.symm]
  exact Nat.nth_count ((NthCert.isP_iff 613 (by decide)).mp (by decide +kernel))

theorem nth_113 : Nat.nth Nat.Prime (113 - 1) = 617 := by
  rw [show 113 - 1 = Nat.count Nat.Prime 617 from NthCert.count_113.symm]
  exact Nat.nth_count ((NthCert.isP_iff 617 (by decide)).mp (by decide +kernel))

theorem nth_114 : Nat.nth Nat.Prime (114 - 1) = 619 := by
  rw [show 114 - 1 = Nat.count Nat.Prime 619 from NthCert.count_114.symm]
  exact Nat.nth_count ((NthCert.isP_iff 619 (by decide)).mp (by decide +kernel))

theorem nth_115 : Nat.nth Nat.Prime (115 - 1) = 631 := by
  rw [show 115 - 1 = Nat.count Nat.Prime 631 from NthCert.count_115.symm]
  exact Nat.nth_count ((NthCert.isP_iff 631 (by decide)).mp (by decide +kernel))

theorem nth_116 : Nat.nth Nat.Prime (116 - 1) = 641 := by
  rw [show 116 - 1 = Nat.count Nat.Prime 641 from NthCert.count_116.symm]
  exact Nat.nth_count ((NthCert.isP_iff 641 (by decide)).mp (by decide +kernel))

theorem nth_117 : Nat.nth Nat.Prime (117 - 1) = 643 := by
  rw [show 117 - 1 = Nat.count Nat.Prime 643 from NthCert.count_117.symm]
  exact Nat.nth_count ((NthCert.isP_iff 643 (by decide)).mp (by decide +kernel))

theorem nth_118 : Nat.nth Nat.Prime (118 - 1) = 647 := by
  rw [show 118 - 1 = Nat.count Nat.Prime 647 from NthCert.count_118.symm]
  exact Nat.nth_count ((NthCert.isP_iff 647 (by decide)).mp (by decide +kernel))

theorem nth_119 : Nat.nth Nat.Prime (119 - 1) = 653 := by
  rw [show 119 - 1 = Nat.count Nat.Prime 653 from NthCert.count_119.symm]
  exact Nat.nth_count ((NthCert.isP_iff 653 (by decide)).mp (by decide +kernel))

theorem nth_120 : Nat.nth Nat.Prime (120 - 1) = 659 := by
  rw [show 120 - 1 = Nat.count Nat.Prime 659 from NthCert.count_120.symm]
  exact Nat.nth_count ((NthCert.isP_iff 659 (by decide)).mp (by decide +kernel))

theorem nth_121 : Nat.nth Nat.Prime (121 - 1) = 661 := by
  rw [show 121 - 1 = Nat.count Nat.Prime 661 from NthCert.count_121.symm]
  exact Nat.nth_count ((NthCert.isP_iff 661 (by decide)).mp (by decide +kernel))

theorem nth_122 : Nat.nth Nat.Prime (122 - 1) = 673 := by
  rw [show 122 - 1 = Nat.count Nat.Prime 673 from NthCert.count_122.symm]
  exact Nat.nth_count ((NthCert.isP_iff 673 (by decide)).mp (by decide +kernel))

theorem nth_123 : Nat.nth Nat.Prime (123 - 1) = 677 := by
  rw [show 123 - 1 = Nat.count Nat.Prime 677 from NthCert.count_123.symm]
  exact Nat.nth_count ((NthCert.isP_iff 677 (by decide)).mp (by decide +kernel))

theorem nth_124 : Nat.nth Nat.Prime (124 - 1) = 683 := by
  rw [show 124 - 1 = Nat.count Nat.Prime 683 from NthCert.count_124.symm]
  exact Nat.nth_count ((NthCert.isP_iff 683 (by decide)).mp (by decide +kernel))

theorem nth_126 : Nat.nth Nat.Prime (126 - 1) = 701 := by
  rw [show 126 - 1 = Nat.count Nat.Prime 701 from NthCert.count_126.symm]
  exact Nat.nth_count ((NthCert.isP_iff 701 (by decide)).mp (by decide +kernel))

theorem nth_127 : Nat.nth Nat.Prime (127 - 1) = 709 := by
  rw [show 127 - 1 = Nat.count Nat.Prime 709 from NthCert.count_127.symm]
  exact Nat.nth_count ((NthCert.isP_iff 709 (by decide)).mp (by decide +kernel))

theorem nth_128 : Nat.nth Nat.Prime (128 - 1) = 719 := by
  rw [show 128 - 1 = Nat.count Nat.Prime 719 from NthCert.count_128.symm]
  exact Nat.nth_count ((NthCert.isP_iff 719 (by decide)).mp (by decide +kernel))

theorem nth_129 : Nat.nth Nat.Prime (129 - 1) = 727 := by
  rw [show 129 - 1 = Nat.count Nat.Prime 727 from NthCert.count_129.symm]
  exact Nat.nth_count ((NthCert.isP_iff 727 (by decide)).mp (by decide +kernel))

theorem nth_131 : Nat.nth Nat.Prime (131 - 1) = 739 := by
  rw [show 131 - 1 = Nat.count Nat.Prime 739 from NthCert.count_131.symm]
  exact Nat.nth_count ((NthCert.isP_iff 739 (by decide)).mp (by decide +kernel))

theorem nth_132 : Nat.nth Nat.Prime (132 - 1) = 743 := by
  rw [show 132 - 1 = Nat.count Nat.Prime 743 from NthCert.count_132.symm]
  exact Nat.nth_count ((NthCert.isP_iff 743 (by decide)).mp (by decide +kernel))

theorem nth_133 : Nat.nth Nat.Prime (133 - 1) = 751 := by
  rw [show 133 - 1 = Nat.count Nat.Prime 751 from NthCert.count_133.symm]
  exact Nat.nth_count ((NthCert.isP_iff 751 (by decide)).mp (by decide +kernel))

theorem nth_134 : Nat.nth Nat.Prime (134 - 1) = 757 := by
  rw [show 134 - 1 = Nat.count Nat.Prime 757 from NthCert.count_134.symm]
  exact Nat.nth_count ((NthCert.isP_iff 757 (by decide)).mp (by decide +kernel))

theorem nth_135 : Nat.nth Nat.Prime (135 - 1) = 761 := by
  rw [show 135 - 1 = Nat.count Nat.Prime 761 from NthCert.count_135.symm]
  exact Nat.nth_count ((NthCert.isP_iff 761 (by decide)).mp (by decide +kernel))

theorem nth_136 : Nat.nth Nat.Prime (136 - 1) = 769 := by
  rw [show 136 - 1 = Nat.count Nat.Prime 769 from NthCert.count_136.symm]
  exact Nat.nth_count ((NthCert.isP_iff 769 (by decide)).mp (by decide +kernel))

theorem nth_141 : Nat.nth Nat.Prime (141 - 1) = 811 := by
  rw [show 141 - 1 = Nat.count Nat.Prime 811 from NthCert.count_141.symm]
  exact Nat.nth_count ((NthCert.isP_iff 811 (by decide)).mp (by decide +kernel))

theorem nth_143 : Nat.nth Nat.Prime (143 - 1) = 823 := by
  rw [show 143 - 1 = Nat.count Nat.Prime 823 from NthCert.count_143.symm]
  exact Nat.nth_count ((NthCert.isP_iff 823 (by decide)).mp (by decide +kernel))

theorem nth_144 : Nat.nth Nat.Prime (144 - 1) = 827 := by
  rw [show 144 - 1 = Nat.count Nat.Prime 827 from NthCert.count_144.symm]
  exact Nat.nth_count ((NthCert.isP_iff 827 (by decide)).mp (by decide +kernel))

theorem nth_145 : Nat.nth Nat.Prime (145 - 1) = 829 := by
  rw [show 145 - 1 = Nat.count Nat.Prime 829 from NthCert.count_145.symm]
  exact Nat.nth_count ((NthCert.isP_iff 829 (by decide)).mp (by decide +kernel))

theorem nth_147 : Nat.nth Nat.Prime (147 - 1) = 853 := by
  rw [show 147 - 1 = Nat.count Nat.Prime 853 from NthCert.count_147.symm]
  exact Nat.nth_count ((NthCert.isP_iff 853 (by decide)).mp (by decide +kernel))

theorem nth_148 : Nat.nth Nat.Prime (148 - 1) = 857 := by
  rw [show 148 - 1 = Nat.count Nat.Prime 857 from NthCert.count_148.symm]
  exact Nat.nth_count ((NthCert.isP_iff 857 (by decide)).mp (by decide +kernel))

theorem nth_149 : Nat.nth Nat.Prime (149 - 1) = 859 := by
  rw [show 149 - 1 = Nat.count Nat.Prime 859 from NthCert.count_149.symm]
  exact Nat.nth_count ((NthCert.isP_iff 859 (by decide)).mp (by decide +kernel))

theorem nth_150 : Nat.nth Nat.Prime (150 - 1) = 863 := by
  rw [show 150 - 1 = Nat.count Nat.Prime 863 from NthCert.count_150.symm]
  exact Nat.nth_count ((NthCert.isP_iff 863 (by decide)).mp (by decide +kernel))

theorem nth_151 : Nat.nth Nat.Prime (151 - 1) = 877 := by
  rw [show 151 - 1 = Nat.count Nat.Prime 877 from NthCert.count_151.symm]
  exact Nat.nth_count ((NthCert.isP_iff 877 (by decide)).mp (by decide +kernel))

theorem nth_152 : Nat.nth Nat.Prime (152 - 1) = 881 := by
  rw [show 152 - 1 = Nat.count Nat.Prime 881 from NthCert.count_152.symm]
  exact Nat.nth_count ((NthCert.isP_iff 881 (by decide)).mp (by decide +kernel))

theorem nth_153 : Nat.nth Nat.Prime (153 - 1) = 883 := by
  rw [show 153 - 1 = Nat.count Nat.Prime 883 from NthCert.count_153.symm]
  exact Nat.nth_count ((NthCert.isP_iff 883 (by decide)).mp (by decide +kernel))

theorem nth_155 : Nat.nth Nat.Prime (155 - 1) = 907 := by
  rw [show 155 - 1 = Nat.count Nat.Prime 907 from NthCert.count_155.symm]
  exact Nat.nth_count ((NthCert.isP_iff 907 (by decide)).mp (by decide +kernel))

theorem nth_156 : Nat.nth Nat.Prime (156 - 1) = 911 := by
  rw [show 156 - 1 = Nat.count Nat.Prime 911 from NthCert.count_156.symm]
  exact Nat.nth_count ((NthCert.isP_iff 911 (by decide)).mp (by decide +kernel))

theorem nth_158 : Nat.nth Nat.Prime (158 - 1) = 929 := by
  rw [show 158 - 1 = Nat.count Nat.Prime 929 from NthCert.count_158.symm]
  exact Nat.nth_count ((NthCert.isP_iff 929 (by decide)).mp (by decide +kernel))

theorem nth_159 : Nat.nth Nat.Prime (159 - 1) = 937 := by
  rw [show 159 - 1 = Nat.count Nat.Prime 937 from NthCert.count_159.symm]
  exact Nat.nth_count ((NthCert.isP_iff 937 (by decide)).mp (by decide +kernel))

theorem nth_160 : Nat.nth Nat.Prime (160 - 1) = 941 := by
  rw [show 160 - 1 = Nat.count Nat.Prime 941 from NthCert.count_160.symm]
  exact Nat.nth_count ((NthCert.isP_iff 941 (by decide)).mp (by decide +kernel))

theorem nth_161 : Nat.nth Nat.Prime (161 - 1) = 947 := by
  rw [show 161 - 1 = Nat.count Nat.Prime 947 from NthCert.count_161.symm]
  exact Nat.nth_count ((NthCert.isP_iff 947 (by decide)).mp (by decide +kernel))

theorem nth_162 : Nat.nth Nat.Prime (162 - 1) = 953 := by
  rw [show 162 - 1 = Nat.count Nat.Prime 953 from NthCert.count_162.symm]
  exact Nat.nth_count ((NthCert.isP_iff 953 (by decide)).mp (by decide +kernel))

theorem nth_163 : Nat.nth Nat.Prime (163 - 1) = 967 := by
  rw [show 163 - 1 = Nat.count Nat.Prime 967 from NthCert.count_163.symm]
  exact Nat.nth_count ((NthCert.isP_iff 967 (by decide)).mp (by decide +kernel))

theorem nth_166 : Nat.nth Nat.Prime (166 - 1) = 983 := by
  rw [show 166 - 1 = Nat.count Nat.Prime 983 from NthCert.count_166.symm]
  exact Nat.nth_count ((NthCert.isP_iff 983 (by decide)).mp (by decide +kernel))

theorem nth_167 : Nat.nth Nat.Prime (167 - 1) = 991 := by
  rw [show 167 - 1 = Nat.count Nat.Prime 991 from NthCert.count_167.symm]
  exact Nat.nth_count ((NthCert.isP_iff 991 (by decide)).mp (by decide +kernel))

theorem nth_170 : Nat.nth Nat.Prime (170 - 1) = 1013 := by
  rw [show 170 - 1 = Nat.count Nat.Prime 1013 from NthCert.count_170.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1013 (by decide)).mp (by decide +kernel))

theorem nth_171 : Nat.nth Nat.Prime (171 - 1) = 1019 := by
  rw [show 171 - 1 = Nat.count Nat.Prime 1019 from NthCert.count_171.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1019 (by decide)).mp (by decide +kernel))

theorem nth_176 : Nat.nth Nat.Prime (176 - 1) = 1049 := by
  rw [show 176 - 1 = Nat.count Nat.Prime 1049 from NthCert.count_176.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1049 (by decide)).mp (by decide +kernel))

theorem nth_180 : Nat.nth Nat.Prime (180 - 1) = 1069 := by
  rw [show 180 - 1 = Nat.count Nat.Prime 1069 from NthCert.count_180.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1069 (by decide)).mp (by decide +kernel))

theorem nth_188 : Nat.nth Nat.Prime (188 - 1) = 1123 := by
  rw [show 188 - 1 = Nat.count Nat.Prime 1123 from NthCert.count_188.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1123 (by decide)).mp (by decide +kernel))

theorem nth_189 : Nat.nth Nat.Prime (189 - 1) = 1129 := by
  rw [show 189 - 1 = Nat.count Nat.Prime 1129 from NthCert.count_189.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1129 (by decide)).mp (by decide +kernel))

theorem nth_190 : Nat.nth Nat.Prime (190 - 1) = 1151 := by
  rw [show 190 - 1 = Nat.count Nat.Prime 1151 from NthCert.count_190.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1151 (by decide)).mp (by decide +kernel))

theorem nth_191 : Nat.nth Nat.Prime (191 - 1) = 1153 := by
  rw [show 191 - 1 = Nat.count Nat.Prime 1153 from NthCert.count_191.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1153 (by decide)).mp (by decide +kernel))

theorem nth_192 : Nat.nth Nat.Prime (192 - 1) = 1163 := by
  rw [show 192 - 1 = Nat.count Nat.Prime 1163 from NthCert.count_192.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1163 (by decide)).mp (by decide +kernel))

theorem nth_193 : Nat.nth Nat.Prime (193 - 1) = 1171 := by
  rw [show 193 - 1 = Nat.count Nat.Prime 1171 from NthCert.count_193.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1171 (by decide)).mp (by decide +kernel))

theorem nth_198 : Nat.nth Nat.Prime (198 - 1) = 1213 := by
  rw [show 198 - 1 = Nat.count Nat.Prime 1213 from NthCert.count_198.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1213 (by decide)).mp (by decide +kernel))

theorem nth_200 : Nat.nth Nat.Prime (200 - 1) = 1223 := by
  rw [show 200 - 1 = Nat.count Nat.Prime 1223 from NthCert.count_200.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1223 (by decide)).mp (by decide +kernel))

theorem nth_203 : Nat.nth Nat.Prime (203 - 1) = 1237 := by
  rw [show 203 - 1 = Nat.count Nat.Prime 1237 from NthCert.count_203.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1237 (by decide)).mp (by decide +kernel))

theorem nth_204 : Nat.nth Nat.Prime (204 - 1) = 1249 := by
  rw [show 204 - 1 = Nat.count Nat.Prime 1249 from NthCert.count_204.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1249 (by decide)).mp (by decide +kernel))

theorem nth_212 : Nat.nth Nat.Prime (212 - 1) = 1301 := by
  rw [show 212 - 1 = Nat.count Nat.Prime 1301 from NthCert.count_212.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1301 (by decide)).mp (by decide +kernel))

theorem nth_227 : Nat.nth Nat.Prime (227 - 1) = 1433 := by
  rw [show 227 - 1 = Nat.count Nat.Prime 1433 from NthCert.count_227.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1433 (by decide)).mp (by decide +kernel))

theorem nth_228 : Nat.nth Nat.Prime (228 - 1) = 1439 := by
  rw [show 228 - 1 = Nat.count Nat.Prime 1439 from NthCert.count_228.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1439 (by decide)).mp (by decide +kernel))

theorem nth_241 : Nat.nth Nat.Prime (241 - 1) = 1523 := by
  rw [show 241 - 1 = Nat.count Nat.Prime 1523 from NthCert.count_241.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1523 (by decide)).mp (by decide +kernel))

theorem nth_260 : Nat.nth Nat.Prime (260 - 1) = 1657 := by
  rw [show 260 - 1 = Nat.count Nat.Prime 1657 from NthCert.count_260.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1657 (by decide)).mp (by decide +kernel))

theorem nth_270 : Nat.nth Nat.Prime (270 - 1) = 1733 := by
  rw [show 270 - 1 = Nat.count Nat.Prime 1733 from NthCert.count_270.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1733 (by decide)).mp (by decide +kernel))

theorem nth_282 : Nat.nth Nat.Prime (282 - 1) = 1831 := by
  rw [show 282 - 1 = Nat.count Nat.Prime 1831 from NthCert.count_282.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1831 (by decide)).mp (by decide +kernel))

theorem nth_285 : Nat.nth Nat.Prime (285 - 1) = 1867 := by
  rw [show 285 - 1 = Nat.count Nat.Prime 1867 from NthCert.count_285.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1867 (by decide)).mp (by decide +kernel))

theorem nth_312 : Nat.nth Nat.Prime (312 - 1) = 2069 := by
  rw [show 312 - 1 = Nat.count Nat.Prime 2069 from NthCert.count_312.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2069 (by decide)).mp (by decide +kernel))

theorem nth_350 : Nat.nth Nat.Prime (350 - 1) = 2357 := by
  rw [show 350 - 1 = Nat.count Nat.Prime 2357 from NthCert.count_350.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2357 (by decide)).mp (by decide +kernel))

theorem nth_384 : Nat.nth Nat.Prime (384 - 1) = 2657 := by
  rw [show 384 - 1 = Nat.count Nat.Prime 2657 from NthCert.count_384.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2657 (by decide)).mp (by decide +kernel))

theorem nth_410 : Nat.nth Nat.Prime (410 - 1) = 2819 := by
  rw [show 410 - 1 = Nat.count Nat.Prime 2819 from NthCert.count_410.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2819 (by decide)).mp (by decide +kernel))

theorem nth_420 : Nat.nth Nat.Prime (420 - 1) = 2903 := by
  rw [show 420 - 1 = Nat.count Nat.Prime 2903 from NthCert.count_420.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2903 (by decide)).mp (by decide +kernel))

theorem nth_434 : Nat.nth Nat.Prime (434 - 1) = 3023 := by
  rw [show 434 - 1 = Nat.count Nat.Prime 3023 from NthCert.count_434.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3023 (by decide)).mp (by decide +kernel))

theorem nth_450 : Nat.nth Nat.Prime (450 - 1) = 3181 := by
  rw [show 450 - 1 = Nat.count Nat.Prime 3181 from NthCert.count_450.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3181 (by decide)).mp (by decide +kernel))

theorem nth_458 : Nat.nth Nat.Prime (458 - 1) = 3251 := by
  rw [show 458 - 1 = Nat.count Nat.Prime 3251 from NthCert.count_458.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3251 (by decide)).mp (by decide +kernel))

theorem nth_462 : Nat.nth Nat.Prime (462 - 1) = 3271 := by
  rw [show 462 - 1 = Nat.count Nat.Prime 3271 from NthCert.count_462.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3271 (by decide)).mp (by decide +kernel))

theorem nth_492 : Nat.nth Nat.Prime (492 - 1) = 3527 := by
  rw [show 492 - 1 = Nat.count Nat.Prime 3527 from NthCert.count_492.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3527 (by decide)).mp (by decide +kernel))

theorem nth_504 : Nat.nth Nat.Prime (504 - 1) = 3607 := by
  rw [show 504 - 1 = Nat.count Nat.Prime 3607 from NthCert.count_504.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3607 (by decide)).mp (by decide +kernel))

theorem nth_510 : Nat.nth Nat.Prime (510 - 1) = 3643 := by
  rw [show 510 - 1 = Nat.count Nat.Prime 3643 from NthCert.count_510.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3643 (by decide)).mp (by decide +kernel))

theorem nth_522 : Nat.nth Nat.Prime (522 - 1) = 3739 := by
  rw [show 522 - 1 = Nat.count Nat.Prime 3739 from NthCert.count_522.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3739 (by decide)).mp (by decide +kernel))

theorem nth_564 : Nat.nth Nat.Prime (564 - 1) = 4093 := by
  rw [show 564 - 1 = Nat.count Nat.Prime 4093 from NthCert.count_564.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4093 (by decide)).mp (by decide +kernel))

theorem nth_572 : Nat.nth Nat.Prime (572 - 1) = 4157 := by
  rw [show 572 - 1 = Nat.count Nat.Prime 4157 from NthCert.count_572.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4157 (by decide)).mp (by decide +kernel))

theorem nth_588 : Nat.nth Nat.Prime (588 - 1) = 4283 := by
  rw [show 588 - 1 = Nat.count Nat.Prime 4283 from NthCert.count_588.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4283 (by decide)).mp (by decide +kernel))

theorem nth_594 : Nat.nth Nat.Prime (594 - 1) = 4349 := by
  rw [show 594 - 1 = Nat.count Nat.Prime 4349 from NthCert.count_594.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4349 (by decide)).mp (by decide +kernel))

theorem nth_600 : Nat.nth Nat.Prime (600 - 1) = 4409 := by
  rw [show 600 - 1 = Nat.count Nat.Prime 4409 from NthCert.count_600.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4409 (by decide)).mp (by decide +kernel))

theorem nth_618 : Nat.nth Nat.Prime (618 - 1) = 4561 := by
  rw [show 618 - 1 = Nat.count Nat.Prime 4561 from NthCert.count_618.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4561 (by decide)).mp (by decide +kernel))

theorem nth_720 : Nat.nth Nat.Prime (720 - 1) = 5443 := by
  rw [show 720 - 1 = Nat.count Nat.Prime 5443 from NthCert.count_720.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5443 (by decide)).mp (by decide +kernel))

theorem nth_740 : Nat.nth Nat.Prime (740 - 1) = 5639 := by
  rw [show 740 - 1 = Nat.count Nat.Prime 5639 from NthCert.count_740.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5639 (by decide)).mp (by decide +kernel))

theorem nth_744 : Nat.nth Nat.Prime (744 - 1) = 5653 := by
  rw [show 744 - 1 = Nat.count Nat.Prime 5653 from NthCert.count_744.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5653 (by decide)).mp (by decide +kernel))

theorem nth_762 : Nat.nth Nat.Prime (762 - 1) = 5807 := by
  rw [show 762 - 1 = Nat.count Nat.Prime 5807 from NthCert.count_762.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5807 (by decide)).mp (by decide +kernel))

theorem nth_774 : Nat.nth Nat.Prime (774 - 1) = 5879 := by
  rw [show 774 - 1 = Nat.count Nat.Prime 5879 from NthCert.count_774.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5879 (by decide)).mp (by decide +kernel))

theorem nth_828 : Nat.nth Nat.Prime (828 - 1) = 6359 := by
  rw [show 828 - 1 = Nat.count Nat.Prime 6359 from NthCert.count_828.symm]
  exact Nat.nth_count ((NthCert.isP_iff 6359 (by decide)).mp (by decide +kernel))

theorem nth_858 : Nat.nth Nat.Prime (858 - 1) = 6659 := by
  rw [show 858 - 1 = Nat.count Nat.Prime 6659 from NthCert.count_858.symm]
  exact Nat.nth_count ((NthCert.isP_iff 6659 (by decide)).mp (by decide +kernel))

theorem nth_884 : Nat.nth Nat.Prime (884 - 1) = 6869 := by
  rw [show 884 - 1 = Nat.count Nat.Prime 6869 from NthCert.count_884.symm]
  exact Nat.nth_count ((NthCert.isP_iff 6869 (by decide)).mp (by decide +kernel))

theorem nth_972 : Nat.nth Nat.Prime (972 - 1) = 7669 := by
  rw [show 972 - 1 = Nat.count Nat.Prime 7669 from NthCert.count_972.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7669 (by decide)).mp (by decide +kernel))

theorem nth_978 : Nat.nth Nat.Prime (978 - 1) = 7703 := by
  rw [show 978 - 1 = Nat.count Nat.Prime 7703 from NthCert.count_978.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7703 (by decide)).mp (by decide +kernel))

theorem nth_984 : Nat.nth Nat.Prime (984 - 1) = 7757 := by
  rw [show 984 - 1 = Nat.count Nat.Prime 7757 from NthCert.count_984.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7757 (by decide)).mp (by decide +kernel))

theorem nth_1050 : Nat.nth Nat.Prime (1050 - 1) = 8387 := by
  rw [show 1050 - 1 = Nat.count Nat.Prime 8387 from NthCert.count_1050.symm]
  exact Nat.nth_count ((NthCert.isP_iff 8387 (by decide)).mp (by decide +kernel))

theorem nth_1064 : Nat.nth Nat.Prime (1064 - 1) = 8537 := by
  rw [show 1064 - 1 = Nat.count Nat.Prime 8537 from NthCert.count_1064.symm]
  exact Nat.nth_count ((NthCert.isP_iff 8537 (by decide)).mp (by decide +kernel))

theorem nth_1110 : Nat.nth Nat.Prime (1110 - 1) = 8929 := by
  rw [show 1110 - 1 = Nat.count Nat.Prime 8929 from NthCert.count_1110.symm]
  exact Nat.nth_count ((NthCert.isP_iff 8929 (by decide)).mp (by decide +kernel))

theorem nth_1152 : Nat.nth Nat.Prime (1152 - 1) = 9311 := by
  rw [show 1152 - 1 = Nat.count Nat.Prime 9311 from NthCert.count_1152.symm]
  exact Nat.nth_count ((NthCert.isP_iff 9311 (by decide)).mp (by decide +kernel))

theorem nth_1154 : Nat.nth Nat.Prime (1154 - 1) = 9323 := by
  rw [show 1154 - 1 = Nat.count Nat.Prime 9323 from NthCert.count_1154.symm]
  exact Nat.nth_count ((NthCert.isP_iff 9323 (by decide)).mp (by decide +kernel))

theorem nth_1182 : Nat.nth Nat.Prime (1182 - 1) = 9547 := by
  rw [show 1182 - 1 = Nat.count Nat.Prime 9547 from NthCert.count_1182.symm]
  exact Nat.nth_count ((NthCert.isP_iff 9547 (by decide)).mp (by decide +kernel))

theorem nth_1238 : Nat.nth Nat.Prime (1238 - 1) = 10091 := by
  rw [show 1238 - 1 = Nat.count Nat.Prime 10091 from NthCert.count_1238.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10091 (by decide)).mp (by decide +kernel))

theorem nth_1278 : Nat.nth Nat.Prime (1278 - 1) = 10453 := by
  rw [show 1278 - 1 = Nat.count Nat.Prime 10453 from NthCert.count_1278.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10453 (by decide)).mp (by decide +kernel))

theorem nth_1284 : Nat.nth Nat.Prime (1284 - 1) = 10499 := by
  rw [show 1284 - 1 = Nat.count Nat.Prime 10499 from NthCert.count_1284.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10499 (by decide)).mp (by decide +kernel))

theorem nth_1302 : Nat.nth Nat.Prime (1302 - 1) = 10667 := by
  rw [show 1302 - 1 = Nat.count Nat.Prime 10667 from NthCert.count_1302.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10667 (by decide)).mp (by decide +kernel))

theorem nth_1308 : Nat.nth Nat.Prime (1308 - 1) = 10729 := by
  rw [show 1308 - 1 = Nat.count Nat.Prime 10729 from NthCert.count_1308.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10729 (by decide)).mp (by decide +kernel))

theorem nth_1374 : Nat.nth Nat.Prime (1374 - 1) = 11383 := by
  rw [show 1374 - 1 = Nat.count Nat.Prime 11383 from NthCert.count_1374.symm]
  exact Nat.nth_count ((NthCert.isP_iff 11383 (by decide)).mp (by decide +kernel))

theorem nth_1410 : Nat.nth Nat.Prime (1410 - 1) = 11777 := by
  rw [show 1410 - 1 = Nat.count Nat.Prime 11777 from NthCert.count_1410.symm]
  exact Nat.nth_count ((NthCert.isP_iff 11777 (by decide)).mp (by decide +kernel))

theorem nth_1440 : Nat.nth Nat.Prime (1440 - 1) = 12011 := by
  rw [show 1440 - 1 = Nat.count Nat.Prime 12011 from NthCert.count_1440.symm]
  exact Nat.nth_count ((NthCert.isP_iff 12011 (by decide)).mp (by decide +kernel))

theorem nth_1550 : Nat.nth Nat.Prime (1550 - 1) = 13007 := by
  rw [show 1550 - 1 = Nat.count Nat.Prime 13007 from NthCert.count_1550.symm]
  exact Nat.nth_count ((NthCert.isP_iff 13007 (by decide)).mp (by decide +kernel))

theorem nth_1560 : Nat.nth Nat.Prime (1560 - 1) = 13109 := by
  rw [show 1560 - 1 = Nat.count Nat.Prime 13109 from NthCert.count_1560.symm]
  exact Nat.nth_count ((NthCert.isP_iff 13109 (by decide)).mp (by decide +kernel))

theorem nth_1638 : Nat.nth Nat.Prime (1638 - 1) = 13873 := by
  rw [show 1638 - 1 = Nat.count Nat.Prime 13873 from NthCert.count_1638.symm]
  exact Nat.nth_count ((NthCert.isP_iff 13873 (by decide)).mp (by decide +kernel))

theorem nth_1694 : Nat.nth Nat.Prime (1694 - 1) = 14447 := by
  rw [show 1694 - 1 = Nat.count Nat.Prime 14447 from NthCert.count_1694.symm]
  exact Nat.nth_count ((NthCert.isP_iff 14447 (by decide)).mp (by decide +kernel))

theorem nth_1698 : Nat.nth Nat.Prime (1698 - 1) = 14489 := by
  rw [show 1698 - 1 = Nat.count Nat.Prime 14489 from NthCert.count_1698.symm]
  exact Nat.nth_count ((NthCert.isP_iff 14489 (by decide)).mp (by decide +kernel))

theorem nth_1778 : Nat.nth Nat.Prime (1778 - 1) = 15233 := by
  rw [show 1778 - 1 = Nat.count Nat.Prime 15233 from NthCert.count_1778.symm]
  exact Nat.nth_count ((NthCert.isP_iff 15233 (by decide)).mp (by decide +kernel))

theorem nth_1824 : Nat.nth Nat.Prime (1824 - 1) = 15643 := by
  rw [show 1824 - 1 = Nat.count Nat.Prime 15643 from NthCert.count_1824.symm]
  exact Nat.nth_count ((NthCert.isP_iff 15643 (by decide)).mp (by decide +kernel))

theorem nth_1848 : Nat.nth Nat.Prime (1848 - 1) = 15859 := by
  rw [show 1848 - 1 = Nat.count Nat.Prime 15859 from NthCert.count_1848.symm]
  exact Nat.nth_count ((NthCert.isP_iff 15859 (by decide)).mp (by decide +kernel))

theorem nth_1872 : Nat.nth Nat.Prime (1872 - 1) = 16087 := by
  rw [show 1872 - 1 = Nat.count Nat.Prime 16087 from NthCert.count_1872.symm]
  exact Nat.nth_count ((NthCert.isP_iff 16087 (by decide)).mp (by decide +kernel))

theorem nth_1874 : Nat.nth Nat.Prime (1874 - 1) = 16097 := by
  rw [show 1874 - 1 = Nat.count Nat.Prime 16097 from NthCert.count_1874.symm]
  exact Nat.nth_count ((NthCert.isP_iff 16097 (by decide)).mp (by decide +kernel))

theorem nth_1914 : Nat.nth Nat.Prime (1914 - 1) = 16529 := by
  rw [show 1914 - 1 = Nat.count Nat.Prime 16529 from NthCert.count_1914.symm]
  exact Nat.nth_count ((NthCert.isP_iff 16529 (by decide)).mp (by decide +kernel))

theorem nth_1998 : Nat.nth Nat.Prime (1998 - 1) = 17383 := by
  rw [show 1998 - 1 = Nat.count Nat.Prime 17383 from NthCert.count_1998.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17383 (by decide)).mp (by decide +kernel))

theorem nth_2004 : Nat.nth Nat.Prime (2004 - 1) = 17419 := by
  rw [show 2004 - 1 = Nat.count Nat.Prime 17419 from NthCert.count_2004.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17419 (by decide)).mp (by decide +kernel))

theorem nth_2012 : Nat.nth Nat.Prime (2012 - 1) = 17489 := by
  rw [show 2012 - 1 = Nat.count Nat.Prime 17489 from NthCert.count_2012.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17489 (by decide)).mp (by decide +kernel))

theorem nth_2030 : Nat.nth Nat.Prime (2030 - 1) = 17669 := by
  rw [show 2030 - 1 = Nat.count Nat.Prime 17669 from NthCert.count_2030.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17669 (by decide)).mp (by decide +kernel))

theorem nth_2070 : Nat.nth Nat.Prime (2070 - 1) = 18059 := by
  rw [show 2070 - 1 = Nat.count Nat.Prime 18059 from NthCert.count_2070.symm]
  exact Nat.nth_count ((NthCert.isP_iff 18059 (by decide)).mp (by decide +kernel))

theorem nth_2090 : Nat.nth Nat.Prime (2090 - 1) = 18233 := by
  rw [show 2090 - 1 = Nat.count Nat.Prime 18233 from NthCert.count_2090.symm]
  exact Nat.nth_count ((NthCert.isP_iff 18233 (by decide)).mp (by decide +kernel))

theorem nth_2112 : Nat.nth Nat.Prime (2112 - 1) = 18439 := by
  rw [show 2112 - 1 = Nat.count Nat.Prime 18439 from NthCert.count_2112.symm]
  exact Nat.nth_count ((NthCert.isP_iff 18439 (by decide)).mp (by decide +kernel))

theorem nth_2162 : Nat.nth Nat.Prime (2162 - 1) = 19031 := by
  rw [show 2162 - 1 = Nat.count Nat.Prime 19031 from NthCert.count_2162.symm]
  exact Nat.nth_count ((NthCert.isP_iff 19031 (by decide)).mp (by decide +kernel))

theorem nth_2252 : Nat.nth Nat.Prime (2252 - 1) = 19919 := by
  rw [show 2252 - 1 = Nat.count Nat.Prime 19919 from NthCert.count_2252.symm]
  exact Nat.nth_count ((NthCert.isP_iff 19919 (by decide)).mp (by decide +kernel))

theorem nth_2342 : Nat.nth Nat.Prime (2342 - 1) = 20789 := by
  rw [show 2342 - 1 = Nat.count Nat.Prime 20789 from NthCert.count_2342.symm]
  exact Nat.nth_count ((NthCert.isP_iff 20789 (by decide)).mp (by decide +kernel))

theorem nth_2348 : Nat.nth Nat.Prime (2348 - 1) = 20879 := by
  rw [show 2348 - 1 = Nat.count Nat.Prime 20879 from NthCert.count_2348.symm]
  exact Nat.nth_count ((NthCert.isP_iff 20879 (by decide)).mp (by decide +kernel))

theorem nth_2358 : Nat.nth Nat.Prime (2358 - 1) = 20963 := by
  rw [show 2358 - 1 = Nat.count Nat.Prime 20963 from NthCert.count_2358.symm]
  exact Nat.nth_count ((NthCert.isP_iff 20963 (by decide)).mp (by decide +kernel))

theorem nth_2372 : Nat.nth Nat.Prime (2372 - 1) = 21101 := by
  rw [show 2372 - 1 = Nat.count Nat.Prime 21101 from NthCert.count_2372.symm]
  exact Nat.nth_count ((NthCert.isP_iff 21101 (by decide)).mp (by decide +kernel))

theorem nth_2412 : Nat.nth Nat.Prime (2412 - 1) = 21499 := by
  rw [show 2412 - 1 = Nat.count Nat.Prime 21499 from NthCert.count_2412.symm]
  exact Nat.nth_count ((NthCert.isP_iff 21499 (by decide)).mp (by decide +kernel))

theorem nth_2468 : Nat.nth Nat.Prime (2468 - 1) = 22031 := by
  rw [show 2468 - 1 = Nat.count Nat.Prime 22031 from NthCert.count_2468.symm]
  exact Nat.nth_count ((NthCert.isP_iff 22031 (by decide)).mp (by decide +kernel))

theorem nth_2474 : Nat.nth Nat.Prime (2474 - 1) = 22073 := by
  rw [show 2474 - 1 = Nat.count Nat.Prime 22073 from NthCert.count_2474.symm]
  exact Nat.nth_count ((NthCert.isP_iff 22073 (by decide)).mp (by decide +kernel))

theorem nth_2550 : Nat.nth Nat.Prime (2550 - 1) = 22817 := by
  rw [show 2550 - 1 = Nat.count Nat.Prime 22817 from NthCert.count_2550.symm]
  exact Nat.nth_count ((NthCert.isP_iff 22817 (by decide)).mp (by decide +kernel))

theorem nth_2552 : Nat.nth Nat.Prime (2552 - 1) = 22859 := by
  rw [show 2552 - 1 = Nat.count Nat.Prime 22859 from NthCert.count_2552.symm]
  exact Nat.nth_count ((NthCert.isP_iff 22859 (by decide)).mp (by decide +kernel))

theorem nth_2580 : Nat.nth Nat.Prime (2580 - 1) = 23099 := by
  rw [show 2580 - 1 = Nat.count Nat.Prime 23099 from NthCert.count_2580.symm]
  exact Nat.nth_count ((NthCert.isP_iff 23099 (by decide)).mp (by decide +kernel))

theorem nth_2592 : Nat.nth Nat.Prime (2592 - 1) = 23227 := by
  rw [show 2592 - 1 = Nat.count Nat.Prime 23227 from NthCert.count_2592.symm]
  exact Nat.nth_count ((NthCert.isP_iff 23227 (by decide)).mp (by decide +kernel))

theorem nth_2622 : Nat.nth Nat.Prime (2622 - 1) = 23567 := by
  rw [show 2622 - 1 = Nat.count Nat.Prime 23567 from NthCert.count_2622.symm]
  exact Nat.nth_count ((NthCert.isP_iff 23567 (by decide)).mp (by decide +kernel))

theorem nth_2700 : Nat.nth Nat.Prime (2700 - 1) = 24281 := by
  rw [show 2700 - 1 = Nat.count Nat.Prime 24281 from NthCert.count_2700.symm]
  exact Nat.nth_count ((NthCert.isP_iff 24281 (by decide)).mp (by decide +kernel))

theorem nth_2732 : Nat.nth Nat.Prime (2732 - 1) = 24677 := by
  rw [show 2732 - 1 = Nat.count Nat.Prime 24677 from NthCert.count_2732.symm]
  exact Nat.nth_count ((NthCert.isP_iff 24677 (by decide)).mp (by decide +kernel))

theorem nth_2754 : Nat.nth Nat.Prime (2754 - 1) = 24919 := by
  rw [show 2754 - 1 = Nat.count Nat.Prime 24919 from NthCert.count_2754.symm]
  exact Nat.nth_count ((NthCert.isP_iff 24919 (by decide)).mp (by decide +kernel))

theorem nth_2778 : Nat.nth Nat.Prime (2778 - 1) = 25169 := by
  rw [show 2778 - 1 = Nat.count Nat.Prime 25169 from NthCert.count_2778.symm]
  exact Nat.nth_count ((NthCert.isP_iff 25169 (by decide)).mp (by decide +kernel))

theorem nth_2862 : Nat.nth Nat.Prime (2862 - 1) = 26017 := by
  rw [show 2862 - 1 = Nat.count Nat.Prime 26017 from NthCert.count_2862.symm]
  exact Nat.nth_count ((NthCert.isP_iff 26017 (by decide)).mp (by decide +kernel))

theorem nth_2940 : Nat.nth Nat.Prime (2940 - 1) = 26801 := by
  rw [show 2940 - 1 = Nat.count Nat.Prime 26801 from NthCert.count_2940.symm]
  exact Nat.nth_count ((NthCert.isP_iff 26801 (by decide)).mp (by decide +kernel))

theorem nth_2954 : Nat.nth Nat.Prime (2954 - 1) = 26927 := by
  rw [show 2954 - 1 = Nat.count Nat.Prime 26927 from NthCert.count_2954.symm]
  exact Nat.nth_count ((NthCert.isP_iff 26927 (by decide)).mp (by decide +kernel))

theorem nth_2958 : Nat.nth Nat.Prime (2958 - 1) = 26959 := by
  rw [show 2958 - 1 = Nat.count Nat.Prime 26959 from NthCert.count_2958.symm]
  exact Nat.nth_count ((NthCert.isP_iff 26959 (by decide)).mp (by decide +kernel))

theorem nth_2970 : Nat.nth Nat.Prime (2970 - 1) = 27077 := by
  rw [show 2970 - 1 = Nat.count Nat.Prime 27077 from NthCert.count_2970.symm]
  exact Nat.nth_count ((NthCert.isP_iff 27077 (by decide)).mp (by decide +kernel))

theorem nth_3000 : Nat.nth Nat.Prime (3000 - 1) = 27449 := by
  rw [show 3000 - 1 = Nat.count Nat.Prime 27449 from NthCert.count_3000.symm]
  exact Nat.nth_count ((NthCert.isP_iff 27449 (by decide)).mp (by decide +kernel))

theorem nth_3042 : Nat.nth Nat.Prime (3042 - 1) = 27851 := by
  rw [show 3042 - 1 = Nat.count Nat.Prime 27851 from NthCert.count_3042.symm]
  exact Nat.nth_count ((NthCert.isP_iff 27851 (by decide)).mp (by decide +kernel))

theorem nth_3084 : Nat.nth Nat.Prime (3084 - 1) = 28309 := by
  rw [show 3084 - 1 = Nat.count Nat.Prime 28309 from NthCert.count_3084.symm]
  exact Nat.nth_count ((NthCert.isP_iff 28309 (by decide)).mp (by decide +kernel))

theorem nth_3120 : Nat.nth Nat.Prime (3120 - 1) = 28649 := by
  rw [show 3120 - 1 = Nat.count Nat.Prime 28649 from NthCert.count_3120.symm]
  exact Nat.nth_count ((NthCert.isP_iff 28649 (by decide)).mp (by decide +kernel))

theorem nth_3192 : Nat.nth Nat.Prime (3192 - 1) = 29387 := by
  rw [show 3192 - 1 = Nat.count Nat.Prime 29387 from NthCert.count_3192.symm]
  exact Nat.nth_count ((NthCert.isP_iff 29387 (by decide)).mp (by decide +kernel))

theorem nth_3210 : Nat.nth Nat.Prime (3210 - 1) = 29573 := by
  rw [show 3210 - 1 = Nat.count Nat.Prime 29573 from NthCert.count_3210.symm]
  exact Nat.nth_count ((NthCert.isP_iff 29573 (by decide)).mp (by decide +kernel))

theorem nth_3222 : Nat.nth Nat.Prime (3222 - 1) = 29717 := by
  rw [show 3222 - 1 = Nat.count Nat.Prime 29717 from NthCert.count_3222.symm]
  exact Nat.nth_count ((NthCert.isP_iff 29717 (by decide)).mp (by decide +kernel))

theorem nth_3230 : Nat.nth Nat.Prime (3230 - 1) = 29819 := by
  rw [show 3230 - 1 = Nat.count Nat.Prime 29819 from NthCert.count_3230.symm]
  exact Nat.nth_count ((NthCert.isP_iff 29819 (by decide)).mp (by decide +kernel))

theorem nth_3258 : Nat.nth Nat.Prime (3258 - 1) = 30119 := by
  rw [show 3258 - 1 = Nat.count Nat.Prime 30119 from NthCert.count_3258.symm]
  exact Nat.nth_count ((NthCert.isP_iff 30119 (by decide)).mp (by decide +kernel))

theorem nth_3320 : Nat.nth Nat.Prime (3320 - 1) = 30803 := by
  rw [show 3320 - 1 = Nat.count Nat.Prime 30803 from NthCert.count_3320.symm]
  exact Nat.nth_count ((NthCert.isP_iff 30803 (by decide)).mp (by decide +kernel))

theorem nth_3360 : Nat.nth Nat.Prime (3360 - 1) = 31183 := by
  rw [show 3360 - 1 = Nat.count Nat.Prime 31183 from NthCert.count_3360.symm]
  exact Nat.nth_count ((NthCert.isP_iff 31183 (by decide)).mp (by decide +kernel))

theorem nth_3462 : Nat.nth Nat.Prime (3462 - 1) = 32297 := by
  rw [show 3462 - 1 = Nat.count Nat.Prime 32297 from NthCert.count_3462.symm]
  exact Nat.nth_count ((NthCert.isP_iff 32297 (by decide)).mp (by decide +kernel))

theorem nth_3500 : Nat.nth Nat.Prime (3500 - 1) = 32609 := by
  rw [show 3500 - 1 = Nat.count Nat.Prime 32609 from NthCert.count_3500.symm]
  exact Nat.nth_count ((NthCert.isP_iff 32609 (by decide)).mp (by decide +kernel))

theorem nth_3518 : Nat.nth Nat.Prime (3518 - 1) = 32801 := by
  rw [show 3518 - 1 = Nat.count Nat.Prime 32801 from NthCert.count_3518.symm]
  exact Nat.nth_count ((NthCert.isP_iff 32801 (by decide)).mp (by decide +kernel))

theorem nth_3530 : Nat.nth Nat.Prime (3530 - 1) = 32939 := by
  rw [show 3530 - 1 = Nat.count Nat.Prime 32939 from NthCert.count_3530.symm]
  exact Nat.nth_count ((NthCert.isP_iff 32939 (by decide)).mp (by decide +kernel))

theorem nth_3540 : Nat.nth Nat.Prime (3540 - 1) = 33023 := by
  rw [show 3540 - 1 = Nat.count Nat.Prime 33023 from NthCert.count_3540.symm]
  exact Nat.nth_count ((NthCert.isP_iff 33023 (by decide)).mp (by decide +kernel))

theorem nth_3594 : Nat.nth Nat.Prime (3594 - 1) = 33577 := by
  rw [show 3594 - 1 = Nat.count Nat.Prime 33577 from NthCert.count_3594.symm]
  exact Nat.nth_count ((NthCert.isP_iff 33577 (by decide)).mp (by decide +kernel))

theorem nth_3710 : Nat.nth Nat.Prime (3710 - 1) = 34739 := by
  rw [show 3710 - 1 = Nat.count Nat.Prime 34739 from NthCert.count_3710.symm]
  exact Nat.nth_count ((NthCert.isP_iff 34739 (by decide)).mp (by decide +kernel))

theorem nth_3720 : Nat.nth Nat.Prime (3720 - 1) = 34847 := by
  rw [show 3720 - 1 = Nat.count Nat.Prime 34847 from NthCert.count_3720.symm]
  exact Nat.nth_count ((NthCert.isP_iff 34847 (by decide)).mp (by decide +kernel))

theorem nth_3762 : Nat.nth Nat.Prime (3762 - 1) = 35317 := by
  rw [show 3762 - 1 = Nat.count Nat.Prime 35317 from NthCert.count_3762.symm]
  exact Nat.nth_count ((NthCert.isP_iff 35317 (by decide)).mp (by decide +kernel))

theorem nth_3804 : Nat.nth Nat.Prime (3804 - 1) = 35803 := by
  rw [show 3804 - 1 = Nat.count Nat.Prime 35803 from NthCert.count_3804.symm]
  exact Nat.nth_count ((NthCert.isP_iff 35803 (by decide)).mp (by decide +kernel))

theorem nth_3848 : Nat.nth Nat.Prime (3848 - 1) = 36263 := by
  rw [show 3848 - 1 = Nat.count Nat.Prime 36263 from NthCert.count_3848.symm]
  exact Nat.nth_count ((NthCert.isP_iff 36263 (by decide)).mp (by decide +kernel))

theorem nth_3852 : Nat.nth Nat.Prime (3852 - 1) = 36299 := by
  rw [show 3852 - 1 = Nat.count Nat.Prime 36299 from NthCert.count_3852.symm]
  exact Nat.nth_count ((NthCert.isP_iff 36299 (by decide)).mp (by decide +kernel))

theorem nth_3918 : Nat.nth Nat.Prime (3918 - 1) = 36931 := by
  rw [show 3918 - 1 = Nat.count Nat.Prime 36931 from NthCert.count_3918.symm]
  exact Nat.nth_count ((NthCert.isP_iff 36931 (by decide)).mp (by decide +kernel))

theorem nth_3920 : Nat.nth Nat.Prime (3920 - 1) = 36947 := by
  rw [show 3920 - 1 = Nat.count Nat.Prime 36947 from NthCert.count_3920.symm]
  exact Nat.nth_count ((NthCert.isP_iff 36947 (by decide)).mp (by decide +kernel))

theorem nth_3924 : Nat.nth Nat.Prime (3924 - 1) = 37003 := by
  rw [show 3924 - 1 = Nat.count Nat.Prime 37003 from NthCert.count_3924.symm]
  exact Nat.nth_count ((NthCert.isP_iff 37003 (by decide)).mp (by decide +kernel))

theorem nth_4002 : Nat.nth Nat.Prime (4002 - 1) = 37847 := by
  rw [show 4002 - 1 = Nat.count Nat.Prime 37847 from NthCert.count_4002.symm]
  exact Nat.nth_count ((NthCert.isP_iff 37847 (by decide)).mp (by decide +kernel))

theorem nth_4080 : Nat.nth Nat.Prime (4080 - 1) = 38713 := by
  rw [show 4080 - 1 = Nat.count Nat.Prime 38713 from NthCert.count_4080.symm]
  exact Nat.nth_count ((NthCert.isP_iff 38713 (by decide)).mp (by decide +kernel))

theorem nth_4112 : Nat.nth Nat.Prime (4112 - 1) = 39047 := by
  rw [show 4112 - 1 = Nat.count Nat.Prime 39047 from NthCert.count_4112.symm]
  exact Nat.nth_count ((NthCert.isP_iff 39047 (by decide)).mp (by decide +kernel))

theorem nth_4158 : Nat.nth Nat.Prime (4158 - 1) = 39511 := by
  rw [show 4158 - 1 = Nat.count Nat.Prime 39511 from NthCert.count_4158.symm]
  exact Nat.nth_count ((NthCert.isP_iff 39511 (by decide)).mp (by decide +kernel))

theorem nth_4218 : Nat.nth Nat.Prime (4218 - 1) = 40153 := by
  rw [show 4218 - 1 = Nat.count Nat.Prime 40153 from NthCert.count_4218.symm]
  exact Nat.nth_count ((NthCert.isP_iff 40153 (by decide)).mp (by decide +kernel))

theorem nth_4220 : Nat.nth Nat.Prime (4220 - 1) = 40169 := by
  rw [show 4220 - 1 = Nat.count Nat.Prime 40169 from NthCert.count_4220.symm]
  exact Nat.nth_count ((NthCert.isP_iff 40169 (by decide)).mp (by decide +kernel))

theorem nth_4262 : Nat.nth Nat.Prime (4262 - 1) = 40697 := by
  rw [show 4262 - 1 = Nat.count Nat.Prime 40697 from NthCert.count_4262.symm]
  exact Nat.nth_count ((NthCert.isP_iff 40697 (by decide)).mp (by decide +kernel))

theorem nth_4290 : Nat.nth Nat.Prime (4290 - 1) = 40973 := by
  rw [show 4290 - 1 = Nat.count Nat.Prime 40973 from NthCert.count_4290.symm]
  exact Nat.nth_count ((NthCert.isP_iff 40973 (by decide)).mp (by decide +kernel))

theorem nth_4338 : Nat.nth Nat.Prime (4338 - 1) = 41479 := by
  rw [show 4338 - 1 = Nat.count Nat.Prime 41479 from NthCert.count_4338.symm]
  exact Nat.nth_count ((NthCert.isP_iff 41479 (by decide)).mp (by decide +kernel))

theorem nth_4350 : Nat.nth Nat.Prime (4350 - 1) = 41603 := by
  rw [show 4350 - 1 = Nat.count Nat.Prime 41603 from NthCert.count_4350.symm]
  exact Nat.nth_count ((NthCert.isP_iff 41603 (by decide)).mp (by decide +kernel))

theorem nth_4364 : Nat.nth Nat.Prime (4364 - 1) = 41729 := by
  rw [show 4364 - 1 = Nat.count Nat.Prime 41729 from NthCert.count_4364.symm]
  exact Nat.nth_count ((NthCert.isP_iff 41729 (by decide)).mp (by decide +kernel))

theorem nth_4424 : Nat.nth Nat.Prime (4424 - 1) = 42323 := by
  rw [show 4424 - 1 = Nat.count Nat.Prime 42323 from NthCert.count_4424.symm]
  exact Nat.nth_count ((NthCert.isP_iff 42323 (by decide)).mp (by decide +kernel))

theorem nth_4448 : Nat.nth Nat.Prime (4448 - 1) = 42509 := by
  rw [show 4448 - 1 = Nat.count Nat.Prime 42509 from NthCert.count_4448.symm]
  exact Nat.nth_count ((NthCert.isP_iff 42509 (by decide)).mp (by decide +kernel))

theorem nth_4518 : Nat.nth Nat.Prime (4518 - 1) = 43291 := by
  rw [show 4518 - 1 = Nat.count Nat.Prime 43291 from NthCert.count_4518.symm]
  exact Nat.nth_count ((NthCert.isP_iff 43291 (by decide)).mp (by decide +kernel))

theorem nth_4638 : Nat.nth Nat.Prime (4638 - 1) = 44623 := by
  rw [show 4638 - 1 = Nat.count Nat.Prime 44623 from NthCert.count_4638.symm]
  exact Nat.nth_count ((NthCert.isP_iff 44623 (by decide)).mp (by decide +kernel))

theorem nth_4862 : Nat.nth Nat.Prime (4862 - 1) = 47129 := by
  rw [show 4862 - 1 = Nat.count Nat.Prime 47129 from NthCert.count_4862.symm]
  exact Nat.nth_count ((NthCert.isP_iff 47129 (by decide)).mp (by decide +kernel))

theorem nth_5000 : Nat.nth Nat.Prime (5000 - 1) = 48611 := by
  rw [show 5000 - 1 = Nat.count Nat.Prime 48611 from NthCert.count_5000.symm]
  exact Nat.nth_count ((NthCert.isP_iff 48611 (by decide)).mp (by decide +kernel))

theorem nth_5024 : Nat.nth Nat.Prime (5024 - 1) = 48857 := by
  rw [show 5024 - 1 = Nat.count Nat.Prime 48857 from NthCert.count_5024.symm]
  exact Nat.nth_count ((NthCert.isP_iff 48857 (by decide)).mp (by decide +kernel))

end OMA.A234694CheckedRange


namespace OMA.A234694CheckedRange

def innerValue : ℕ → ℕ
  | 1 => 2
  | 3 => 5
  | 4 => 7
  | 5 => 11
  | 6 => 13
  | 7 => 17
  | 8 => 19
  | 9 => 23
  | 10 => 29
  | 11 => 31
  | 12 => 37
  | 13 => 41
  | 14 => 43
  | 15 => 47
  | 16 => 53
  | 17 => 59
  | 18 => 61
  | 19 => 67
  | 20 => 71
  | 21 => 73
  | 22 => 79
  | 23 => 83
  | 24 => 89
  | 25 => 97
  | 26 => 101
  | 27 => 103
  | 28 => 107
  | 29 => 109
  | 30 => 113
  | 31 => 127
  | 32 => 131
  | 33 => 137
  | 34 => 139
  | 35 => 149
  | 36 => 151
  | 37 => 157
  | 38 => 163
  | 39 => 167
  | 40 => 173
  | 41 => 179
  | 42 => 181
  | 43 => 191
  | 44 => 193
  | 45 => 197
  | 46 => 199
  | 47 => 211
  | 48 => 223
  | 49 => 227
  | 50 => 229
  | 51 => 233
  | 52 => 239
  | 53 => 241
  | 54 => 251
  | 55 => 257
  | 56 => 263
  | 57 => 269
  | 58 => 271
  | 59 => 277
  | 60 => 281
  | 61 => 283
  | 62 => 293
  | 63 => 307
  | 64 => 311
  | 65 => 313
  | 66 => 317
  | 67 => 331
  | 68 => 337
  | 69 => 347
  | 70 => 349
  | 71 => 353
  | 72 => 359
  | 73 => 367
  | 74 => 373
  | 75 => 379
  | 76 => 383
  | 77 => 389
  | 78 => 397
  | 79 => 401
  | 80 => 409
  | 81 => 419
  | 82 => 421
  | 83 => 431
  | 84 => 433
  | 85 => 439
  | 86 => 443
  | 87 => 449
  | 88 => 457
  | 89 => 461
  | 90 => 463
  | 91 => 467
  | 92 => 479
  | 93 => 487
  | 94 => 491
  | 95 => 499
  | 96 => 503
  | 97 => 509
  | 98 => 521
  | 99 => 523
  | 100 => 541
  | 101 => 547
  | 102 => 557
  | 103 => 563
  | 104 => 569
  | 105 => 571
  | 106 => 577
  | 107 => 587
  | 108 => 593
  | 109 => 599
  | 110 => 601
  | 111 => 607
  | 112 => 613
  | 113 => 617
  | 114 => 619
  | 115 => 631
  | 116 => 641
  | 117 => 643
  | 118 => 647
  | 119 => 653
  | 120 => 659
  | 121 => 661
  | 122 => 673
  | 123 => 677
  | 124 => 683
  | 126 => 701
  | 127 => 709
  | 128 => 719
  | 129 => 727
  | 131 => 739
  | 132 => 743
  | 133 => 751
  | 134 => 757
  | 135 => 761
  | 136 => 769
  | 141 => 811
  | 143 => 823
  | 144 => 827
  | 145 => 829
  | 147 => 853
  | 148 => 857
  | 149 => 859
  | 150 => 863
  | 151 => 877
  | 153 => 883
  | 155 => 907
  | 156 => 911
  | 158 => 929
  | 159 => 937
  | 160 => 941
  | 161 => 947
  | 162 => 953
  | 163 => 967
  | 166 => 983
  | 167 => 991
  | 170 => 1013
  | 171 => 1019
  | 176 => 1049
  | 188 => 1123
  | 189 => 1129
  | 190 => 1151
  | 191 => 1153
  | 192 => 1163
  | 193 => 1171
  | 198 => 1213
  | 203 => 1237
  | 204 => 1249
  | 212 => 1301
  | 227 => 1433
  | 241 => 1523
  | 260 => 1657
  | 285 => 1867
  | _ => 0

def innerSupported : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 131, 132, 133, 134, 135, 136, 141, 143, 144, 145, 147, 148, 149, 150, 151, 153, 155, 156, 158, 159, 160, 161, 162, 163, 166, 167, 170, 171, 176, 188, 189, 190, 191, 192, 193, 198, 203, 204, 212, 227, 241, 260, 285]

def outerSupported : List ℕ := [18, 24, 32, 42, 48, 72, 98, 102, 104, 108, 114, 150, 152, 158, 180, 200, 228, 270, 282, 312, 350, 384, 410, 420, 434, 450, 458, 462, 492, 504, 510, 522, 564, 572, 588, 594, 600, 618, 720, 740, 744, 762, 774, 828, 858, 884, 972, 978, 984, 1050, 1064, 1110, 1152, 1154, 1182, 1238, 1278, 1284, 1302, 1308, 1374, 1410, 1440, 1550, 1560, 1638, 1694, 1698, 1778, 1824, 1848, 1872, 1874, 1914, 1998, 2004, 2012, 2030, 2070, 2090, 2112, 2162, 2252, 2342, 2348, 2358, 2372, 2412, 2468, 2474, 2550, 2552, 2580, 2592, 2622, 2700, 2732, 2754, 2778, 2862, 2940, 2954, 2958, 2970, 3000, 3042, 3084, 3120, 3192, 3210, 3222, 3230, 3258, 3320, 3360, 3462, 3500, 3518, 3530, 3540, 3594, 3710, 3720, 3762, 3804, 3848, 3852, 3918, 3920, 3924, 4002, 4080, 4112, 4158, 4218, 4220, 4262, 4290, 4338, 4350, 4364, 4424, 4448, 4518, 4638, 4862, 5000, 5024]

def goodB (n j : ℕ) : Bool :=
  decide (0 < j ∧ j < n ∧ j ∈ innerSupported ∧
    n - j + innerValue j ∈ outerSupported)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem innerValue_correct (j : ℕ) (hj : j ∈ innerSupported) :
    Nat.nth Nat.Prime (j - 1) = innerValue j := by
  simp only [innerSupported, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nth_1
  · exact nth_3
  · exact nth_4
  · exact nth_5
  · exact nth_6
  · exact nth_7
  · exact nth_8
  · exact nth_9
  · exact nth_10
  · exact nth_11
  · exact nth_12
  · exact nth_13
  · exact nth_14
  · exact nth_15
  · exact nth_16
  · exact nth_17
  · exact nth_18
  · exact nth_19
  · exact nth_20
  · exact nth_21
  · exact nth_22
  · exact nth_23
  · exact nth_24
  · exact nth_25
  · exact nth_26
  · exact nth_27
  · exact nth_28
  · exact nth_29
  · exact nth_30
  · exact nth_31
  · exact nth_32
  · exact nth_33
  · exact nth_34
  · exact nth_35
  · exact nth_36
  · exact nth_37
  · exact nth_38
  · exact nth_39
  · exact nth_40
  · exact nth_41
  · exact nth_42
  · exact nth_43
  · exact nth_44
  · exact nth_45
  · exact nth_46
  · exact nth_47
  · exact nth_48
  · exact nth_49
  · exact nth_50
  · exact nth_51
  · exact nth_52
  · exact nth_53
  · exact nth_54
  · exact nth_55
  · exact nth_56
  · exact nth_57
  · exact nth_58
  · exact nth_59
  · exact nth_60
  · exact nth_61
  · exact nth_62
  · exact nth_63
  · exact nth_64
  · exact nth_65
  · exact nth_66
  · exact nth_67
  · exact nth_68
  · exact nth_69
  · exact nth_70
  · exact nth_71
  · exact nth_72
  · exact nth_73
  · exact nth_74
  · exact nth_75
  · exact nth_76
  · exact nth_77
  · exact nth_78
  · exact nth_79
  · exact nth_80
  · exact nth_81
  · exact nth_82
  · exact nth_83
  · exact nth_84
  · exact nth_85
  · exact nth_86
  · exact nth_87
  · exact nth_88
  · exact nth_89
  · exact nth_90
  · exact nth_91
  · exact nth_92
  · exact nth_93
  · exact nth_94
  · exact nth_95
  · exact nth_96
  · exact nth_97
  · exact nth_98
  · exact nth_99
  · exact nth_100
  · exact nth_101
  · exact nth_102
  · exact nth_103
  · exact nth_104
  · exact nth_105
  · exact nth_106
  · exact nth_107
  · exact nth_108
  · exact nth_109
  · exact nth_110
  · exact nth_111
  · exact nth_112
  · exact nth_113
  · exact nth_114
  · exact nth_115
  · exact nth_116
  · exact nth_117
  · exact nth_118
  · exact nth_119
  · exact nth_120
  · exact nth_121
  · exact nth_122
  · exact nth_123
  · exact nth_124
  · exact nth_126
  · exact nth_127
  · exact nth_128
  · exact nth_129
  · exact nth_131
  · exact nth_132
  · exact nth_133
  · exact nth_134
  · exact nth_135
  · exact nth_136
  · exact nth_141
  · exact nth_143
  · exact nth_144
  · exact nth_145
  · exact nth_147
  · exact nth_148
  · exact nth_149
  · exact nth_150
  · exact nth_151
  · exact nth_153
  · exact nth_155
  · exact nth_156
  · exact nth_158
  · exact nth_159
  · exact nth_160
  · exact nth_161
  · exact nth_162
  · exact nth_163
  · exact nth_166
  · exact nth_167
  · exact nth_170
  · exact nth_171
  · exact nth_176
  · exact nth_188
  · exact nth_189
  · exact nth_190
  · exact nth_191
  · exact nth_192
  · exact nth_193
  · exact nth_198
  · exact nth_203
  · exact nth_204
  · exact nth_212
  · exact nth_227
  · exact nth_241
  · exact nth_260
  · exact nth_285

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem outer_good (m : ℕ) (hm : m ∈ outerSupported) :
    Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) := by
  simp only [outerSupported, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [nth_18]
    exact ⟨(NthCert.isP_iff (18 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (61 + 18) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_24]
    exact ⟨(NthCert.isP_iff (24 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (89 + 24) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_32]
    exact ⟨(NthCert.isP_iff (32 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (131 + 32) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_42]
    exact ⟨(NthCert.isP_iff (42 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (181 + 42) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_48]
    exact ⟨(NthCert.isP_iff (48 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (223 + 48) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_72]
    exact ⟨(NthCert.isP_iff (72 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (359 + 72) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_98]
    exact ⟨(NthCert.isP_iff (98 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (521 + 98) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_102]
    exact ⟨(NthCert.isP_iff (102 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (557 + 102) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_104]
    exact ⟨(NthCert.isP_iff (104 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (569 + 104) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_108]
    exact ⟨(NthCert.isP_iff (108 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (593 + 108) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_114]
    exact ⟨(NthCert.isP_iff (114 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (619 + 114) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_150]
    exact ⟨(NthCert.isP_iff (150 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (863 + 150) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_152]
    exact ⟨(NthCert.isP_iff (152 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (881 + 152) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_158]
    exact ⟨(NthCert.isP_iff (158 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (929 + 158) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_180]
    exact ⟨(NthCert.isP_iff (180 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (1069 + 180) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_200]
    exact ⟨(NthCert.isP_iff (200 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (1223 + 200) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_228]
    exact ⟨(NthCert.isP_iff (228 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (1439 + 228) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_270]
    exact ⟨(NthCert.isP_iff (270 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (1733 + 270) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_282]
    exact ⟨(NthCert.isP_iff (282 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (1831 + 282) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_312]
    exact ⟨(NthCert.isP_iff (312 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (2069 + 312) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_350]
    exact ⟨(NthCert.isP_iff (350 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (2357 + 350) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_384]
    exact ⟨(NthCert.isP_iff (384 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (2657 + 384) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_410]
    exact ⟨(NthCert.isP_iff (410 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (2819 + 410) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_420]
    exact ⟨(NthCert.isP_iff (420 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (2903 + 420) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_434]
    exact ⟨(NthCert.isP_iff (434 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3023 + 434) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_450]
    exact ⟨(NthCert.isP_iff (450 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3181 + 450) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_458]
    exact ⟨(NthCert.isP_iff (458 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3251 + 458) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_462]
    exact ⟨(NthCert.isP_iff (462 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3271 + 462) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_492]
    exact ⟨(NthCert.isP_iff (492 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3527 + 492) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_504]
    exact ⟨(NthCert.isP_iff (504 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3607 + 504) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_510]
    exact ⟨(NthCert.isP_iff (510 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3643 + 510) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_522]
    exact ⟨(NthCert.isP_iff (522 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (3739 + 522) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_564]
    exact ⟨(NthCert.isP_iff (564 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4093 + 564) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_572]
    exact ⟨(NthCert.isP_iff (572 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4157 + 572) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_588]
    exact ⟨(NthCert.isP_iff (588 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4283 + 588) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_594]
    exact ⟨(NthCert.isP_iff (594 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4349 + 594) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_600]
    exact ⟨(NthCert.isP_iff (600 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4409 + 600) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_618]
    exact ⟨(NthCert.isP_iff (618 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (4561 + 618) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_720]
    exact ⟨(NthCert.isP_iff (720 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (5443 + 720) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_740]
    exact ⟨(NthCert.isP_iff (740 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (5639 + 740) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_744]
    exact ⟨(NthCert.isP_iff (744 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (5653 + 744) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_762]
    exact ⟨(NthCert.isP_iff (762 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (5807 + 762) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_774]
    exact ⟨(NthCert.isP_iff (774 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (5879 + 774) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_828]
    exact ⟨(NthCert.isP_iff (828 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (6359 + 828) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_858]
    exact ⟨(NthCert.isP_iff (858 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (6659 + 858) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_884]
    exact ⟨(NthCert.isP_iff (884 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (6869 + 884) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_972]
    exact ⟨(NthCert.isP_iff (972 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (7669 + 972) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_978]
    exact ⟨(NthCert.isP_iff (978 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (7703 + 978) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_984]
    exact ⟨(NthCert.isP_iff (984 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (7757 + 984) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1050]
    exact ⟨(NthCert.isP_iff (1050 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (8387 + 1050) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1064]
    exact ⟨(NthCert.isP_iff (1064 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (8537 + 1064) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1110]
    exact ⟨(NthCert.isP_iff (1110 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (8929 + 1110) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1152]
    exact ⟨(NthCert.isP_iff (1152 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (9311 + 1152) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1154]
    exact ⟨(NthCert.isP_iff (1154 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (9323 + 1154) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1182]
    exact ⟨(NthCert.isP_iff (1182 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (9547 + 1182) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1238]
    exact ⟨(NthCert.isP_iff (1238 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (10091 + 1238) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1278]
    exact ⟨(NthCert.isP_iff (1278 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (10453 + 1278) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1284]
    exact ⟨(NthCert.isP_iff (1284 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (10499 + 1284) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1302]
    exact ⟨(NthCert.isP_iff (1302 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (10667 + 1302) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1308]
    exact ⟨(NthCert.isP_iff (1308 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (10729 + 1308) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1374]
    exact ⟨(NthCert.isP_iff (1374 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (11383 + 1374) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1410]
    exact ⟨(NthCert.isP_iff (1410 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (11777 + 1410) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1440]
    exact ⟨(NthCert.isP_iff (1440 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (12011 + 1440) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1550]
    exact ⟨(NthCert.isP_iff (1550 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (13007 + 1550) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1560]
    exact ⟨(NthCert.isP_iff (1560 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (13109 + 1560) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1638]
    exact ⟨(NthCert.isP_iff (1638 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (13873 + 1638) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1694]
    exact ⟨(NthCert.isP_iff (1694 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (14447 + 1694) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1698]
    exact ⟨(NthCert.isP_iff (1698 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (14489 + 1698) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1778]
    exact ⟨(NthCert.isP_iff (1778 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (15233 + 1778) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1824]
    exact ⟨(NthCert.isP_iff (1824 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (15643 + 1824) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1848]
    exact ⟨(NthCert.isP_iff (1848 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (15859 + 1848) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1872]
    exact ⟨(NthCert.isP_iff (1872 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (16087 + 1872) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1874]
    exact ⟨(NthCert.isP_iff (1874 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (16097 + 1874) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1914]
    exact ⟨(NthCert.isP_iff (1914 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (16529 + 1914) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_1998]
    exact ⟨(NthCert.isP_iff (1998 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (17383 + 1998) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2004]
    exact ⟨(NthCert.isP_iff (2004 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (17419 + 2004) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2012]
    exact ⟨(NthCert.isP_iff (2012 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (17489 + 2012) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2030]
    exact ⟨(NthCert.isP_iff (2030 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (17669 + 2030) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2070]
    exact ⟨(NthCert.isP_iff (2070 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (18059 + 2070) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2090]
    exact ⟨(NthCert.isP_iff (2090 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (18233 + 2090) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2112]
    exact ⟨(NthCert.isP_iff (2112 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (18439 + 2112) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2162]
    exact ⟨(NthCert.isP_iff (2162 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (19031 + 2162) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2252]
    exact ⟨(NthCert.isP_iff (2252 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (19919 + 2252) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2342]
    exact ⟨(NthCert.isP_iff (2342 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (20789 + 2342) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2348]
    exact ⟨(NthCert.isP_iff (2348 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (20879 + 2348) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2358]
    exact ⟨(NthCert.isP_iff (2358 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (20963 + 2358) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2372]
    exact ⟨(NthCert.isP_iff (2372 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (21101 + 2372) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2412]
    exact ⟨(NthCert.isP_iff (2412 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (21499 + 2412) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2468]
    exact ⟨(NthCert.isP_iff (2468 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (22031 + 2468) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2474]
    exact ⟨(NthCert.isP_iff (2474 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (22073 + 2474) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2550]
    exact ⟨(NthCert.isP_iff (2550 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (22817 + 2550) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2552]
    exact ⟨(NthCert.isP_iff (2552 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (22859 + 2552) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2580]
    exact ⟨(NthCert.isP_iff (2580 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (23099 + 2580) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2592]
    exact ⟨(NthCert.isP_iff (2592 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (23227 + 2592) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2622]
    exact ⟨(NthCert.isP_iff (2622 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (23567 + 2622) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2700]
    exact ⟨(NthCert.isP_iff (2700 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (24281 + 2700) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2732]
    exact ⟨(NthCert.isP_iff (2732 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (24677 + 2732) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2754]
    exact ⟨(NthCert.isP_iff (2754 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (24919 + 2754) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2778]
    exact ⟨(NthCert.isP_iff (2778 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (25169 + 2778) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2862]
    exact ⟨(NthCert.isP_iff (2862 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (26017 + 2862) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2940]
    exact ⟨(NthCert.isP_iff (2940 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (26801 + 2940) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2954]
    exact ⟨(NthCert.isP_iff (2954 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (26927 + 2954) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2958]
    exact ⟨(NthCert.isP_iff (2958 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (26959 + 2958) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_2970]
    exact ⟨(NthCert.isP_iff (2970 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (27077 + 2970) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3000]
    exact ⟨(NthCert.isP_iff (3000 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (27449 + 3000) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3042]
    exact ⟨(NthCert.isP_iff (3042 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (27851 + 3042) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3084]
    exact ⟨(NthCert.isP_iff (3084 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (28309 + 3084) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3120]
    exact ⟨(NthCert.isP_iff (3120 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (28649 + 3120) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3192]
    exact ⟨(NthCert.isP_iff (3192 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (29387 + 3192) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3210]
    exact ⟨(NthCert.isP_iff (3210 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (29573 + 3210) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3222]
    exact ⟨(NthCert.isP_iff (3222 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (29717 + 3222) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3230]
    exact ⟨(NthCert.isP_iff (3230 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (29819 + 3230) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3258]
    exact ⟨(NthCert.isP_iff (3258 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (30119 + 3258) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3320]
    exact ⟨(NthCert.isP_iff (3320 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (30803 + 3320) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3360]
    exact ⟨(NthCert.isP_iff (3360 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (31183 + 3360) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3462]
    exact ⟨(NthCert.isP_iff (3462 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (32297 + 3462) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3500]
    exact ⟨(NthCert.isP_iff (3500 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (32609 + 3500) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3518]
    exact ⟨(NthCert.isP_iff (3518 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (32801 + 3518) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3530]
    exact ⟨(NthCert.isP_iff (3530 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (32939 + 3530) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3540]
    exact ⟨(NthCert.isP_iff (3540 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (33023 + 3540) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3594]
    exact ⟨(NthCert.isP_iff (3594 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (33577 + 3594) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3710]
    exact ⟨(NthCert.isP_iff (3710 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (34739 + 3710) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3720]
    exact ⟨(NthCert.isP_iff (3720 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (34847 + 3720) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3762]
    exact ⟨(NthCert.isP_iff (3762 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (35317 + 3762) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3804]
    exact ⟨(NthCert.isP_iff (3804 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (35803 + 3804) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3848]
    exact ⟨(NthCert.isP_iff (3848 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (36263 + 3848) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3852]
    exact ⟨(NthCert.isP_iff (3852 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (36299 + 3852) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3918]
    exact ⟨(NthCert.isP_iff (3918 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (36931 + 3918) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3920]
    exact ⟨(NthCert.isP_iff (3920 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (36947 + 3920) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_3924]
    exact ⟨(NthCert.isP_iff (3924 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (37003 + 3924) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4002]
    exact ⟨(NthCert.isP_iff (4002 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (37847 + 4002) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4080]
    exact ⟨(NthCert.isP_iff (4080 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (38713 + 4080) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4112]
    exact ⟨(NthCert.isP_iff (4112 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (39047 + 4112) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4158]
    exact ⟨(NthCert.isP_iff (4158 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (39511 + 4158) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4218]
    exact ⟨(NthCert.isP_iff (4218 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (40153 + 4218) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4220]
    exact ⟨(NthCert.isP_iff (4220 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (40169 + 4220) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4262]
    exact ⟨(NthCert.isP_iff (4262 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (40697 + 4262) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4290]
    exact ⟨(NthCert.isP_iff (4290 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (40973 + 4290) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4338]
    exact ⟨(NthCert.isP_iff (4338 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (41479 + 4338) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4350]
    exact ⟨(NthCert.isP_iff (4350 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (41603 + 4350) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4364]
    exact ⟨(NthCert.isP_iff (4364 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (41729 + 4364) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4424]
    exact ⟨(NthCert.isP_iff (4424 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (42323 + 4424) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4448]
    exact ⟨(NthCert.isP_iff (4448 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (42509 + 4448) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4518]
    exact ⟨(NthCert.isP_iff (4518 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (43291 + 4518) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4638]
    exact ⟨(NthCert.isP_iff (4638 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (44623 + 4638) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_4862]
    exact ⟨(NthCert.isP_iff (4862 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (47129 + 4862) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_5000]
    exact ⟨(NthCert.isP_iff (5000 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (48611 + 5000) (by decide)).mp (by decide +kernel)⟩
  · rw [nth_5024]
    exact ⟨(NthCert.isP_iff (5024 - 1) (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (48857 + 5024) (by decide)).mp (by decide +kernel)⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem goodB_sound (n j : ℕ) (h : goodB n j = true) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) := by
  have hh : 0 < j ∧ j < n ∧ j ∈ innerSupported ∧
      n - j + innerValue j ∈ outerSupported := of_decide_eq_true h
  obtain ⟨hj0, hjn, hinner, houter⟩ := hh
  refine ⟨n - j, by omega, by omega, ?_⟩
  have hidx : n - (n - j) - 1 = j - 1 := by omega
  dsimp only
  rw [hidx, innerValue_correct j hinner]
  exact outer_good _ houter


/-- Every entry certifies the next integer in the interval. -/
def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: ws => goodB n w && checkList (n + 1) ws

theorem checkList_sound : ∀ (ws : List ℕ) (n : ℕ), checkList n ws = true →
    ∀ i, i < ws.length → ∃ w, goodB (n + i) w = true := by
  intro ws
  induction ws with
  | nil => intro n _ i hi; simp at hi
  | cons w ws ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨w, by simpa using h.1⟩
    | succ i =>
      obtain ⟨v, hv⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨v, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hv⟩

def w0 : List ℕ := [9, 6, 5, 8, 7, 4, 3, 1, 5, 14, 13, 4, 3, 1, 19, 6, 5, 26, 9, 4, 3, 1, 7, 24, 9, 6, 5, 8, 7, 4, 3, 1, 5, 14, 13, 4, 3, 1, 23, 24, 19, 20, 11, 10, 19, 18, 17, 20, 9, 18]
theorem len0 : w0.length = 50 := rfl

def w1 : List ℕ := [17, 8, 7, 20, 47, 6, 5, 16, 55, 4, 3, 1, 15, 12, 13, 14, 13, 12, 11, 10, 13, 32, 11, 10, 9, 10, 13, 8, 7, 10, 9, 6, 5, 8, 7, 4, 3, 1, 5, 4, 3, 1, 3, 1, 7, 4, 3, 1, 5, 18]
theorem len1 : w1.length = 50 := rfl

def w2 : List ℕ := [17, 4, 3, 1, 35, 16, 17, 30, 15, 62, 15, 14, 13, 14, 13, 12, 15, 12, 21, 14, 11, 10, 11, 10, 43, 24, 9, 18, 9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 5, 26, 39, 4, 3, 1, 17, 46]
theorem len2 : w2.length = 50 := rfl

def w3 : List ℕ := [11, 10, 37, 16, 43, 34, 9, 36, 15, 8, 7, 14, 13, 6, 5, 12, 21, 4, 3, 1, 11, 10, 55, 32, 39, 18, 9, 30, 61, 8, 7, 16, 37, 6, 5, 26, 15, 4, 3, 1, 13, 44, 29, 12, 115, 24, 27, 26, 11, 10]
theorem len3 : w3.length = 50 := rfl

def w4 : List ℕ := [23, 42, 41, 22, 9, 64, 31, 8, 7, 20, 47, 6, 5, 52, 83, 4, 3, 1, 17, 30, 21, 20, 29, 16, 19, 36, 27, 26, 15, 18, 17, 14, 13, 56, 59, 12, 33, 24, 55, 58, 11, 10, 23, 14, 13, 22, 9, 12, 45, 8]
theorem len4 : w4.length = 50 := rfl

def w5 : List ℕ := [7, 20, 11, 6, 5, 54, 63, 4, 3, 1, 17, 8, 7, 62, 27, 6, 5, 40, 25, 4, 3, 1, 39, 14, 13, 24, 43, 12, 31, 60, 23, 58, 11, 10, 47, 36, 35, 46, 9, 20, 37, 8, 7, 56, 29, 6, 5, 18, 17, 4]
theorem len5 : w5.length = 50 := rfl

def w6 : List ℕ := [3, 1, 25, 16, 31, 34, 33, 40, 15, 24, 35, 14, 13, 42, 23, 12, 49, 22, 47, 34, 11, 10, 21, 20, 27, 26, 9, 30, 25, 8, 7, 18, 17, 6, 5, 24, 33, 4, 3, 1, 23, 30, 15, 22, 29, 14, 13, 34, 21, 12]
theorem len6 : w6.length = 50 := rfl

def w7 : List ℕ := [23, 44, 19, 22, 11, 10, 31, 18, 17, 20, 9, 28, 19, 8, 7, 26, 39, 6, 5, 28, 93, 4, 3, 1, 37, 12, 19, 26, 15, 36, 11, 10, 13, 22, 39, 12, 9, 16, 21, 8, 7, 10, 15, 6, 5, 14, 9, 4, 3, 1]
theorem len7 : w7.length = 50 := rfl

def w8 : List ℕ := [7, 20, 29, 6, 5, 10, 17, 4, 3, 1, 9, 14, 13, 8, 7, 12, 15, 6, 5, 14, 11, 4, 3, 1, 13, 22, 9, 12, 11, 8, 7, 20, 11, 6, 5, 24, 27, 4, 3, 1, 17, 6, 5, 20, 47, 4, 3, 1, 21, 4]
theorem len8 : w8.length = 50 := rfl

def w9 : List ℕ := [3, 1, 17, 14, 13, 22, 39, 12, 17, 38, 21, 20, 11, 10, 19, 14, 13, 96, 9, 12, 17, 8, 7, 34, 11, 6, 5, 72, 27, 4, 3, 1, 25, 8, 7, 32, 9, 6, 5, 8, 7, 4, 3, 1, 5, 30, 79, 4, 3, 1]
theorem len9 : w9.length = 50 := rfl

def w10 : List ℕ := [67, 8, 7, 20, 29, 6, 5, 30, 27, 4, 3, 1, 17, 24, 19, 26, 59, 16, 23, 18, 17, 22, 15, 52, 23, 14, 13, 20, 29, 12, 15, 50, 21, 14, 11, 10, 17, 12, 21, 20, 9, 16, 11, 8, 7, 56, 15, 6, 5, 14]
theorem len10 : w10.length = 50 := rfl

def w11 : List ℕ := [13, 4, 3, 1, 67, 6, 5, 20, 11, 4, 3, 1, 13, 110, 9, 10, 17, 8, 7, 70, 9, 6, 5, 8, 7, 4, 3, 1, 5, 8, 7, 4, 3, 1, 5, 38, 43, 4, 3, 1, 37, 42, 41, 88, 9, 36, 35, 8, 7, 46]
theorem len11 : w11.length = 50 := rfl

def w12 : List ℕ := [45, 6, 5, 44, 43, 4, 3, 1, 85, 38, 37, 32, 45, 42, 31, 36, 35, 62, 117, 36, 35, 54, 141, 66, 39, 34, 33, 30, 97, 34, 29, 28, 37, 80, 27, 26, 39, 36, 25, 38, 49, 56, 97, 48, 37, 24, 55, 30, 33, 36]
theorem len12 : w12.length = 50 := rfl

def w13 : List ℕ := [23, 28, 61, 22, 27, 26, 31, 94, 21, 20, 33, 52, 19, 74, 75, 24, 45, 18, 17, 24, 23, 88, 29, 16, 23, 72, 27, 22, 15, 20, 25, 14, 13, 20, 29, 12, 19, 18, 17, 26, 11, 10, 17, 16, 119, 22, 9, 16, 15, 8]
theorem len13 : w13.length = 50 := rfl

def w14 : List ℕ := [7, 14, 13, 6, 5, 12, 13, 4, 3, 1, 11, 10, 21, 20, 11, 10, 9, 66, 63, 8, 7, 18, 17, 6, 5, 44, 43, 4, 3, 1, 63, 4, 3, 1, 35, 14, 13, 62, 9, 12, 61, 8, 7, 26, 11, 6, 5, 60, 93, 4]
theorem len14 : w14.length = 50 := rfl

def w15 : List ℕ := [3, 1, 31, 8, 7, 56, 57, 6, 5, 36, 35, 4, 3, 1, 113, 30, 21, 20, 29, 28, 19, 54, 27, 26, 53, 18, 17, 54, 31, 158, 51, 16, 87, 24, 49, 68, 15, 48, 23, 14, 13, 22, 51, 12, 29, 28, 21, 20, 11, 10]
theorem len15 : w15.length = 50 := rfl

def w16 : List ℕ := [19, 74, 25, 66, 9, 18, 17, 8, 7, 24, 45, 6, 5, 44, 23, 4, 3, 1, 61, 14, 13, 46, 21, 12, 41, 44, 19, 58, 11, 10, 41, 18, 17, 56, 9, 40, 41, 8, 7, 116, 39, 6, 5, 38, 99, 4, 3, 1, 35, 12]
theorem len16 : w16.length = 50 := rfl

def w17 : List ℕ := [73, 98, 53, 36, 11, 10, 63, 34, 33, 36, 9, 50, 49, 8, 7, 48, 31, 6, 5, 32, 33, 4, 3, 1, 85, 32, 47, 94, 31, 30, 67, 92, 29, 28, 107, 30, 27, 26, 29, 28, 25, 30, 27, 26, 29, 28, 25, 24, 27, 26]
theorem len17 : w17.length = 50 := rfl

def w18 : List ℕ := [63, 42, 23, 24, 93, 22, 43, 40, 23, 24, 21, 20, 39, 52, 19, 38, 21, 20, 51, 18, 17, 40, 21, 20, 59, 16, 17, 134, 63, 38, 15, 16, 17, 14, 13, 34, 15, 12, 85, 14, 13, 32, 11, 10, 31, 14, 13, 46, 9, 10]
theorem len18 : w18.length = 50 := rfl

def w19 : List ℕ := [33, 8, 7, 82, 9, 6, 5, 8, 7, 4, 3, 1, 5, 8, 7, 4, 3, 1, 5, 48, 55, 4, 3, 1, 29, 24, 79, 66, 27, 26, 23, 64, 25, 22, 53, 36, 35, 72, 21, 20, 45, 46, 19, 44, 23, 34, 33, 18, 17, 68]
theorem len19 : w19.length = 50 := rfl

def w20 : List ℕ := [121, 32, 21, 16, 31, 42, 19, 60, 15, 40, 59, 14, 13, 70, 39, 12, 39, 16, 97, 38, 11, 10, 15, 44, 27, 14, 9, 36, 25, 8, 7, 54, 191, 6, 5, 10, 93, 4, 3, 1, 9, 52, 79, 8, 7, 32, 31, 6, 5, 20]
theorem len20 : w20.length = 50 := rfl

def w21 : List ℕ := [49, 4, 3, 1, 63, 58, 57, 18, 17, 30, 75, 30, 29, 16, 29, 28, 27, 26, 15, 26, 25, 14, 13, 32, 59, 12, 31, 24, 79, 24, 11, 10, 23, 156, 23, 22, 9, 22, 77, 8, 7, 20, 21, 6, 5, 40, 19, 4, 3, 1]
theorem len21 : w21.length = 50 := rfl

def w22 : List ℕ := [17, 18, 17, 38, 47, 16, 73, 16, 37, 100, 15, 52, 15, 14, 13, 14, 13, 12, 71, 12, 21, 20, 11, 10, 11, 10, 43, 98, 9, 18, 9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 13, 30, 39, 12, 29, 28]
theorem len22 : w22.length = 50 := rfl

def w23 : List ℕ := [43, 58, 11, 10, 35, 118, 25, 56, 9, 36, 35, 8, 7, 24, 33, 6, 5, 38, 23, 4, 3, 1, 31, 38, 91, 32, 21, 20, 31, 60, 19, 88, 51, 36, 35, 18, 17, 34, 29, 28, 163, 16, 27, 26, 29, 28, 15, 110, 27, 14]
theorem len23 : w23.length = 50 := rfl

def w24 : List ℕ := [13, 82, 25, 12, 99, 98, 131, 160, 11, 10, 159, 22, 29, 28, 9, 30, 21, 8, 7, 28, 19, 6, 5, 20, 95, 4, 3, 1, 55, 102, 131, 16, 17, 24, 93, 22, 15, 16, 23, 14, 13, 20, 15, 12, 19, 14, 13, 20, 11, 10]
theorem len24 : w24.length = 50 := rfl

def w25 : List ℕ := [17, 44, 43, 72, 9, 10, 17, 8, 7, 34, 9, 6, 5, 8, 7, 4, 3, 1, 5, 14, 13, 4, 3, 1, 85, 38, 67, 46, 9, 10, 37, 8, 7, 108, 9, 6, 5, 8, 7, 4, 3, 1, 5, 64, 93, 4, 3, 1, 115, 24]
theorem len25 : w25.length = 50 := rfl

def w26 : List ℕ := [241, 32, 39, 64, 23, 38, 63, 22, 91, 62, 37, 90, 21, 20, 143, 36, 19, 30, 61, 60, 29, 18, 17, 110, 27, 26, 33, 16, 25, 60, 85, 32, 15, 56, 31, 14, 13, 58, 55, 12, 23, 72, 111, 22, 11, 10, 71, 30, 21, 20]
theorem len26 : w26.length = 50 := rfl

def w27 : List ℕ := [9, 28, 19, 8, 7, 26, 97, 6, 5, 68, 113, 4, 3, 1, 67, 24, 79, 106, 15, 78, 23, 14, 13, 22, 93, 12, 47, 66, 21, 20, 11, 10, 19, 102, 63, 74, 9, 18, 17, 8, 7, 44, 43, 6, 5, 90, 89, 4, 3, 1]
theorem len27 : w27.length = 50 := rfl

def w28 : List ℕ := [113, 14, 13, 112, 103, 12, 61, 40, 111, 70, 11, 10, 39, 110, 85, 38, 9, 40, 101, 8, 7, 56, 39, 6, 5, 36, 35, 4, 3, 1, 37, 54, 141, 66, 95, 34, 33, 64, 91, 80, 53, 32, 89, 122, 31, 34, 33, 136, 121, 50]
theorem len28 : w28.length = 50 := rfl

def w29 : List ℕ := [49, 32, 87, 48, 31, 96, 77, 30, 95, 118, 29, 28, 61, 60, 27, 26, 59, 30, 25, 74, 29, 28, 57, 118, 27, 24, 45, 56, 25, 44, 23, 56, 55, 22, 85, 24, 55, 54, 21, 20, 23, 54, 19, 22, 117, 40, 53, 18, 17, 20]
theorem len29 : w29.length = 50 := rfl

def w30 : List ℕ := [39, 52, 19, 16, 67, 50, 49, 18, 15, 48, 49, 14, 13, 16, 35, 12, 79, 66, 15, 78, 11, 10, 13, 34, 33, 12, 9, 72, 91, 8, 7, 10, 31, 6, 5, 44, 9, 4, 3, 1, 7, 120, 79, 6, 5, 30, 41, 4, 3, 1]
theorem len30 : w30.length = 50 := rfl

def w31 : List ℕ := [41, 40, 27, 26, 105, 40, 25, 76, 75, 38, 39, 56, 121, 24, 37, 74, 55, 64, 23, 36, 35, 22, 141, 36, 35, 72, 21, 20, 99, 34, 19, 52, 71, 34, 33, 18, 17, 66, 31, 32, 49, 16, 31, 48, 63, 68, 15, 76, 67, 14]
theorem len31 : w31.length = 50 := rfl

def w32 : List ℕ := [13, 30, 57, 12, 29, 28, 111, 56, 11, 10, 73, 66, 25, 26, 9, 46, 25, 8, 7, 24, 43, 6, 5, 24, 23, 4, 3, 1, 23, 42, 41, 22, 21, 20, 85, 40, 19, 20, 149, 48, 19, 18, 17, 38, 59, 18, 17, 16, 37, 58]
theorem len32 : w32.length = 50 := rfl

def w33 : List ℕ := [47, 16, 15, 36, 35, 14, 13, 56, 87, 12, 13, 46, 45, 12, 11, 10, 43, 54, 11, 10, 9, 84, 31, 8, 7, 42, 41, 6, 5, 98, 51, 4, 3, 1, 49, 4, 3, 1, 29, 28, 43, 58, 27, 26, 37, 74, 25, 56, 47, 36]
theorem len33 : w33.length = 50 := rfl

def w34 : List ℕ := [35, 72, 55, 24, 91, 40, 71, 54, 23, 34, 33, 22, 45, 38, 43, 32, 21, 20, 31, 68, 19, 74, 51, 36, 35, 18, 17, 132, 99, 40, 67, 16, 83, 34, 29, 28, 15, 38, 27, 14, 13, 64, 25, 12, 37, 86, 65, 36, 11, 10]
theorem len34 : w34.length = 50 := rfl

def w35 : List ℕ := [35, 46, 45, 76, 9, 30, 43, 8, 7, 28, 33, 6, 5, 20, 81, 4, 3, 1, 31, 66, 59, 18, 17, 24, 145, 58, 39, 16, 23, 30, 61, 22, 15, 28, 29, 14, 13, 20, 27, 12, 19, 54, 25, 72, 11, 10, 17, 24, 61, 24]
theorem len35 : w35.length = 50 := rfl

def w36 : List ℕ := [9, 16, 23, 8, 7, 22, 15, 6, 5, 14, 13, 4, 3, 1, 19, 50, 19, 176, 11, 10, 17, 18, 17, 50, 9, 16, 161, 8, 7, 26, 15, 6, 5, 14, 13, 4, 3, 1, 47, 12, 43, 46, 11, 10, 11, 10, 43, 22, 9, 42]
theorem len36 : w36.length = 50 := rfl

def w37 : List ℕ := [9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 41, 72, 39, 16, 37, 38, 71, 44, 15, 36, 35, 14, 13, 38, 51, 12, 35, 42, 37, 34, 11, 10, 101, 36, 35, 32, 9, 100, 31, 8, 7, 32, 47, 6, 5, 124]
theorem len37 : w37.length = 50 := rfl

def w38 : List ℕ := [37, 4, 3, 1, 65, 30, 31, 46, 29, 28, 123, 30, 27, 26, 29, 28, 25, 108, 27, 26, 51, 32, 25, 24, 31, 96, 27, 26, 23, 24, 25, 22, 39, 116, 23, 38, 21, 20, 47, 58, 19, 28, 21, 20, 27, 18, 17, 40, 25, 46]
theorem len38 : w38.length = 50 := rfl

def w39 : List ℕ := [21, 16, 17, 44, 19, 24, 15, 16, 95, 14, 13, 32, 15, 12, 31, 14, 13, 110, 11, 10, 15, 132, 19, 14, 9, 10, 33, 8, 7, 88, 9, 6, 5, 8, 7, 4, 3, 1, 5, 84, 83, 4, 3, 1, 65, 6, 5, 30, 33, 4]
theorem len39 : w39.length = 50 := rfl

def w40 : List ℕ := [3, 1, 121, 22, 27, 26, 9, 126, 21, 8, 7, 62, 19, 6, 5, 24, 79, 4, 3, 1, 23, 60, 29, 16, 39, 76, 27, 26, 15, 20, 25, 14, 13, 74, 75, 12, 77, 18, 17, 74, 11, 10, 23, 16, 73, 22, 9, 34, 15, 8]
theorem len40 : w40.length = 50 := rfl

def w41 : List ℕ := [7, 14, 13, 6, 5, 12, 31, 4, 3, 1, 11, 10, 107, 50, 49, 16, 9, 48, 67, 8, 7, 92, 29, 6, 5, 72, 27, 4, 3, 1, 25, 66, 11, 10, 65, 64, 89, 24, 9, 46, 45, 8, 7, 44, 43, 6, 5, 66, 67, 4]
theorem len41 : w41.length = 50 := rfl

def w42 : List ℕ := [3, 1, 87, 42, 19, 104, 167, 62, 73, 18, 17, 60, 171, 166, 39, 16, 61, 38, 63, 58, 15, 110, 37, 14, 13, 56, 57, 12, 35, 80, 55, 56, 11, 10, 189, 54, 55, 34, 9, 78, 61, 8, 7, 32, 53, 6, 5, 98, 93, 4]
theorem len42 : w42.length = 50 := rfl

def w43 : List ℕ := [3, 1, 77, 50, 49, 56, 51, 48, 63, 30, 49, 52, 29, 28, 73, 54, 27, 26, 47, 50, 25, 62, 143, 48, 47, 52, 71, 24, 87, 46, 45, 60, 23, 44, 43, 22, 45, 48, 85, 44, 21, 20, 83, 42, 19, 46, 45, 90, 47, 18]
theorem len43 : w43.length = 50 := rfl

def w44 : List ℕ := [17, 82, 81, 82, 39, 16, 91, 38, 87, 42, 15, 64, 37, 14, 13, 40, 65, 12, 35, 106, 39, 78, 11, 10, 35, 86, 111, 34, 9, 40, 77, 8, 7, 32, 33, 6, 5, 38, 47, 4, 3, 1, 31, 34, 33, 58, 57, 36, 35, 30]
theorem len44 : w44.length = 50 := rfl

def w45 : List ℕ := [45, 56, 29, 28, 43, 30, 27, 26, 29, 28, 25, 54, 27, 26, 41, 30, 25, 24, 29, 28, 53, 52, 23, 24, 39, 22, 25, 38, 23, 30, 21, 20, 29, 24, 19, 50, 21, 20, 23, 18, 17, 22, 65, 64, 47, 16, 17, 20, 33, 98]
theorem len45 : w45.length = 50 := rfl

def w46 : List ℕ := [15, 16, 23, 14, 13, 18, 15, 12, 75, 14, 13, 16, 11, 10, 19, 44, 15, 90, 9, 10, 13, 8, 7, 12, 9, 6, 5, 8, 7, 4, 3, 1, 5, 14, 9, 4, 3, 1, 7, 38, 55, 6, 5, 10, 35, 4, 3, 1, 9, 36]
theorem len46 : w46.length = 50 := rfl

def w47 : List ℕ := [21, 8, 7, 34, 19, 6, 5, 58, 51, 4, 3, 1, 31, 50, 49, 16, 127, 48, 31, 58, 15, 78, 89, 14, 13, 30, 47, 12, 29, 28, 55, 30, 11, 10, 29, 28, 25, 46, 9, 26, 45, 8, 7, 24, 43, 6, 5, 102, 23, 4]
theorem len47 : w47.length = 50 := rfl

def w48 : List ℕ := [3, 1, 41, 42, 23, 56, 21, 20, 71, 40, 19, 70, 21, 20, 39, 18, 17, 38, 45, 84, 37, 16, 17, 74, 53, 36, 15, 16, 35, 14, 13, 42, 15, 12, 43, 14, 13, 34, 11, 10, 71, 32, 39, 32, 9, 10, 31, 8, 7, 40]
theorem len48 : w48.length = 50 := rfl

def w49 : List ℕ := [9, 6, 5, 8, 7, 4, 3, 1, 5, 30, 29, 4, 3, 1, 27, 26, 27, 26, 25, 60, 25, 32, 59, 42, 31, 24, 91, 24, 33, 40, 23, 72, 23, 22, 39, 22, 31, 30, 21, 20, 21, 20, 19, 54, 19, 26, 65, 18, 17, 18]
theorem len49 : w49.length = 50 := rfl

def w50 : List ℕ := [17, 60, 29, 16, 59, 16, 27, 26, 15, 58, 15, 14, 13, 14, 13, 12, 31, 12, 21, 20, 11, 10, 11, 10, 63, 22, 9, 18, 9, 8, 7, 8, 7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 13, 50, 49, 12, 61, 24, 75, 100]
theorem len50 : w50.length = 50 := rfl

def w51 : List ℕ := [11, 10, 23, 14, 13, 22, 9, 12, 47, 8, 7, 20, 11, 6, 5, 38, 49, 4, 3, 1, 17, 8, 7, 44, 43, 6, 5, 102, 97, 4, 3, 1, 83, 14, 13, 34, 33, 12, 67, 40, 49, 32, 11, 10, 31, 44, 43, 38, 9, 84]
theorem len51 : w51.length = 50 := rfl

def w52 : List ℕ := [83, 8, 7, 86, 47, 6, 5, 30, 35, 4, 3, 1, 83, 192, 27, 26, 39, 34, 25, 38, 43, 62, 79, 32, 37, 24, 31, 144, 87, 36, 23, 60, 77, 22, 59, 40, 73, 76, 21, 20, 33, 76, 19, 28, 75, 32, 27, 18, 17, 74]
theorem len52 : w52.length = 50 := rfl

def w53 : List ℕ := [25, 70, 69, 16, 35, 54, 75, 24, 15, 90, 89, 14, 13, 34, 29, 12, 67, 96, 27, 26, 11, 10, 25, 50, 19, 68, 9, 48, 71, 8, 7, 70, 65, 6, 5, 16, 63, 4, 3, 1, 15, 68, 21, 14, 13, 114, 19, 12, 91, 46]
theorem len53 : w53.length = 50 := rfl

def w54 : List ℕ := [45, 18, 11, 10, 43, 88, 95, 16, 9, 60, 79, 8, 7, 42, 41, 6, 5, 20, 57, 4, 3, 1, 61, 56, 11, 10, 17, 38, 55, 62, 9, 16, 37, 8, 7, 58, 15, 6, 5, 14, 13, 4, 3, 1, 113, 72, 55, 34, 11, 10]
theorem len54 : w54.length = 50 := rfl

def w55 : List ℕ := [71, 50, 49, 32, 9, 48, 31, 8, 7, 62, 53, 6, 5, 54, 151, 4, 3, 1, 61, 30, 49, 82, 29, 28, 101, 74, 27, 26, 45, 100, 25, 44, 43, 56, 47, 48, 227, 24, 55, 98, 153, 42, 23, 54, 115, 22, 43, 40, 77, 44]
theorem len55 : w55.length = 50 := rfl

def w56 : List ℕ := [21, 20, 39, 52, 19, 38, 41, 46, 45, 18, 17, 40, 43, 88, 59, 16, 35, 150, 93, 38, 15, 42, 41, 14, 13, 34, 33, 12, 37, 36, 35, 32, 11, 10, 31, 38, 91, 46, 9, 34, 33, 8, 7, 34, 33, 6, 5, 30, 31, 4]
theorem len56 : w56.length = 50 := rfl

def w57 : List ℕ := [3, 1, 31, 50, 27, 26, 33, 40, 25, 66, 79, 30, 39, 64, 29, 24, 63, 56, 27, 26, 23, 80, 25, 22, 81, 36, 25, 30, 21, 20, 29, 28, 19, 24, 23, 26, 33, 18, 17, 60, 79, 22, 21, 16, 31, 24, 19, 20, 15, 40]
theorem len57 : w57.length = 50 := rfl

def w58 : List ℕ := [19, 14, 13, 22, 39, 12, 17, 16, 21, 20, 11, 10, 15, 54, 27, 14, 9, 18, 17, 8, 7, 46, 45, 6, 5, 10, 43, 4, 3, 1, 9, 14, 13, 8, 7, 12, 31, 6, 5, 20, 11, 4, 3, 1, 75, 4, 3, 1, 17, 8]
theorem len58 : w58.length = 50 := rfl

def w59 : List ℕ := [7, 62, 29, 6, 5, 126, 27, 4, 3, 1, 25, 14, 13, 92, 59, 12, 71, 24, 63, 34, 11, 10, 23, 64, 91, 22, 9, 40, 31, 8, 7, 20, 39, 6, 5, 38, 105, 4, 3, 1, 17, 30, 103, 56, 29, 16, 35, 66, 27, 26]
theorem len59 : w59.length = 50 := rfl

def w60 : List ℕ := [15, 64, 25, 14, 13, 34, 33, 12, 57, 24, 55, 32, 11, 10, 23, 54, 73, 22, 9, 106, 143, 8, 7, 20, 53, 6, 5, 30, 71, 4, 3, 1, 17, 44, 27, 26, 47, 16, 25, 110, 97, 50, 15, 42, 41, 14, 13, 46, 45, 12]
theorem len60 : w60.length = 50 := rfl

def w61 : List ℕ := [23, 44, 43, 22, 11, 10, 47, 38, 21, 20, 9, 42, 19, 8, 7, 92, 51, 6, 5, 50, 49, 4, 3, 1, 41, 38, 91, 34, 15, 40, 37, 14, 13, 32, 39, 12, 31, 38, 61, 60, 11, 10, 37, 94, 109, 34, 9, 36, 35, 8]
theorem len61 : w61.length = 50 := rfl

def w62 : List ℕ := [7, 32, 29, 6, 5, 36, 27, 4, 3, 1, 25, 94, 129, 32, 81, 34, 31, 24, 89, 62, 29, 28, 23, 38, 27, 22, 93, 160, 25, 30, 21, 20, 29, 28, 19, 24, 27, 26, 57, 18, 17, 28, 83, 22, 27, 16, 47, 24, 21, 20]
theorem len62 : w62.length = 50 := rfl

def w63 : List ℕ := [15, 82, 19, 14, 13, 22, 123, 12, 17, 84, 21, 20, 11, 10, 19, 30, 85, 188, 9, 18, 17, 8, 7, 26, 69, 6, 5, 18, 17, 4, 3, 1, 39, 14, 13, 38, 9, 12, 15, 8, 7, 14, 11, 6, 5, 12, 21, 4, 3, 1]
theorem len63 : w63.length = 50 := rfl

def w64 : List ℕ := [11, 8, 7, 72, 65, 6, 5, 204, 63, 4, 3, 1, 41, 6, 5, 88, 15, 4, 3, 1, 13, 62, 39, 12, 133, 38, 67, 30, 11, 10, 29, 28, 193, 72, 9, 26, 35, 8, 7, 58, 57, 6, 5, 64, 67, 4, 3, 1, 71, 190]
theorem len64 : w64.length = 50 := rfl

def w65 : List ℕ := [23, 32, 69, 22, 31, 54, 67, 66, 21, 20, 65, 64, 19, 126, 53, 52, 67, 18, 17, 60, 29, 28, 59, 16, 27, 26, 63, 48, 15, 66, 75, 14, 13, 56, 123, 12, 61, 60, 47, 62, 11, 10, 103, 22, 203, 58, 9, 72, 21, 8]
theorem len65 : w65.length = 50 := rfl

def w66 : List ℕ := [7, 56, 19, 6, 5, 70, 55, 4, 3, 1, 129, 50, 49, 16, 41, 48, 93, 58, 15, 40, 53, 14, 13, 54, 39, 12, 47, 38, 55, 50, 11, 10, 37, 48, 91, 126, 9, 36, 35, 8, 7, 44, 43, 6, 5, 48, 85, 4, 3, 1]
theorem len66 : w66.length = 50 := rfl

def w67 : List ℕ := [155, 42, 41, 32, 123, 46, 31, 40, 93, 44, 43, 82, 39, 60, 147, 38, 47, 46, 45, 30, 37, 44, 29, 28, 119, 36, 27, 26, 45, 90, 25, 42, 41, 38, 117, 34, 33, 24, 37, 116, 87, 32, 23, 36, 31, 22, 53, 40, 77, 198]
theorem len67 : w67.length = 50 := rfl

def w68 : List ℕ := [21, 20, 39, 34, 19, 36, 35, 30, 285, 18, 17, 28, 31, 72, 27, 16, 33, 110, 25, 98, 15, 32, 69, 14, 13, 24, 33, 12, 29, 28, 23, 32, 11, 10, 31, 44, 25, 30, 9, 20, 29, 8, 7, 24, 27, 6, 5, 18, 17, 4]
theorem len68 : w68.length = 50 := rfl

def w69 : List ℕ := [3, 1, 65, 16, 27, 24, 21, 20, 15, 38, 19, 14, 13, 22, 37, 12, 17, 100, 21, 20, 11, 10, 19, 22, 69, 78, 9, 18, 17, 8, 7, 86, 19, 6, 5, 32, 99, 4, 3, 1, 75, 14, 13, 16, 9, 12, 97, 8, 7, 82]
theorem len69 : w69.length = 50 := rfl

def w70 : List ℕ := [11, 6, 5, 54, 29, 4, 3, 1, 27, 8, 7, 10, 25, 6, 5, 70, 9, 4, 3, 1, 7, 50, 49, 6, 5, 48, 77, 4, 3, 1, 61, 50, 21, 20, 59, 48, 19, 90, 75, 58, 57, 18, 17, 66, 73, 56, 47, 16, 45, 162]
theorem len70 : w70.length = 50 := rfl

def w71 : List ℕ := [55, 44, 15, 86, 85, 14, 13, 46, 45, 12, 69, 42, 41, 62, 11, 10, 83, 40, 99, 68, 9, 42, 39, 8, 7, 38, 59, 6, 5, 80, 37, 4, 3, 1, 135, 36, 35, 56, 47, 78, 37, 64, 55, 260, 63, 34, 33, 54, 63, 46]
theorem len71 : w71.length = 50 := rfl

def w72 : List ℕ := [45, 32, 77, 44, 31, 34, 33, 52, 121, 74, 75, 32, 51, 42, 31, 50, 49, 30, 149, 40, 29, 28, 107, 72, 27, 26, 57, 30, 25, 58, 29, 28, 37, 126, 27, 24, 55, 36, 25, 68, 23, 46, 45, 22, 67, 24, 43, 34, 21, 20]
theorem len72 : w72.length = 50 := rfl

def w73 : List ℕ := [23, 52, 19, 22, 53, 42, 31, 18, 17, 20, 49, 40, 19, 16, 49, 170, 39, 18, 15, 30, 63, 14, 13, 16, 37, 12, 27, 26, 15, 36, 11, 10, 13, 62, 117, 12, 9, 24, 61, 8, 7, 10, 23, 6, 5, 22, 9, 4, 3, 1]
theorem len73 : w73.length = 50 := rfl

def w74 : List ℕ := [7, 20, 57, 6, 5, 40, 55, 4, 3, 1, 17, 30, 55, 38, 29, 16, 85, 38, 27, 26, 15, 52, 25, 14, 13, 98, 51, 12, 35, 24, 49, 50, 11, 10, 23, 48, 49, 22, 9, 32, 87, 8, 7, 20, 47, 6, 5, 114, 63, 4]
theorem len74 : w74.length = 50 := rfl

def w75 : List ℕ := [3, 1, 17, 84, 83, 30, 45, 16, 29, 28, 43, 44, 15, 26, 81, 14, 13, 26, 141, 12, 25, 42, 41, 24, 11, 10, 41, 24, 23, 58, 9, 22, 23, 8, 7, 22, 21, 6, 5, 38, 19, 4, 3, 1, 19, 18, 17, 102, 75, 18]
theorem len75 : w75.length = 50 := rfl

def w76 : List ℕ := [17, 16, 117, 34, 33, 16, 15, 204, 73, 14, 13, 32, 31, 12, 13, 32, 93, 12, 11, 10, 71, 92, 11, 10, 9, 30, 63, 8, 7, 28, 29, 6, 5, 26, 27, 4, 3, 1, 25, 4, 3, 1, 25, 24, 43, 24, 87, 128, 23, 24]
theorem len76 : w76.length = 50 := rfl

def w77 : List ℕ := [23, 22, 59, 22, 23, 64, 21, 20, 21, 20, 19, 72, 19, 20, 39, 18, 17, 18, 17, 70, 69, 16, 17, 16, 105, 104, 15, 16, 15, 14, 13, 14, 13, 12, 59, 12, 13, 34, 11, 10, 11, 10, 49, 32, 9, 10, 9, 8, 7, 8]
theorem len77 : w77.length = 50 := rfl

def w78 : List ℕ := [7, 6, 5, 6, 5, 4, 3, 1, 3, 1, 113, 4, 3, 1, 53, 52, 27, 26, 45, 148, 25, 44, 43, 50, 49, 212, 61, 24, 71, 70, 59, 42, 23, 78, 93, 22, 57, 40, 47, 68, 21, 20, 39, 94, 19, 38, 55, 96, 75, 18]
theorem len78 : w78.length = 50 := rfl

def w79 : List ℕ := [17, 54, 91, 44, 43, 16, 35, 66, 73, 66, 15, 52, 65, 14, 13, 34, 33, 12, 77, 40, 49, 32, 11, 10, 31, 198, 75, 38, 9, 62, 83, 8, 7, 68, 47, 6, 5, 30, 35, 4, 3]
theorem len79 : w79.length = 41 := rfl

set_option maxHeartbeats 4000000 in
theorem allRowsChecked :
    checkList 10 w0 = true ∧
    checkList 60 w1 = true ∧
    checkList 110 w2 = true ∧
    checkList 160 w3 = true ∧
    checkList 210 w4 = true ∧
    checkList 260 w5 = true ∧
    checkList 310 w6 = true ∧
    checkList 360 w7 = true ∧
    checkList 410 w8 = true ∧
    checkList 460 w9 = true ∧
    checkList 510 w10 = true ∧
    checkList 560 w11 = true ∧
    checkList 610 w12 = true ∧
    checkList 660 w13 = true ∧
    checkList 710 w14 = true ∧
    checkList 760 w15 = true ∧
    checkList 810 w16 = true ∧
    checkList 860 w17 = true ∧
    checkList 910 w18 = true ∧
    checkList 960 w19 = true ∧
    checkList 1010 w20 = true ∧
    checkList 1060 w21 = true ∧
    checkList 1110 w22 = true ∧
    checkList 1160 w23 = true ∧
    checkList 1210 w24 = true ∧
    checkList 1260 w25 = true ∧
    checkList 1310 w26 = true ∧
    checkList 1360 w27 = true ∧
    checkList 1410 w28 = true ∧
    checkList 1460 w29 = true ∧
    checkList 1510 w30 = true ∧
    checkList 1560 w31 = true ∧
    checkList 1610 w32 = true ∧
    checkList 1660 w33 = true ∧
    checkList 1710 w34 = true ∧
    checkList 1760 w35 = true ∧
    checkList 1810 w36 = true ∧
    checkList 1860 w37 = true ∧
    checkList 1910 w38 = true ∧
    checkList 1960 w39 = true ∧
    checkList 2010 w40 = true ∧
    checkList 2060 w41 = true ∧
    checkList 2110 w42 = true ∧
    checkList 2160 w43 = true ∧
    checkList 2210 w44 = true ∧
    checkList 2260 w45 = true ∧
    checkList 2310 w46 = true ∧
    checkList 2360 w47 = true ∧
    checkList 2410 w48 = true ∧
    checkList 2460 w49 = true ∧
    checkList 2510 w50 = true ∧
    checkList 2560 w51 = true ∧
    checkList 2610 w52 = true ∧
    checkList 2660 w53 = true ∧
    checkList 2710 w54 = true ∧
    checkList 2760 w55 = true ∧
    checkList 2810 w56 = true ∧
    checkList 2860 w57 = true ∧
    checkList 2910 w58 = true ∧
    checkList 2960 w59 = true ∧
    checkList 3010 w60 = true ∧
    checkList 3060 w61 = true ∧
    checkList 3110 w62 = true ∧
    checkList 3160 w63 = true ∧
    checkList 3210 w64 = true ∧
    checkList 3260 w65 = true ∧
    checkList 3310 w66 = true ∧
    checkList 3360 w67 = true ∧
    checkList 3410 w68 = true ∧
    checkList 3460 w69 = true ∧
    checkList 3510 w70 = true ∧
    checkList 3560 w71 = true ∧
    checkList 3610 w72 = true ∧
    checkList 3660 w73 = true ∧
    checkList 3710 w74 = true ∧
    checkList 3760 w75 = true ∧
    checkList 3810 w76 = true ∧
    checkList 3860 w77 = true ∧
    checkList 3910 w78 = true ∧
    checkList 3960 w79 = true := by
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  decide +kernel

theorem ok0 : checkList 10 w0 = true := allRowsChecked.1
theorem ok1 : checkList 60 w1 = true := allRowsChecked.2.1
theorem ok2 : checkList 110 w2 = true := allRowsChecked.2.2.1
theorem ok3 : checkList 160 w3 = true := allRowsChecked.2.2.2.1
theorem ok4 : checkList 210 w4 = true := allRowsChecked.2.2.2.2.1
theorem ok5 : checkList 260 w5 = true := allRowsChecked.2.2.2.2.2.1
theorem ok6 : checkList 310 w6 = true := allRowsChecked.2.2.2.2.2.2.1
theorem ok7 : checkList 360 w7 = true := allRowsChecked.2.2.2.2.2.2.2.1
theorem ok8 : checkList 410 w8 = true := allRowsChecked.2.2.2.2.2.2.2.2.1
theorem ok9 : checkList 460 w9 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.1
theorem ok10 : checkList 510 w10 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.1
theorem ok11 : checkList 560 w11 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok12 : checkList 610 w12 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok13 : checkList 660 w13 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok14 : checkList 710 w14 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok15 : checkList 760 w15 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok16 : checkList 810 w16 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok17 : checkList 860 w17 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok18 : checkList 910 w18 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok19 : checkList 960 w19 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok20 : checkList 1010 w20 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok21 : checkList 1060 w21 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok22 : checkList 1110 w22 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok23 : checkList 1160 w23 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok24 : checkList 1210 w24 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok25 : checkList 1260 w25 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok26 : checkList 1310 w26 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok27 : checkList 1360 w27 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok28 : checkList 1410 w28 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok29 : checkList 1460 w29 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok30 : checkList 1510 w30 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok31 : checkList 1560 w31 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok32 : checkList 1610 w32 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok33 : checkList 1660 w33 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok34 : checkList 1710 w34 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok35 : checkList 1760 w35 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok36 : checkList 1810 w36 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok37 : checkList 1860 w37 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok38 : checkList 1910 w38 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok39 : checkList 1960 w39 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok40 : checkList 2010 w40 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok41 : checkList 2060 w41 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok42 : checkList 2110 w42 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok43 : checkList 2160 w43 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok44 : checkList 2210 w44 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok45 : checkList 2260 w45 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok46 : checkList 2310 w46 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok47 : checkList 2360 w47 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok48 : checkList 2410 w48 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok49 : checkList 2460 w49 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok50 : checkList 2510 w50 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok51 : checkList 2560 w51 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok52 : checkList 2610 w52 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok53 : checkList 2660 w53 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok54 : checkList 2710 w54 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok55 : checkList 2760 w55 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok56 : checkList 2810 w56 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok57 : checkList 2860 w57 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok58 : checkList 2910 w58 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok59 : checkList 2960 w59 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok60 : checkList 3010 w60 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok61 : checkList 3060 w61 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok62 : checkList 3110 w62 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok63 : checkList 3160 w63 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok64 : checkList 3210 w64 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok65 : checkList 3260 w65 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok66 : checkList 3310 w66 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok67 : checkList 3360 w67 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok68 : checkList 3410 w68 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok69 : checkList 3460 w69 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok70 : checkList 3510 w70 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok71 : checkList 3560 w71 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok72 : checkList 3610 w72 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok73 : checkList 3660 w73 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok74 : checkList 3710 w74 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok75 : checkList 3760 w75 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok76 : checkList 3810 w76 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok77 : checkList 3860 w77 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok78 : checkList 3910 w78 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok79 : checkList 3960 w79 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem chunk {ws : List ℕ} {s L n : ℕ}
    (hok : checkList s ws = true) (hlen : ws.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ w, goodB n w = true := by
  obtain ⟨w, hw⟩ := checkList_sound ws s hok (n - s) (by omega)
  exact ⟨w, by rwa [show s + (n - s) = n by omega] at hw⟩

theorem cover (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 4000) : ∃ j, goodB n j = true := by
  by_cases c0 : n < 60
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 110
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 160
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 210
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 260
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 310
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 360
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 410
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 460
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 510
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 560
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 610
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 660
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 710
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 760
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 810
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 860
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 910
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 960
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 1010
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 1060
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 1110
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 1160
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 1210
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 1260
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 1310
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 1360
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 1410
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 1460
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 1510
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 1560
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 1610
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 1660
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 1710
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 1760
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 1810
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 1860
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 1910
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 1960
  · exact chunk ok38 len38 (by omega) (by omega)
  by_cases c39 : n < 2010
  · exact chunk ok39 len39 (by omega) (by omega)
  by_cases c40 : n < 2060
  · exact chunk ok40 len40 (by omega) (by omega)
  by_cases c41 : n < 2110
  · exact chunk ok41 len41 (by omega) (by omega)
  by_cases c42 : n < 2160
  · exact chunk ok42 len42 (by omega) (by omega)
  by_cases c43 : n < 2210
  · exact chunk ok43 len43 (by omega) (by omega)
  by_cases c44 : n < 2260
  · exact chunk ok44 len44 (by omega) (by omega)
  by_cases c45 : n < 2310
  · exact chunk ok45 len45 (by omega) (by omega)
  by_cases c46 : n < 2360
  · exact chunk ok46 len46 (by omega) (by omega)
  by_cases c47 : n < 2410
  · exact chunk ok47 len47 (by omega) (by omega)
  by_cases c48 : n < 2460
  · exact chunk ok48 len48 (by omega) (by omega)
  by_cases c49 : n < 2510
  · exact chunk ok49 len49 (by omega) (by omega)
  by_cases c50 : n < 2560
  · exact chunk ok50 len50 (by omega) (by omega)
  by_cases c51 : n < 2610
  · exact chunk ok51 len51 (by omega) (by omega)
  by_cases c52 : n < 2660
  · exact chunk ok52 len52 (by omega) (by omega)
  by_cases c53 : n < 2710
  · exact chunk ok53 len53 (by omega) (by omega)
  by_cases c54 : n < 2760
  · exact chunk ok54 len54 (by omega) (by omega)
  by_cases c55 : n < 2810
  · exact chunk ok55 len55 (by omega) (by omega)
  by_cases c56 : n < 2860
  · exact chunk ok56 len56 (by omega) (by omega)
  by_cases c57 : n < 2910
  · exact chunk ok57 len57 (by omega) (by omega)
  by_cases c58 : n < 2960
  · exact chunk ok58 len58 (by omega) (by omega)
  by_cases c59 : n < 3010
  · exact chunk ok59 len59 (by omega) (by omega)
  by_cases c60 : n < 3060
  · exact chunk ok60 len60 (by omega) (by omega)
  by_cases c61 : n < 3110
  · exact chunk ok61 len61 (by omega) (by omega)
  by_cases c62 : n < 3160
  · exact chunk ok62 len62 (by omega) (by omega)
  by_cases c63 : n < 3210
  · exact chunk ok63 len63 (by omega) (by omega)
  by_cases c64 : n < 3260
  · exact chunk ok64 len64 (by omega) (by omega)
  by_cases c65 : n < 3310
  · exact chunk ok65 len65 (by omega) (by omega)
  by_cases c66 : n < 3360
  · exact chunk ok66 len66 (by omega) (by omega)
  by_cases c67 : n < 3410
  · exact chunk ok67 len67 (by omega) (by omega)
  by_cases c68 : n < 3460
  · exact chunk ok68 len68 (by omega) (by omega)
  by_cases c69 : n < 3510
  · exact chunk ok69 len69 (by omega) (by omega)
  by_cases c70 : n < 3560
  · exact chunk ok70 len70 (by omega) (by omega)
  by_cases c71 : n < 3610
  · exact chunk ok71 len71 (by omega) (by omega)
  by_cases c72 : n < 3660
  · exact chunk ok72 len72 (by omega) (by omega)
  by_cases c73 : n < 3710
  · exact chunk ok73 len73 (by omega) (by omega)
  by_cases c74 : n < 3760
  · exact chunk ok74 len74 (by omega) (by omega)
  by_cases c75 : n < 3810
  · exact chunk ok75 len75 (by omega) (by omega)
  by_cases c76 : n < 3860
  · exact chunk ok76 len76 (by omega) (by omega)
  by_cases c77 : n < 3910
  · exact chunk ok77 len77 (by omega) (by omega)
  by_cases c78 : n < 3960
  · exact chunk ok78 len78 (by omega) (by omega)
  exact chunk ok79 len79 (by omega) (by omega)

theorem all_checked : ∀ n : ℕ, 9 < n → n ≤ 4000 →
    ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (m - 1) ∧ Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) := by
  intro n hn hB
  obtain ⟨j, hj⟩ := cover n (by omega) hB
  exact goodB_sound n j hj

end OMA.A234694CheckedRange

theorem OMA.solution : OMA.R_OeisA234694_conjecture_3_R1.H1 :=
  OMA.A234694CheckedRange.all_checked
