import OMAReductions.R_OeisA236566_conjecture_2_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Nth

/-!
Every integer n from 31 through 4000 is certified by an explicit pair of primes p,q
with 2*n+1 = 2*p+q and with Nat.nth Nat.Prime (p+1)+2 prime. The 3970 witnesses
use only 30 values of p. Those 30 nth-prime identities are proved by exact prime
counts on disjoint intervals, with a proved bounded trial-division checker.

All finite certificates are checked by Lean's kernel. The primality conditions for
the 30 supported values of p are certified once; each row then certifies q and the
linear equation. Kernel computations are grouped to keep memory use bounded.
The recursive witness-table argument adapts the method in the accepted
A229969.conjecture_2.R1.H1 proof by @prathameshnium; the primality/counting checker
credits @ivillar below.
-/


-- The bounded primality and counting lemmas adapt the accepted A105720Step proof by @ivillar.
namespace OMA.A236566CheckedRange
namespace NthCert
/-- Trial division of `n` by the odd numbers `111 - 2 * j` for `j < k`, smallest divisor first. -/
def loop (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if n < (111 - 2 * k) * (111 - 2 * k) then true
    else if n % (111 - 2 * k) = 0 then false
    else loop n k

/-- A primality test that is correct below 113 squared. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (decide (n = 2) || decide (n % 2 = 1)) && loop n 55

lemma loop_iff (n : ℕ) : ∀ k : ℕ, loop n k = true ↔
    ∀ j < k, (111 - 2 * j) * (111 - 2 * j) ≤ n → ¬ (111 - 2 * j) ∣ n := by
  intro k
  induction k with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop]
    by_cases h1 : n < (111 - 2 * k) * (111 - 2 * k)
    · rw [if_pos h1]
      refine ⟨fun _ j hj hle => ?_, fun _ => rfl⟩
      have h2 : 111 - 2 * k ≤ 111 - 2 * j := by omega
      have h3 := Nat.mul_le_mul h2 h2
      omega
    · rw [if_neg h1]
      by_cases h2 : n % (111 - 2 * k) = 0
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

lemma isP_iff (n : ℕ) (hn : n < 12769) : isP n = true ↔ n.Prime := by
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
      have hm113 : m < 113 := by
        by_contra hcon
        have : 113 * 113 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hj : (111 - m) / 2 < 55 := by omega
      have hd : 111 - 2 * ((111 - m) / 2) = m := by omega
      have h3 := hloop ((111 - m) / 2) hj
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
        nlinarith

/-- Number of primes in `[lo, lo + len)`, for the kernel. -/
def cntP (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => cntP lo len + (if isP (lo + len) then 1 else 0)

lemma cntP_add (lo a : ℕ) : ∀ b : ℕ, cntP lo (a + b) = cntP lo a + cntP (lo + a) b
  | 0 => by simp [cntP]
  | b + 1 => by
    rw [← Nat.add_assoc, cntP, cntP, cntP_add lo a b, Nat.add_assoc lo a b, Nat.add_assoc]

lemma count_eq : ∀ n : ℕ, n ≤ 12769 → Nat.count Nat.Prime n = cntP 0 n
  | 0, _ => by simp [cntP]
  | n + 1, hn => by
    rw [Nat.count_succ, cntP, count_eq n (by omega), Nat.zero_add]
    congr 1
    exact if_congr (isP_iff n (by omega)).symm rfl rfl


lemma count_step (lo hi a b : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ 12769)
    (hprev : Nat.count Nat.Prime lo = a) (hdelta : cntP lo (hi - lo) = b) :
    Nat.count Nat.Prime hi = a + b := by
  rw [count_eq hi hhi]
  have hsplit := cntP_add 0 lo (hi-lo)
  simp only [Nat.zero_add, Nat.add_sub_of_le hle] at hsplit
  rw [hsplit, ← count_eq lo (by omega), hprev, hdelta]

lemma count_base : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
lemma count_all :
    Nat.count Nat.Prime 11 = 4 ∧
    Nat.count Nat.Prime 17 = 6 ∧
    Nat.count Nat.Prime 41 = 12 ∧
    Nat.count Nat.Prime 137 = 32 ∧
    Nat.count Nat.Prime 191 = 42 ∧
    Nat.count Nat.Prime 197 = 44 ∧
    Nat.count Nat.Prime 227 = 48 ∧
    Nat.count Nat.Prime 347 = 68 ∧
    Nat.count Nat.Prime 419 = 80 ∧
    Nat.count Nat.Prime 599 = 108 ∧
    Nat.count Nat.Prime 1229 = 200 ∧
    Nat.count Nat.Prime 1427 = 224 ∧
    Nat.count Nat.Prime 1607 = 252 ∧
    Nat.count Nat.Prime 1697 = 264 ∧
    Nat.count Nat.Prime 2081 = 312 ∧
    Nat.count Nat.Prime 2087 = 314 ∧
    Nat.count Nat.Prime 3299 = 462 ∧
    Nat.count Nat.Prime 3329 = 468 ∧
    Nat.count Nat.Prime 3581 = 500 ∧
    Nat.count Nat.Prime 4229 = 578 ∧
    Nat.count Nat.Prime 4421 = 600 ∧
    Nat.count Nat.Prime 5519 = 728 ∧
    Nat.count Nat.Prime 5657 = 744 ∧
    Nat.count Nat.Prime 6131 = 798 ∧
    Nat.count Nat.Prime 7211 = 920 ∧
    Nat.count Nat.Prime 7307 = 930 ∧
    Nat.count Nat.Prime 9629 = 1188 ∧
    Nat.count Nat.Prime 10709 = 1304 ∧
    Nat.count Nat.Prime 11939 = 1430 ∧
    Nat.count Nat.Prime 12107 = 1448 := by
  have delta_block_0 : cntP 0 (11 - 0) = 4 := by decide +kernel
  have count_3 : Nat.count Nat.Prime 11 = 4 :=
    count_step 0 11 0 4 (by decide) (by decide) count_base delta_block_0
  have delta_block_1 : cntP 11 (17 - 11) = 2 := by decide +kernel
  have count_5 : Nat.count Nat.Prime 17 = 6 :=
    count_step 11 17 4 2 (by decide) (by decide) count_3 delta_block_1
  have delta_block_2 : cntP 17 (41 - 17) = 6 := by decide +kernel
  have count_11 : Nat.count Nat.Prime 41 = 12 :=
    count_step 17 41 6 6 (by decide) (by decide) count_5 delta_block_2
  have delta_block_3 : cntP 41 (137 - 41) = 20 := by decide +kernel
  have count_31 : Nat.count Nat.Prime 137 = 32 :=
    count_step 41 137 12 20 (by decide) (by decide) count_11 delta_block_3
  have delta_block_4 : cntP 137 (191 - 137) = 10 := by decide +kernel
  have count_41 : Nat.count Nat.Prime 191 = 42 :=
    count_step 137 191 32 10 (by decide) (by decide) count_31 delta_block_4
  have delta_block_5 : cntP 191 (197 - 191) = 2 := by decide +kernel
  have count_43 : Nat.count Nat.Prime 197 = 44 :=
    count_step 191 197 42 2 (by decide) (by decide) count_41 delta_block_5
  have delta_block_6 : cntP 197 (227 - 197) = 4 := by decide +kernel
  have count_47 : Nat.count Nat.Prime 227 = 48 :=
    count_step 197 227 44 4 (by decide) (by decide) count_43 delta_block_6
  have delta_block_7 : cntP 227 (347 - 227) = 20 := by decide +kernel
  have count_67 : Nat.count Nat.Prime 347 = 68 :=
    count_step 227 347 48 20 (by decide) (by decide) count_47 delta_block_7
  have delta_block_8 : cntP 347 (419 - 347) = 12 := by decide +kernel
  have count_79 : Nat.count Nat.Prime 419 = 80 :=
    count_step 347 419 68 12 (by decide) (by decide) count_67 delta_block_8
  have delta_block_9 : cntP 419 (547 - 419) = 20 := by decide +kernel
  have count_block_9 : Nat.count Nat.Prime 547 = 100 :=
    count_step 419 547 80 20 (by decide) (by decide) count_79 delta_block_9
  have delta_block_10 : cntP 547 (599 - 547) = 8 := by decide +kernel
  have count_107 : Nat.count Nat.Prime 599 = 108 :=
    count_step 547 599 100 8 (by decide) (by decide) count_block_9 delta_block_10
  have delta_block_11 : cntP 599 (727 - 599) = 20 := by decide +kernel
  have count_block_11 : Nat.count Nat.Prime 727 = 128 :=
    count_step 599 727 108 20 (by decide) (by decide) count_107 delta_block_11
  have delta_block_12 : cntP 727 (855 - 727) = 19 := by decide +kernel
  have count_block_12 : Nat.count Nat.Prime 855 = 147 :=
    count_step 727 855 128 19 (by decide) (by decide) count_block_11 delta_block_12
  have delta_block_13 : cntP 855 (983 - 855) = 18 := by decide +kernel
  have count_block_13 : Nat.count Nat.Prime 983 = 165 :=
    count_step 855 983 147 18 (by decide) (by decide) count_block_12 delta_block_13
  have delta_block_14 : cntP 983 (1111 - 983) = 21 := by decide +kernel
  have count_block_14 : Nat.count Nat.Prime 1111 = 186 :=
    count_step 983 1111 165 21 (by decide) (by decide) count_block_13 delta_block_14
  have delta_block_15 : cntP 1111 (1229 - 1111) = 14 := by decide +kernel
  have count_199 : Nat.count Nat.Prime 1229 = 200 :=
    count_step 1111 1229 186 14 (by decide) (by decide) count_block_14 delta_block_15
  have delta_block_16 : cntP 1229 (1357 - 1229) = 17 := by decide +kernel
  have count_block_16 : Nat.count Nat.Prime 1357 = 217 :=
    count_step 1229 1357 200 17 (by decide) (by decide) count_199 delta_block_16
  have delta_block_17 : cntP 1357 (1427 - 1357) = 7 := by decide +kernel
  have count_223 : Nat.count Nat.Prime 1427 = 224 :=
    count_step 1357 1427 217 7 (by decide) (by decide) count_block_16 delta_block_17
  have delta_block_18 : cntP 1427 (1555 - 1427) = 21 := by decide +kernel
  have count_block_18 : Nat.count Nat.Prime 1555 = 245 :=
    count_step 1427 1555 224 21 (by decide) (by decide) count_223 delta_block_18
  have delta_block_19 : cntP 1555 (1607 - 1555) = 7 := by decide +kernel
  have count_251 : Nat.count Nat.Prime 1607 = 252 :=
    count_step 1555 1607 245 7 (by decide) (by decide) count_block_18 delta_block_19
  have delta_block_20 : cntP 1607 (1697 - 1607) = 12 := by decide +kernel
  have count_263 : Nat.count Nat.Prime 1697 = 264 :=
    count_step 1607 1697 252 12 (by decide) (by decide) count_251 delta_block_20
  have delta_block_21 : cntP 1697 (1825 - 1697) = 17 := by decide +kernel
  have count_block_21 : Nat.count Nat.Prime 1825 = 281 :=
    count_step 1697 1825 264 17 (by decide) (by decide) count_263 delta_block_21
  have delta_block_22 : cntP 1825 (1953 - 1825) = 16 := by decide +kernel
  have count_block_22 : Nat.count Nat.Prime 1953 = 297 :=
    count_step 1825 1953 281 16 (by decide) (by decide) count_block_21 delta_block_22
  have delta_block_23 : cntP 1953 (2081 - 1953) = 15 := by decide +kernel
  have count_311 : Nat.count Nat.Prime 2081 = 312 :=
    count_step 1953 2081 297 15 (by decide) (by decide) count_block_22 delta_block_23
  have delta_block_24 : cntP 2081 (2087 - 2081) = 2 := by decide +kernel
  have count_313 : Nat.count Nat.Prime 2087 = 314 :=
    count_step 2081 2087 312 2 (by decide) (by decide) count_311 delta_block_24
  have delta_block_25 : cntP 2087 (2215 - 2087) = 16 := by decide +kernel
  have count_block_25 : Nat.count Nat.Prime 2215 = 330 :=
    count_step 2087 2215 314 16 (by decide) (by decide) count_313 delta_block_25
  have delta_block_26 : cntP 2215 (2343 - 2215) = 17 := by decide +kernel
  have count_block_26 : Nat.count Nat.Prime 2343 = 347 :=
    count_step 2215 2343 330 17 (by decide) (by decide) count_block_25 delta_block_26
  have delta_block_27 : cntP 2343 (2471 - 2343) = 18 := by decide +kernel
  have count_block_27 : Nat.count Nat.Prime 2471 = 365 :=
    count_step 2343 2471 347 18 (by decide) (by decide) count_block_26 delta_block_27
  have delta_block_28 : cntP 2471 (2599 - 2471) = 13 := by decide +kernel
  have count_block_28 : Nat.count Nat.Prime 2599 = 378 :=
    count_step 2471 2599 365 13 (by decide) (by decide) count_block_27 delta_block_28
  have delta_block_29 : cntP 2599 (2727 - 2599) = 19 := by decide +kernel
  have count_block_29 : Nat.count Nat.Prime 2727 = 397 :=
    count_step 2599 2727 378 19 (by decide) (by decide) count_block_28 delta_block_29
  have delta_block_30 : cntP 2727 (2855 - 2727) = 17 := by decide +kernel
  have count_block_30 : Nat.count Nat.Prime 2855 = 414 :=
    count_step 2727 2855 397 17 (by decide) (by decide) count_block_29 delta_block_30
  have delta_block_31 : cntP 2855 (2983 - 2855) = 15 := by decide +kernel
  have count_block_31 : Nat.count Nat.Prime 2983 = 429 :=
    count_step 2855 2983 414 15 (by decide) (by decide) count_block_30 delta_block_31
  have delta_block_32 : cntP 2983 (3111 - 2983) = 14 := by decide +kernel
  have count_block_32 : Nat.count Nat.Prime 3111 = 443 :=
    count_step 2983 3111 429 14 (by decide) (by decide) count_block_31 delta_block_32
  have delta_block_33 : cntP 3111 (3239 - 3111) = 14 := by decide +kernel
  have count_block_33 : Nat.count Nat.Prime 3239 = 457 :=
    count_step 3111 3239 443 14 (by decide) (by decide) count_block_32 delta_block_33
  have delta_block_34 : cntP 3239 (3299 - 3239) = 5 := by decide +kernel
  have count_461 : Nat.count Nat.Prime 3299 = 462 :=
    count_step 3239 3299 457 5 (by decide) (by decide) count_block_33 delta_block_34
  have delta_block_35 : cntP 3299 (3329 - 3299) = 6 := by decide +kernel
  have count_467 : Nat.count Nat.Prime 3329 = 468 :=
    count_step 3299 3329 462 6 (by decide) (by decide) count_461 delta_block_35
  have delta_block_36 : cntP 3329 (3457 - 3329) = 14 := by decide +kernel
  have count_block_36 : Nat.count Nat.Prime 3457 = 482 :=
    count_step 3329 3457 468 14 (by decide) (by decide) count_467 delta_block_36
  have delta_block_37 : cntP 3457 (3581 - 3457) = 18 := by decide +kernel
  have count_499 : Nat.count Nat.Prime 3581 = 500 :=
    count_step 3457 3581 482 18 (by decide) (by decide) count_block_36 delta_block_37
  have delta_block_38 : cntP 3581 (3709 - 3581) = 17 := by decide +kernel
  have count_block_38 : Nat.count Nat.Prime 3709 = 517 :=
    count_step 3581 3709 500 17 (by decide) (by decide) count_499 delta_block_38
  have delta_block_39 : cntP 3709 (3837 - 3709) = 15 := by decide +kernel
  have count_block_39 : Nat.count Nat.Prime 3837 = 532 :=
    count_step 3709 3837 517 15 (by decide) (by decide) count_block_38 delta_block_39
  have delta_block_40 : cntP 3837 (3965 - 3837) = 16 := by decide +kernel
  have count_block_40 : Nat.count Nat.Prime 3965 = 548 :=
    count_step 3837 3965 532 16 (by decide) (by decide) count_block_39 delta_block_40
  have delta_block_41 : cntP 3965 (4093 - 3965) = 15 := by decide +kernel
  have count_block_41 : Nat.count Nat.Prime 4093 = 563 :=
    count_step 3965 4093 548 15 (by decide) (by decide) count_block_40 delta_block_41
  have delta_block_42 : cntP 4093 (4221 - 4093) = 15 := by decide +kernel
  have count_block_42 : Nat.count Nat.Prime 4221 = 578 :=
    count_step 4093 4221 563 15 (by decide) (by decide) count_block_41 delta_block_42
  have delta_block_43 : cntP 4221 (4229 - 4221) = 0 := by decide +kernel
  have count_577 : Nat.count Nat.Prime 4229 = 578 :=
    count_step 4221 4229 578 0 (by decide) (by decide) count_block_42 delta_block_43
  have delta_block_44 : cntP 4229 (4357 - 4229) = 16 := by decide +kernel
  have count_block_44 : Nat.count Nat.Prime 4357 = 594 :=
    count_step 4229 4357 578 16 (by decide) (by decide) count_577 delta_block_44
  have delta_block_45 : cntP 4357 (4421 - 4357) = 6 := by decide +kernel
  have count_599 : Nat.count Nat.Prime 4421 = 600 :=
    count_step 4357 4421 594 6 (by decide) (by decide) count_block_44 delta_block_45
  have delta_block_46 : cntP 4421 (4549 - 4421) = 16 := by decide +kernel
  have count_block_46 : Nat.count Nat.Prime 4549 = 616 :=
    count_step 4421 4549 600 16 (by decide) (by decide) count_599 delta_block_46
  have delta_block_47 : cntP 4549 (4677 - 4549) = 16 := by decide +kernel
  have count_block_47 : Nat.count Nat.Prime 4677 = 632 :=
    count_step 4549 4677 616 16 (by decide) (by decide) count_block_46 delta_block_47
  have delta_block_48 : cntP 4677 (4805 - 4677) = 15 := by decide +kernel
  have count_block_48 : Nat.count Nat.Prime 4805 = 647 :=
    count_step 4677 4805 632 15 (by decide) (by decide) count_block_47 delta_block_48
  have delta_block_49 : cntP 4805 (4933 - 4805) = 11 := by decide +kernel
  have count_block_49 : Nat.count Nat.Prime 4933 = 658 :=
    count_step 4805 4933 647 11 (by decide) (by decide) count_block_48 delta_block_49
  have delta_block_50 : cntP 4933 (5061 - 4933) = 19 := by decide +kernel
  have count_block_50 : Nat.count Nat.Prime 5061 = 677 :=
    count_step 4933 5061 658 19 (by decide) (by decide) count_block_49 delta_block_50
  have delta_block_51 : cntP 5061 (5189 - 5061) = 13 := by decide +kernel
  have count_block_51 : Nat.count Nat.Prime 5189 = 690 :=
    count_step 5061 5189 677 13 (by decide) (by decide) count_block_50 delta_block_51
  have delta_block_52 : cntP 5189 (5317 - 5189) = 14 := by decide +kernel
  have count_block_52 : Nat.count Nat.Prime 5317 = 704 :=
    count_step 5189 5317 690 14 (by decide) (by decide) count_block_51 delta_block_52
  have delta_block_53 : cntP 5317 (5445 - 5317) = 16 := by decide +kernel
  have count_block_53 : Nat.count Nat.Prime 5445 = 720 :=
    count_step 5317 5445 704 16 (by decide) (by decide) count_block_52 delta_block_53
  have delta_block_54 : cntP 5445 (5519 - 5445) = 8 := by decide +kernel
  have count_727 : Nat.count Nat.Prime 5519 = 728 :=
    count_step 5445 5519 720 8 (by decide) (by decide) count_block_53 delta_block_54
  have delta_block_55 : cntP 5519 (5647 - 5519) = 13 := by decide +kernel
  have count_block_55 : Nat.count Nat.Prime 5647 = 741 :=
    count_step 5519 5647 728 13 (by decide) (by decide) count_727 delta_block_55
  have delta_block_56 : cntP 5647 (5657 - 5647) = 3 := by decide +kernel
  have count_743 : Nat.count Nat.Prime 5657 = 744 :=
    count_step 5647 5657 741 3 (by decide) (by decide) count_block_55 delta_block_56
  have delta_block_57 : cntP 5657 (5785 - 5657) = 15 := by decide +kernel
  have count_block_57 : Nat.count Nat.Prime 5785 = 759 :=
    count_step 5657 5785 744 15 (by decide) (by decide) count_743 delta_block_57
  have delta_block_58 : cntP 5785 (5913 - 5785) = 18 := by decide +kernel
  have count_block_58 : Nat.count Nat.Prime 5913 = 777 :=
    count_step 5785 5913 759 18 (by decide) (by decide) count_block_57 delta_block_58
  have delta_block_59 : cntP 5913 (6041 - 5913) = 10 := by decide +kernel
  have count_block_59 : Nat.count Nat.Prime 6041 = 787 :=
    count_step 5913 6041 777 10 (by decide) (by decide) count_block_58 delta_block_59
  have delta_block_60 : cntP 6041 (6131 - 6041) = 11 := by decide +kernel
  have count_797 : Nat.count Nat.Prime 6131 = 798 :=
    count_step 6041 6131 787 11 (by decide) (by decide) count_block_59 delta_block_60
  have delta_block_61 : cntP 6131 (6259 - 6131) = 15 := by decide +kernel
  have count_block_61 : Nat.count Nat.Prime 6259 = 813 :=
    count_step 6131 6259 798 15 (by decide) (by decide) count_797 delta_block_61
  have delta_block_62 : cntP 6259 (6387 - 6259) = 19 := by decide +kernel
  have count_block_62 : Nat.count Nat.Prime 6387 = 832 :=
    count_step 6259 6387 813 19 (by decide) (by decide) count_block_61 delta_block_62
  have delta_block_63 : cntP 6387 (6515 - 6387) = 10 := by decide +kernel
  have count_block_63 : Nat.count Nat.Prime 6515 = 842 :=
    count_step 6387 6515 832 10 (by decide) (by decide) count_block_62 delta_block_63
  have delta_block_64 : cntP 6515 (6643 - 6515) = 14 := by decide +kernel
  have count_block_64 : Nat.count Nat.Prime 6643 = 856 :=
    count_step 6515 6643 842 14 (by decide) (by decide) count_block_63 delta_block_64
  have delta_block_65 : cntP 6643 (6771 - 6643) = 15 := by decide +kernel
  have count_block_65 : Nat.count Nat.Prime 6771 = 871 :=
    count_step 6643 6771 856 15 (by decide) (by decide) count_block_64 delta_block_65
  have delta_block_66 : cntP 6771 (6899 - 6771) = 15 := by decide +kernel
  have count_block_66 : Nat.count Nat.Prime 6899 = 886 :=
    count_step 6771 6899 871 15 (by decide) (by decide) count_block_65 delta_block_66
  have delta_block_67 : cntP 6899 (7027 - 6899) = 17 := by decide +kernel
  have count_block_67 : Nat.count Nat.Prime 7027 = 903 :=
    count_step 6899 7027 886 17 (by decide) (by decide) count_block_66 delta_block_67
  have delta_block_68 : cntP 7027 (7155 - 7027) = 12 := by decide +kernel
  have count_block_68 : Nat.count Nat.Prime 7155 = 915 :=
    count_step 7027 7155 903 12 (by decide) (by decide) count_block_67 delta_block_68
  have delta_block_69 : cntP 7155 (7211 - 7155) = 5 := by decide +kernel
  have count_919 : Nat.count Nat.Prime 7211 = 920 :=
    count_step 7155 7211 915 5 (by decide) (by decide) count_block_68 delta_block_69
  have delta_block_70 : cntP 7211 (7307 - 7211) = 10 := by decide +kernel
  have count_929 : Nat.count Nat.Prime 7307 = 930 :=
    count_step 7211 7307 920 10 (by decide) (by decide) count_919 delta_block_70
  have delta_block_71 : cntP 7307 (7435 - 7307) = 12 := by decide +kernel
  have count_block_71 : Nat.count Nat.Prime 7435 = 942 :=
    count_step 7307 7435 930 12 (by decide) (by decide) count_929 delta_block_71
  have delta_block_72 : cntP 7435 (7563 - 7435) = 18 := by decide +kernel
  have count_block_72 : Nat.count Nat.Prime 7563 = 960 :=
    count_step 7435 7563 942 18 (by decide) (by decide) count_block_71 delta_block_72
  have delta_block_73 : cntP 7563 (7691 - 7563) = 15 := by decide +kernel
  have count_block_73 : Nat.count Nat.Prime 7691 = 975 :=
    count_step 7563 7691 960 15 (by decide) (by decide) count_block_72 delta_block_73
  have delta_block_74 : cntP 7691 (7819 - 7691) = 13 := by decide +kernel
  have count_block_74 : Nat.count Nat.Prime 7819 = 988 :=
    count_step 7691 7819 975 13 (by decide) (by decide) count_block_73 delta_block_74
  have delta_block_75 : cntP 7819 (7947 - 7819) = 15 := by decide +kernel
  have count_block_75 : Nat.count Nat.Prime 7947 = 1003 :=
    count_step 7819 7947 988 15 (by decide) (by decide) count_block_74 delta_block_75
  have delta_block_76 : cntP 7947 (8075 - 7947) = 11 := by decide +kernel
  have count_block_76 : Nat.count Nat.Prime 8075 = 1014 :=
    count_step 7947 8075 1003 11 (by decide) (by decide) count_block_75 delta_block_76
  have delta_block_77 : cntP 8075 (8203 - 8075) = 14 := by decide +kernel
  have count_block_77 : Nat.count Nat.Prime 8203 = 1028 :=
    count_step 8075 8203 1014 14 (by decide) (by decide) count_block_76 delta_block_77
  have delta_block_78 : cntP 8203 (8331 - 8203) = 17 := by decide +kernel
  have count_block_78 : Nat.count Nat.Prime 8331 = 1045 :=
    count_step 8203 8331 1028 17 (by decide) (by decide) count_block_77 delta_block_78
  have delta_block_79 : cntP 8331 (8459 - 8331) = 12 := by decide +kernel
  have count_block_79 : Nat.count Nat.Prime 8459 = 1057 :=
    count_step 8331 8459 1045 12 (by decide) (by decide) count_block_78 delta_block_79
  have delta_block_80 : cntP 8459 (8587 - 8459) = 12 := by decide +kernel
  have count_block_80 : Nat.count Nat.Prime 8587 = 1069 :=
    count_step 8459 8587 1057 12 (by decide) (by decide) count_block_79 delta_block_80
  have delta_block_81 : cntP 8587 (8715 - 8587) = 17 := by decide +kernel
  have count_block_81 : Nat.count Nat.Prime 8715 = 1086 :=
    count_step 8587 8715 1069 17 (by decide) (by decide) count_block_80 delta_block_81
  have delta_block_82 : cntP 8715 (8843 - 8715) = 16 := by decide +kernel
  have count_block_82 : Nat.count Nat.Prime 8843 = 1102 :=
    count_step 8715 8843 1086 16 (by decide) (by decide) count_block_81 delta_block_82
  have delta_block_83 : cntP 8843 (8971 - 8843) = 13 := by decide +kernel
  have count_block_83 : Nat.count Nat.Prime 8971 = 1115 :=
    count_step 8843 8971 1102 13 (by decide) (by decide) count_block_82 delta_block_83
  have delta_block_84 : cntP 8971 (9099 - 8971) = 13 := by decide +kernel
  have count_block_84 : Nat.count Nat.Prime 9099 = 1128 :=
    count_step 8971 9099 1115 13 (by decide) (by decide) count_block_83 delta_block_84
  have delta_block_85 : cntP 9099 (9227 - 9099) = 15 := by decide +kernel
  have count_block_85 : Nat.count Nat.Prime 9227 = 1143 :=
    count_step 9099 9227 1128 15 (by decide) (by decide) count_block_84 delta_block_85
  have delta_block_86 : cntP 9227 (9355 - 9227) = 15 := by decide +kernel
  have count_block_86 : Nat.count Nat.Prime 9355 = 1158 :=
    count_step 9227 9355 1143 15 (by decide) (by decide) count_block_85 delta_block_86
  have delta_block_87 : cntP 9355 (9483 - 9355) = 17 := by decide +kernel
  have count_block_87 : Nat.count Nat.Prime 9483 = 1175 :=
    count_step 9355 9483 1158 17 (by decide) (by decide) count_block_86 delta_block_87
  have delta_block_88 : cntP 9483 (9611 - 9483) = 10 := by decide +kernel
  have count_block_88 : Nat.count Nat.Prime 9611 = 1185 :=
    count_step 9483 9611 1175 10 (by decide) (by decide) count_block_87 delta_block_88
  have delta_block_89 : cntP 9611 (9629 - 9611) = 3 := by decide +kernel
  have count_1187 : Nat.count Nat.Prime 9629 = 1188 :=
    count_step 9611 9629 1185 3 (by decide) (by decide) count_block_88 delta_block_89
  have delta_block_90 : cntP 9629 (9757 - 9629) = 15 := by decide +kernel
  have count_block_90 : Nat.count Nat.Prime 9757 = 1203 :=
    count_step 9629 9757 1188 15 (by decide) (by decide) count_1187 delta_block_90
  have delta_block_91 : cntP 9757 (9885 - 9757) = 16 := by decide +kernel
  have count_block_91 : Nat.count Nat.Prime 9885 = 1219 :=
    count_step 9757 9885 1203 16 (by decide) (by decide) count_block_90 delta_block_91
  have delta_block_92 : cntP 9885 (10013 - 9885) = 12 := by decide +kernel
  have count_block_92 : Nat.count Nat.Prime 10013 = 1231 :=
    count_step 9885 10013 1219 12 (by decide) (by decide) count_block_91 delta_block_92
  have delta_block_93 : cntP 10013 (10141 - 10013) = 13 := by decide +kernel
  have count_block_93 : Nat.count Nat.Prime 10141 = 1244 :=
    count_step 10013 10141 1231 13 (by decide) (by decide) count_block_92 delta_block_93
  have delta_block_94 : cntP 10141 (10269 - 10141) = 15 := by decide +kernel
  have count_block_94 : Nat.count Nat.Prime 10269 = 1259 :=
    count_step 10141 10269 1244 15 (by decide) (by decide) count_block_93 delta_block_94
  have delta_block_95 : cntP 10269 (10397 - 10269) = 14 := by decide +kernel
  have count_block_95 : Nat.count Nat.Prime 10397 = 1273 :=
    count_step 10269 10397 1259 14 (by decide) (by decide) count_block_94 delta_block_95
  have delta_block_96 : cntP 10397 (10525 - 10397) = 13 := by decide +kernel
  have count_block_96 : Nat.count Nat.Prime 10525 = 1286 :=
    count_step 10397 10525 1273 13 (by decide) (by decide) count_block_95 delta_block_96
  have delta_block_97 : cntP 10525 (10653 - 10525) = 13 := by decide +kernel
  have count_block_97 : Nat.count Nat.Prime 10653 = 1299 :=
    count_step 10525 10653 1286 13 (by decide) (by decide) count_block_96 delta_block_97
  have delta_block_98 : cntP 10653 (10709 - 10653) = 5 := by decide +kernel
  have count_1303 : Nat.count Nat.Prime 10709 = 1304 :=
    count_step 10653 10709 1299 5 (by decide) (by decide) count_block_97 delta_block_98
  have delta_block_99 : cntP 10709 (10837 - 10709) = 12 := by decide +kernel
  have count_block_99 : Nat.count Nat.Prime 10837 = 1316 :=
    count_step 10709 10837 1304 12 (by decide) (by decide) count_1303 delta_block_99
  have delta_block_100 : cntP 10837 (10965 - 10837) = 15 := by decide +kernel
  have count_block_100 : Nat.count Nat.Prime 10965 = 1331 :=
    count_step 10837 10965 1316 15 (by decide) (by decide) count_block_99 delta_block_100
  have delta_block_101 : cntP 10965 (11093 - 10965) = 13 := by decide +kernel
  have count_block_101 : Nat.count Nat.Prime 11093 = 1344 :=
    count_step 10965 11093 1331 13 (by decide) (by decide) count_block_100 delta_block_101
  have delta_block_102 : cntP 11093 (11221 - 11093) = 13 := by decide +kernel
  have count_block_102 : Nat.count Nat.Prime 11221 = 1357 :=
    count_step 11093 11221 1344 13 (by decide) (by decide) count_block_101 delta_block_102
  have delta_block_103 : cntP 11221 (11349 - 11221) = 13 := by decide +kernel
  have count_block_103 : Nat.count Nat.Prime 11349 = 1370 :=
    count_step 11221 11349 1357 13 (by decide) (by decide) count_block_102 delta_block_103
  have delta_block_104 : cntP 11349 (11477 - 11349) = 13 := by decide +kernel
  have count_block_104 : Nat.count Nat.Prime 11477 = 1383 :=
    count_step 11349 11477 1370 13 (by decide) (by decide) count_block_103 delta_block_104
  have delta_block_105 : cntP 11477 (11605 - 11477) = 13 := by decide +kernel
  have count_block_105 : Nat.count Nat.Prime 11605 = 1396 :=
    count_step 11477 11605 1383 13 (by decide) (by decide) count_block_104 delta_block_105
  have delta_block_106 : cntP 11605 (11733 - 11605) = 12 := by decide +kernel
  have count_block_106 : Nat.count Nat.Prime 11733 = 1408 :=
    count_step 11605 11733 1396 12 (by decide) (by decide) count_block_105 delta_block_106
  have delta_block_107 : cntP 11733 (11861 - 11733) = 13 := by decide +kernel
  have count_block_107 : Nat.count Nat.Prime 11861 = 1421 :=
    count_step 11733 11861 1408 13 (by decide) (by decide) count_block_106 delta_block_107
  have delta_block_108 : cntP 11861 (11939 - 11861) = 9 := by decide +kernel
  have count_1429 : Nat.count Nat.Prime 11939 = 1430 :=
    count_step 11861 11939 1421 9 (by decide) (by decide) count_block_107 delta_block_108
  have delta_block_109 : cntP 11939 (12067 - 11939) = 14 := by decide +kernel
  have count_block_109 : Nat.count Nat.Prime 12067 = 1444 :=
    count_step 11939 12067 1430 14 (by decide) (by decide) count_1429 delta_block_109
  have delta_block_110 : cntP 12067 (12107 - 12067) = 4 := by decide +kernel
  have count_1447 : Nat.count Nat.Prime 12107 = 1448 :=
    count_step 12067 12107 1444 4 (by decide) (by decide) count_block_109 delta_block_110
  exact ⟨count_3, count_5, count_11, count_31, count_41, count_43, count_47, count_67, count_79, count_107, count_199, count_223, count_251, count_263, count_311, count_313, count_461, count_467, count_499, count_577, count_599, count_727, count_743, count_797, count_919, count_929, count_1187, count_1303, count_1429, count_1447⟩

lemma count_3 : Nat.count Nat.Prime 11 = 4 := count_all.1

lemma count_5 : Nat.count Nat.Prime 17 = 6 := count_all.2.1

lemma count_11 : Nat.count Nat.Prime 41 = 12 := count_all.2.2.1

lemma count_31 : Nat.count Nat.Prime 137 = 32 := count_all.2.2.2.1

lemma count_41 : Nat.count Nat.Prime 191 = 42 := count_all.2.2.2.2.1

lemma count_43 : Nat.count Nat.Prime 197 = 44 := count_all.2.2.2.2.2.1

lemma count_47 : Nat.count Nat.Prime 227 = 48 := count_all.2.2.2.2.2.2.1

lemma count_67 : Nat.count Nat.Prime 347 = 68 := count_all.2.2.2.2.2.2.2.1

lemma count_79 : Nat.count Nat.Prime 419 = 80 := count_all.2.2.2.2.2.2.2.2.1

lemma count_107 : Nat.count Nat.Prime 599 = 108 := count_all.2.2.2.2.2.2.2.2.2.1

lemma count_199 : Nat.count Nat.Prime 1229 = 200 := count_all.2.2.2.2.2.2.2.2.2.2.1

lemma count_223 : Nat.count Nat.Prime 1427 = 224 := count_all.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_251 : Nat.count Nat.Prime 1607 = 252 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_263 : Nat.count Nat.Prime 1697 = 264 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_311 : Nat.count Nat.Prime 2081 = 312 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_313 : Nat.count Nat.Prime 2087 = 314 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_461 : Nat.count Nat.Prime 3299 = 462 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_467 : Nat.count Nat.Prime 3329 = 468 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_499 : Nat.count Nat.Prime 3581 = 500 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_577 : Nat.count Nat.Prime 4229 = 578 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_599 : Nat.count Nat.Prime 4421 = 600 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_727 : Nat.count Nat.Prime 5519 = 728 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_743 : Nat.count Nat.Prime 5657 = 744 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_797 : Nat.count Nat.Prime 6131 = 798 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_919 : Nat.count Nat.Prime 7211 = 920 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_929 : Nat.count Nat.Prime 7307 = 930 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_1187 : Nat.count Nat.Prime 9629 = 1188 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_1303 : Nat.count Nat.Prime 10709 = 1304 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_1429 : Nat.count Nat.Prime 11939 = 1430 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma count_1447 : Nat.count Nat.Prime 12107 = 1448 := count_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end NthCert

theorem nth_3 : Nat.nth Nat.Prime (3 + 1) = 11 := by
  rw [show 3 + 1 = Nat.count Nat.Prime 11 from NthCert.count_3.symm]
  exact Nat.nth_count ((NthCert.isP_iff 11 (by decide)).mp (by decide +kernel))

theorem nth_5 : Nat.nth Nat.Prime (5 + 1) = 17 := by
  rw [show 5 + 1 = Nat.count Nat.Prime 17 from NthCert.count_5.symm]
  exact Nat.nth_count ((NthCert.isP_iff 17 (by decide)).mp (by decide +kernel))

theorem nth_11 : Nat.nth Nat.Prime (11 + 1) = 41 := by
  rw [show 11 + 1 = Nat.count Nat.Prime 41 from NthCert.count_11.symm]
  exact Nat.nth_count ((NthCert.isP_iff 41 (by decide)).mp (by decide +kernel))

theorem nth_31 : Nat.nth Nat.Prime (31 + 1) = 137 := by
  rw [show 31 + 1 = Nat.count Nat.Prime 137 from NthCert.count_31.symm]
  exact Nat.nth_count ((NthCert.isP_iff 137 (by decide)).mp (by decide +kernel))

theorem nth_41 : Nat.nth Nat.Prime (41 + 1) = 191 := by
  rw [show 41 + 1 = Nat.count Nat.Prime 191 from NthCert.count_41.symm]
  exact Nat.nth_count ((NthCert.isP_iff 191 (by decide)).mp (by decide +kernel))

theorem nth_43 : Nat.nth Nat.Prime (43 + 1) = 197 := by
  rw [show 43 + 1 = Nat.count Nat.Prime 197 from NthCert.count_43.symm]
  exact Nat.nth_count ((NthCert.isP_iff 197 (by decide)).mp (by decide +kernel))

theorem nth_47 : Nat.nth Nat.Prime (47 + 1) = 227 := by
  rw [show 47 + 1 = Nat.count Nat.Prime 227 from NthCert.count_47.symm]
  exact Nat.nth_count ((NthCert.isP_iff 227 (by decide)).mp (by decide +kernel))

theorem nth_67 : Nat.nth Nat.Prime (67 + 1) = 347 := by
  rw [show 67 + 1 = Nat.count Nat.Prime 347 from NthCert.count_67.symm]
  exact Nat.nth_count ((NthCert.isP_iff 347 (by decide)).mp (by decide +kernel))

theorem nth_79 : Nat.nth Nat.Prime (79 + 1) = 419 := by
  rw [show 79 + 1 = Nat.count Nat.Prime 419 from NthCert.count_79.symm]
  exact Nat.nth_count ((NthCert.isP_iff 419 (by decide)).mp (by decide +kernel))

theorem nth_107 : Nat.nth Nat.Prime (107 + 1) = 599 := by
  rw [show 107 + 1 = Nat.count Nat.Prime 599 from NthCert.count_107.symm]
  exact Nat.nth_count ((NthCert.isP_iff 599 (by decide)).mp (by decide +kernel))

theorem nth_199 : Nat.nth Nat.Prime (199 + 1) = 1229 := by
  rw [show 199 + 1 = Nat.count Nat.Prime 1229 from NthCert.count_199.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1229 (by decide)).mp (by decide +kernel))

theorem nth_223 : Nat.nth Nat.Prime (223 + 1) = 1427 := by
  rw [show 223 + 1 = Nat.count Nat.Prime 1427 from NthCert.count_223.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1427 (by decide)).mp (by decide +kernel))

theorem nth_251 : Nat.nth Nat.Prime (251 + 1) = 1607 := by
  rw [show 251 + 1 = Nat.count Nat.Prime 1607 from NthCert.count_251.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1607 (by decide)).mp (by decide +kernel))

theorem nth_263 : Nat.nth Nat.Prime (263 + 1) = 1697 := by
  rw [show 263 + 1 = Nat.count Nat.Prime 1697 from NthCert.count_263.symm]
  exact Nat.nth_count ((NthCert.isP_iff 1697 (by decide)).mp (by decide +kernel))

theorem nth_311 : Nat.nth Nat.Prime (311 + 1) = 2081 := by
  rw [show 311 + 1 = Nat.count Nat.Prime 2081 from NthCert.count_311.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2081 (by decide)).mp (by decide +kernel))

theorem nth_313 : Nat.nth Nat.Prime (313 + 1) = 2087 := by
  rw [show 313 + 1 = Nat.count Nat.Prime 2087 from NthCert.count_313.symm]
  exact Nat.nth_count ((NthCert.isP_iff 2087 (by decide)).mp (by decide +kernel))

theorem nth_461 : Nat.nth Nat.Prime (461 + 1) = 3299 := by
  rw [show 461 + 1 = Nat.count Nat.Prime 3299 from NthCert.count_461.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3299 (by decide)).mp (by decide +kernel))

theorem nth_467 : Nat.nth Nat.Prime (467 + 1) = 3329 := by
  rw [show 467 + 1 = Nat.count Nat.Prime 3329 from NthCert.count_467.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3329 (by decide)).mp (by decide +kernel))

theorem nth_499 : Nat.nth Nat.Prime (499 + 1) = 3581 := by
  rw [show 499 + 1 = Nat.count Nat.Prime 3581 from NthCert.count_499.symm]
  exact Nat.nth_count ((NthCert.isP_iff 3581 (by decide)).mp (by decide +kernel))

theorem nth_577 : Nat.nth Nat.Prime (577 + 1) = 4229 := by
  rw [show 577 + 1 = Nat.count Nat.Prime 4229 from NthCert.count_577.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4229 (by decide)).mp (by decide +kernel))

theorem nth_599 : Nat.nth Nat.Prime (599 + 1) = 4421 := by
  rw [show 599 + 1 = Nat.count Nat.Prime 4421 from NthCert.count_599.symm]
  exact Nat.nth_count ((NthCert.isP_iff 4421 (by decide)).mp (by decide +kernel))

theorem nth_727 : Nat.nth Nat.Prime (727 + 1) = 5519 := by
  rw [show 727 + 1 = Nat.count Nat.Prime 5519 from NthCert.count_727.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5519 (by decide)).mp (by decide +kernel))

theorem nth_743 : Nat.nth Nat.Prime (743 + 1) = 5657 := by
  rw [show 743 + 1 = Nat.count Nat.Prime 5657 from NthCert.count_743.symm]
  exact Nat.nth_count ((NthCert.isP_iff 5657 (by decide)).mp (by decide +kernel))

theorem nth_797 : Nat.nth Nat.Prime (797 + 1) = 6131 := by
  rw [show 797 + 1 = Nat.count Nat.Prime 6131 from NthCert.count_797.symm]
  exact Nat.nth_count ((NthCert.isP_iff 6131 (by decide)).mp (by decide +kernel))

theorem nth_919 : Nat.nth Nat.Prime (919 + 1) = 7211 := by
  rw [show 919 + 1 = Nat.count Nat.Prime 7211 from NthCert.count_919.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7211 (by decide)).mp (by decide +kernel))

theorem nth_929 : Nat.nth Nat.Prime (929 + 1) = 7307 := by
  rw [show 929 + 1 = Nat.count Nat.Prime 7307 from NthCert.count_929.symm]
  exact Nat.nth_count ((NthCert.isP_iff 7307 (by decide)).mp (by decide +kernel))

theorem nth_1187 : Nat.nth Nat.Prime (1187 + 1) = 9629 := by
  rw [show 1187 + 1 = Nat.count Nat.Prime 9629 from NthCert.count_1187.symm]
  exact Nat.nth_count ((NthCert.isP_iff 9629 (by decide)).mp (by decide +kernel))

theorem nth_1303 : Nat.nth Nat.Prime (1303 + 1) = 10709 := by
  rw [show 1303 + 1 = Nat.count Nat.Prime 10709 from NthCert.count_1303.symm]
  exact Nat.nth_count ((NthCert.isP_iff 10709 (by decide)).mp (by decide +kernel))

theorem nth_1429 : Nat.nth Nat.Prime (1429 + 1) = 11939 := by
  rw [show 1429 + 1 = Nat.count Nat.Prime 11939 from NthCert.count_1429.symm]
  exact Nat.nth_count ((NthCert.isP_iff 11939 (by decide)).mp (by decide +kernel))

theorem nth_1447 : Nat.nth Nat.Prime (1447 + 1) = 12107 := by
  rw [show 1447 + 1 = Nat.count Nat.Prime 12107 from NthCert.count_1447.symm]
  exact Nat.nth_count ((NthCert.isP_iff 12107 (by decide)).mp (by decide +kernel))

end OMA.A236566CheckedRange


namespace OMA.A236566CheckedRange

def nthValue : ℕ → ℕ
  | 3 => 11
  | 5 => 17
  | 11 => 41
  | 31 => 137
  | 41 => 191
  | 43 => 197
  | 47 => 227
  | 67 => 347
  | 79 => 419
  | 107 => 599
  | 199 => 1229
  | 223 => 1427
  | 251 => 1607
  | 263 => 1697
  | 311 => 2081
  | 313 => 2087
  | 461 => 3299
  | 467 => 3329
  | 499 => 3581
  | 577 => 4229
  | 599 => 4421
  | 727 => 5519
  | 743 => 5657
  | 797 => 6131
  | 919 => 7211
  | 929 => 7307
  | 1187 => 9629
  | 1303 => 10709
  | 1429 => 11939
  | 1447 => 12107
  | _ => 0

def supported : Finset ℕ := {3, 5, 11, 31, 41, 43, 47, 67, 79, 107, 199, 223, 251, 263, 311, 313, 461, 467, 499, 577, 599, 727, 743, 797, 919, 929, 1187, 1303, 1429, 1447}

def RawGood (n p q : ℕ) : Prop :=
  p ∈ supported ∧ p.Prime ∧ q.Prime ∧ (nthValue p + 2).Prime ∧
    2 * n + 1 = 2 * p + q


theorem supported_primes (p : ℕ) (hp : p ∈ supported) :
    p.Prime ∧ (nthValue p + 2).Prime := by
  simp only [supported, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(NthCert.isP_iff 3 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 3 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 5 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 5 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 11 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 11 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 31 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 31 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 41 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 41 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 43 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 43 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 47 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 47 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 67 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 67 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 79 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 79 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 107 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 107 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 199 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 199 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 223 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 223 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 251 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 251 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 263 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 263 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 311 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 311 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 313 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 313 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 461 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 461 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 467 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 467 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 499 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 499 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 577 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 577 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 599 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 599 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 727 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 727 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 743 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 743 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 797 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 797 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 919 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 919 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 929 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 929 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 1187 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 1187 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 1303 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 1303 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 1429 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 1429 + 2) (by decide)).mp (by decide +kernel)⟩
  · exact ⟨(NthCert.isP_iff 1447 (by decide)).mp (by decide +kernel),
      (NthCert.isP_iff (nthValue 1447 + 2) (by decide)).mp (by decide +kernel)⟩

def goodB (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (w.1 ∈ supported) && (decide (w.2 < 12769) &&
    (NthCert.isP w.2 && decide (2 * n + 1 = 2 * w.1 + w.2)))

theorem goodB_sound (n : ℕ) (w : ℕ × ℕ) (h : goodB n w = true) :
    RawGood n w.1 w.2 := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hp, htwin⟩ := supported_primes w.1 h1
  exact ⟨h1, hp, (NthCert.isP_iff w.2 h2).mp h3, htwin, h4⟩

/-- Every entry certifies the next integer in the interval. -/
def checkList : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => goodB n w && checkList (n + 1) ws

theorem checkList_sound : ∀ (ws : List (ℕ × ℕ)) (n : ℕ), checkList n ws = true →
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

def w0 : List (ℕ × ℕ) := [(5, 53), (3, 59), (3, 61), (5, 59), (5, 61), (3, 67), (11, 53), (3, 71), (3, 73), (5, 71), (5, 73), (3, 79), (41, 5), (3, 83), (31, 29), (5, 83), (3, 89), (43, 11), (5, 89), (11, 79), (3, 97), (11, 83), (3, 101), (3, 103), (5, 101), (3, 107), (3, 109), (5, 107), (3, 113), (31, 59), (5, 113), (11, 103), (43, 41), (11, 107), (11, 109), (3, 127), (11, 113), (3, 131), (43, 53), (5, 131), (3, 137), (3, 139), (5, 137), (5, 139), (31, 89), (11, 131), (3, 149), (3, 151), (5, 149), (5, 151)]
theorem len0 : w0.length = 50 := rfl

def w1 : List (ℕ × ℕ) := [(3, 157), (31, 103), (5, 157), (3, 163), (11, 149), (3, 167), (31, 113), (5, 167), (3, 173), (67, 47), (5, 173), (3, 179), (3, 181), (5, 179), (5, 181), (31, 131), (11, 173), (3, 191), (3, 193), (5, 191), (3, 197), (3, 199), (5, 197), (5, 199), (31, 149), (11, 191), (11, 193), (3, 211), (11, 197), (5, 211), (43, 137), (31, 163), (107, 13), (3, 223), (41, 149), (3, 227), (3, 229), (5, 227), (3, 233), (31, 179), (5, 233), (3, 239), (3, 241), (5, 239), (5, 241), (31, 191), (11, 233), (3, 251), (31, 197), (5, 251)]
theorem len1 : w1.length = 50 := rfl

def w2 : List (ℕ × ℕ) := [(3, 257), (43, 179), (5, 257), (3, 263), (67, 137), (5, 263), (3, 269), (3, 271), (5, 269), (5, 271), (3, 277), (11, 263), (3, 281), (3, 283), (5, 281), (5, 283), (31, 233), (43, 211), (3, 293), (31, 239), (5, 293), (11, 283), (67, 173), (41, 227), (41, 229), (3, 307), (11, 293), (3, 311), (3, 313), (5, 311), (3, 317), (31, 263), (5, 317), (11, 307), (31, 269), (11, 311), (11, 313), (3, 331), (11, 317), (5, 331), (3, 337), (31, 283), (5, 337), (43, 263), (41, 269), (3, 347), (3, 349), (5, 347), (3, 353), (67, 227)]
theorem len2 : w2.length = 50 := rfl

def w3 : List (ℕ × ℕ) := [(5, 353), (3, 359), (43, 281), (5, 359), (11, 349), (3, 367), (11, 353), (5, 367), (3, 373), (11, 359), (5, 373), (3, 379), (47, 293), (3, 383), (67, 257), (5, 383), (3, 389), (43, 311), (5, 389), (11, 379), (3, 397), (11, 383), (3, 401), (31, 347), (5, 401), (41, 331), (3, 409), (43, 331), (5, 409), (31, 359), (11, 401), (3, 419), (3, 421), (5, 419), (5, 421), (43, 347), (31, 373), (3, 431), (3, 433), (5, 431), (5, 433), (3, 439), (47, 353), (3, 443), (31, 389), (5, 443), (3, 449), (199, 59), (5, 449), (11, 439)]
theorem len3 : w3.length = 50 := rfl

def w4 : List (ℕ × ℕ) := [(3, 457), (11, 443), (3, 461), (3, 463), (5, 461), (3, 467), (43, 389), (5, 467), (11, 457), (31, 419), (11, 461), (3, 479), (43, 401), (5, 479), (41, 409), (3, 487), (31, 433), (3, 491), (199, 101), (5, 491), (41, 421), (3, 499), (43, 421), (3, 503), (31, 449), (5, 503), (3, 509), (43, 431), (5, 509), (11, 499), (31, 461), (11, 503), (3, 521), (3, 523), (5, 521), (5, 523), (43, 449), (47, 443), (41, 457), (31, 479), (11, 521), (11, 523), (3, 541), (31, 487), (5, 541), (3, 547), (47, 461), (5, 547), (79, 401), (31, 499)]
theorem len4 : w4.length = 50 := rfl

def w5 : List (ℕ × ℕ) := [(3, 557), (31, 503), (5, 557), (3, 563), (31, 509), (5, 563), (3, 569), (3, 571), (5, 569), (5, 571), (3, 577), (11, 563), (5, 577), (43, 503), (11, 569), (3, 587), (43, 509), (5, 587), (3, 593), (67, 467), (5, 593), (3, 599), (3, 601), (5, 599), (5, 601), (3, 607), (11, 593), (5, 607), (3, 613), (11, 599), (3, 617), (3, 619), (5, 617), (5, 619), (31, 569), (31, 571), (11, 613), (3, 631), (11, 617), (5, 631), (43, 557), (41, 563), (3, 641), (3, 643), (5, 641), (3, 647), (31, 593), (5, 647), (3, 653), (31, 599)]
theorem len5 : w5.length = 50 := rfl

def w6 : List (ℕ × ℕ) := [(5, 653), (3, 659), (3, 661), (5, 659), (5, 661), (43, 587), (11, 653), (107, 463), (3, 673), (11, 659), (3, 677), (43, 599), (5, 677), (3, 683), (67, 557), (5, 683), (11, 673), (3, 691), (11, 677), (5, 691), (31, 641), (11, 683), (3, 701), (31, 647), (5, 701), (11, 691), (3, 709), (43, 631), (5, 709), (31, 659), (11, 701), (3, 719), (43, 641), (5, 719), (11, 709), (3, 727), (31, 673), (5, 727), (3, 733), (11, 719), (5, 733), (3, 739), (43, 661), (3, 743), (67, 617), (5, 743), (11, 733), (3, 751), (41, 677), (5, 751)]
theorem len6 : w6.length = 50 := rfl

def w7 : List (ℕ × ℕ) := [(3, 757), (11, 743), (3, 761), (43, 683), (5, 761), (11, 751), (3, 769), (43, 691), (3, 773), (31, 719), (5, 773), (47, 691), (43, 701), (31, 727), (11, 769), (3, 787), (11, 773), (5, 787), (79, 641), (31, 739), (3, 797), (31, 743), (5, 797), (11, 787), (67, 677), (31, 751), (3, 809), (3, 811), (5, 809), (5, 811), (31, 761), (41, 743), (3, 821), (3, 823), (5, 821), (3, 827), (3, 829), (5, 827), (5, 829), (79, 683), (11, 821), (3, 839), (43, 761), (5, 839), (11, 829), (67, 719), (41, 773), (107, 643), (3, 853), (11, 839)]
theorem len7 : w7.length = 50 := rfl

def w8 : List (ℕ × ℕ) := [(3, 857), (3, 859), (5, 857), (3, 863), (31, 809), (5, 863), (11, 853), (67, 743), (11, 857), (11, 859), (3, 877), (11, 863), (3, 881), (3, 883), (5, 881), (3, 887), (43, 809), (5, 887), (11, 877), (31, 839), (11, 881), (11, 883), (43, 821), (11, 887), (41, 829), (3, 907), (31, 853), (3, 911), (31, 857), (5, 911), (47, 829), (3, 919), (79, 769), (5, 919), (67, 797), (11, 911), (3, 929), (223, 491), (5, 929), (11, 919), (3, 937), (31, 883), (3, 941), (31, 887), (5, 941), (3, 947), (67, 821), (5, 947), (3, 953), (67, 827)]
theorem len8 : w8.length = 50 := rfl

def w9 : List (ℕ × ℕ) := [(5, 953), (41, 883), (43, 881), (11, 947), (47, 877), (3, 967), (11, 953), (3, 971), (79, 821), (5, 971), (3, 977), (79, 827), (5, 977), (3, 983), (31, 929), (5, 983), (311, 373), (3, 991), (11, 977), (5, 991), (3, 997), (11, 983), (5, 997), (31, 947), (41, 929), (11, 991), (3, 1009), (67, 883), (3, 1013), (67, 887), (5, 1013), (3, 1019), (3, 1021), (5, 1019), (5, 1021), (31, 971), (11, 1013), (3, 1031), (3, 1033), (5, 1031), (5, 1033), (3, 1039), (47, 953), (5, 1039), (199, 653), (11, 1031), (3, 1049), (3, 1051), (5, 1049), (5, 1051)]
theorem len9 : w9.length = 50 := rfl

def w10 : List (ℕ × ℕ) := [(43, 977), (41, 983), (3, 1061), (3, 1063), (5, 1061), (5, 1063), (3, 1069), (43, 991), (5, 1069), (31, 1019), (11, 1061), (11, 1063), (67, 953), (199, 691), (11, 1069), (3, 1087), (31, 1033), (3, 1091), (3, 1093), (5, 1091), (3, 1097), (43, 1019), (5, 1097), (3, 1103), (31, 1049), (5, 1103), (3, 1109), (43, 1031), (5, 1109), (41, 1039), (3, 1117), (11, 1103), (5, 1117), (3, 1123), (11, 1109), (5, 1123), (3, 1129), (43, 1051), (5, 1129), (79, 983), (41, 1061), (11, 1123), (43, 1061), (31, 1087), (11, 1129), (31, 1091), (31, 1093), (3, 1151), (3, 1153), (5, 1151)]
theorem len10 : w10.length = 50 := rfl

def w11 : List (ℕ × ℕ) := [(5, 1153), (31, 1103), (67, 1033), (3, 1163), (31, 1109), (5, 1163), (11, 1153), (3, 1171), (31, 1117), (5, 1171), (43, 1097), (11, 1163), (3, 1181), (43, 1103), (5, 1181), (3, 1187), (43, 1109), (5, 1187), (3, 1193), (577, 47), (5, 1193), (41, 1123), (3, 1201), (11, 1187), (5, 1201), (31, 1151), (11, 1193), (47, 1123), (3, 1213), (67, 1087), (3, 1217), (31, 1163), (5, 1217), (3, 1223), (67, 1097), (5, 1223), (3, 1229), (3, 1231), (5, 1229), (5, 1231), (3, 1237), (11, 1223), (5, 1237), (31, 1187), (11, 1229), (11, 1231), (3, 1249), (43, 1171), (5, 1249), (79, 1103)]
theorem len11 : w11.length = 50 := rfl

def w12 : List (ℕ × ℕ) := [(31, 1201), (3, 1259), (43, 1181), (5, 1259), (11, 1249), (43, 1187), (31, 1213), (107, 1063), (31, 1217), (11, 1259), (3, 1277), (3, 1279), (5, 1277), (3, 1283), (31, 1229), (5, 1283), (3, 1289), (3, 1291), (5, 1289), (5, 1291), (3, 1297), (11, 1283), (3, 1301), (3, 1303), (5, 1301), (3, 1307), (43, 1229), (5, 1307), (11, 1297), (31, 1259), (11, 1301), (3, 1319), (3, 1321), (5, 1319), (5, 1321), (3, 1327), (43, 1249), (5, 1327), (31, 1277), (11, 1319), (11, 1321), (31, 1283), (67, 1213), (11, 1327), (31, 1289), (31, 1291), (251, 853), (67, 1223), (31, 1297), (41, 1279)]
theorem len12 : w12.length = 50 := rfl

def w13 : List (ℕ × ℕ) := [(31, 1301), (31, 1303), (3, 1361), (31, 1307), (5, 1361), (3, 1367), (43, 1289), (5, 1367), (3, 1373), (31, 1319), (5, 1373), (41, 1303), (3, 1381), (11, 1367), (5, 1381), (43, 1307), (11, 1373), (47, 1303), (223, 953), (41, 1319), (11, 1381), (3, 1399), (43, 1321), (5, 1399), (67, 1277), (43, 1327), (3, 1409), (67, 1283), (5, 1409), (11, 1399), (31, 1361), (67, 1291), (107, 1213), (3, 1423), (11, 1409), (3, 1427), (3, 1429), (5, 1427), (3, 1433), (67, 1307), (5, 1433), (3, 1439), (43, 1361), (5, 1439), (11, 1429), (3, 1447), (11, 1433), (3, 1451), (3, 1453), (5, 1451)]
theorem len13 : w13.length = 50 := rfl

def w14 : List (ℕ × ℕ) := [(5, 1453), (3, 1459), (43, 1381), (5, 1459), (31, 1409), (11, 1451), (11, 1453), (3, 1471), (79, 1321), (5, 1471), (313, 857), (31, 1423), (3, 1481), (3, 1483), (5, 1481), (3, 1487), (3, 1489), (5, 1487), (3, 1493), (31, 1439), (5, 1493), (3, 1499), (67, 1373), (5, 1499), (11, 1489), (31, 1451), (11, 1493), (3, 1511), (43, 1433), (5, 1511), (47, 1429), (43, 1439), (47, 1433), (3, 1523), (79, 1373), (5, 1523), (41, 1453), (3, 1531), (43, 1453), (5, 1531), (31, 1481), (11, 1523), (47, 1453), (3, 1543), (31, 1489), (5, 1543), (3, 1549), (43, 1471), (3, 1553), (31, 1499)]
theorem len14 : w14.length = 50 := rfl

def w15 : List (ℕ × ℕ) := [(5, 1553), (3, 1559), (43, 1481), (5, 1559), (11, 1549), (3, 1567), (11, 1553), (3, 1571), (43, 1493), (5, 1571), (47, 1489), (3, 1579), (47, 1493), (3, 1583), (79, 1433), (5, 1583), (107, 1381), (43, 1511), (199, 1201), (11, 1579), (3, 1597), (11, 1583), (3, 1601), (43, 1523), (5, 1601), (3, 1607), (3, 1609), (5, 1607), (3, 1613), (31, 1559), (5, 1613), (3, 1619), (3, 1621), (5, 1619), (5, 1621), (3, 1627), (11, 1613), (5, 1627), (43, 1553), (11, 1619), (3, 1637), (31, 1583), (5, 1637), (11, 1627), (79, 1493), (41, 1571), (251, 1153), (43, 1571), (11, 1637), (41, 1579)]
theorem len15 : w15.length = 50 := rfl

def w16 : List (ℕ × ℕ) := [(3, 1657), (41, 1583), (5, 1657), (3, 1663), (31, 1609), (3, 1667), (3, 1669), (5, 1667), (5, 1669), (31, 1619), (31, 1621), (11, 1663), (43, 1601), (11, 1667), (11, 1669), (43, 1607), (41, 1613), (107, 1483), (3, 1693), (41, 1619), (3, 1697), (3, 1699), (5, 1697), (5, 1699), (79, 1553), (43, 1627), (3, 1709), (67, 1583), (5, 1709), (11, 1699), (43, 1637), (31, 1663), (3, 1721), (3, 1723), (5, 1721), (5, 1723), (67, 1601), (79, 1579), (3, 1733), (67, 1607), (5, 1733), (11, 1723), (3, 1741), (41, 1667), (5, 1741), (3, 1747), (11, 1733), (5, 1747), (3, 1753), (31, 1699)]
theorem len16 : w16.length = 50 := rfl

def w17 : List (ℕ × ℕ) := [(5, 1753), (3, 1759), (79, 1609), (5, 1759), (31, 1709), (107, 1559), (11, 1753), (79, 1619), (41, 1697), (11, 1759), (3, 1777), (31, 1723), (5, 1777), (3, 1783), (41, 1709), (3, 1787), (3, 1789), (5, 1787), (5, 1789), (67, 1667), (31, 1741), (11, 1783), (3, 1801), (11, 1787), (5, 1801), (223, 1367), (31, 1753), (3, 1811), (43, 1733), (5, 1811), (11, 1801), (79, 1667), (43, 1741), (3, 1823), (67, 1697), (5, 1823), (41, 1753), (3, 1831), (31, 1777), (5, 1831), (67, 1709), (11, 1823), (47, 1753), (31, 1787), (31, 1789), (3, 1847), (67, 1721), (5, 1847), (41, 1777), (499, 863)]
theorem len17 : w17.length = 50 := rfl

def w18 : List (ℕ × ℕ) := [(31, 1801), (41, 1783), (3, 1861), (11, 1847), (5, 1861), (3, 1867), (43, 1789), (3, 1871), (3, 1873), (5, 1871), (3, 1877), (3, 1879), (5, 1877), (5, 1879), (79, 1733), (11, 1871), (3, 1889), (43, 1811), (5, 1889), (11, 1879), (313, 1277), (41, 1823), (3, 1901), (31, 1847), (5, 1901), (3, 1907), (313, 1289), (5, 1907), (3, 1913), (67, 1787), (5, 1913), (47, 1831), (223, 1481), (11, 1907), (251, 1429), (31, 1871), (11, 1913), (3, 1931), (3, 1933), (5, 1931), (5, 1933), (67, 1811), (43, 1861), (41, 1867), (31, 1889), (11, 1931), (3, 1949), (3, 1951), (5, 1949), (5, 1951)]
theorem len18 : w18.length = 50 := rfl

def w19 : List (ℕ × ℕ) := [(31, 1901), (43, 1879), (47, 1873), (31, 1907), (11, 1949), (11, 1951), (31, 1913), (199, 1579), (3, 1973), (67, 1847), (5, 1973), (3, 1979), (43, 1901), (5, 1979), (107, 1777), (3, 1987), (11, 1973), (5, 1987), (3, 1993), (11, 1979), (3, 1997), (3, 1999), (5, 1997), (3, 2003), (31, 1949), (5, 2003), (11, 1993), (3, 2011), (11, 1997), (5, 2011), (3, 2017), (11, 2003), (5, 2017), (79, 1871), (41, 1949), (3, 2027), (3, 2029), (5, 2027), (5, 2029), (31, 1979), (47, 1949), (3, 2039), (67, 1913), (5, 2039), (11, 2029), (223, 1607), (31, 1993), (263, 1531), (3, 2053), (11, 2039)]
theorem len19 : w19.length = 50 := rfl

def w20 : List (ℕ × ℕ) := [(5, 2053), (31, 2003), (47, 1973), (3, 2063), (79, 1913), (5, 2063), (3, 2069), (313, 1451), (5, 2069), (41, 1999), (43, 1997), (11, 2063), (3, 2081), (3, 2083), (5, 2081), (3, 2087), (3, 2089), (5, 2087), (5, 2089), (31, 2039), (11, 2081), (3, 2099), (67, 1973), (5, 2099), (11, 2089), (43, 2027), (31, 2053), (3, 2111), (3, 2113), (5, 2111), (5, 2113), (31, 2063), (67, 1993), (251, 1627), (31, 2069), (11, 2111), (3, 2129), (3, 2131), (5, 2129), (5, 2131), (3, 2137), (31, 2083), (3, 2141), (3, 2143), (5, 2141), (5, 2143), (43, 2069), (47, 2063), (3, 2153), (31, 2099)]
theorem len20 : w20.length = 50 := rfl

def w21 : List (ℕ × ℕ) := [(5, 2153), (11, 2143), (3, 2161), (41, 2087), (5, 2161), (31, 2111), (11, 2153), (47, 2083), (223, 1733), (41, 2099), (11, 2161), (3, 2179), (67, 2053), (5, 2179), (31, 2129), (31, 2131), (41, 2113), (43, 2111), (31, 2137), (11, 2179), (31, 2141), (31, 2143), (47, 2113), (3, 2203), (41, 2129), (3, 2207), (31, 2153), (5, 2207), (3, 2213), (67, 2087), (5, 2213), (11, 2203), (3, 2221), (11, 2207), (5, 2221), (67, 2099), (11, 2213), (47, 2143), (43, 2153), (31, 2179), (3, 2237), (3, 2239), (5, 2237), (3, 2243), (577, 1097), (5, 2243), (47, 2161), (3, 2251), (11, 2237), (5, 2251)]
theorem len21 : w21.length = 50 := rfl

def w22 : List (ℕ × ℕ) := [(67, 2129), (11, 2243), (107, 2053), (31, 2207), (67, 2137), (3, 2267), (3, 2269), (5, 2267), (3, 2273), (499, 1283), (5, 2273), (41, 2203), (3, 2281), (11, 2267), (5, 2281), (3, 2287), (11, 2273), (5, 2287), (3, 2293), (31, 2239), (3, 2297), (31, 2243), (5, 2297), (11, 2287), (79, 2153), (31, 2251), (3, 2309), (3, 2311), (5, 2309), (5, 2311), (43, 2237), (41, 2243), (107, 2113), (31, 2267), (11, 2309), (11, 2311), (31, 2273), (43, 2251), (3, 2333), (67, 2207), (5, 2333), (3, 2339), (3, 2341), (5, 2339), (5, 2341), (3, 2347), (11, 2333), (3, 2351), (31, 2297), (5, 2351)]
theorem len22 : w22.length = 50 := rfl

def w23 : List (ℕ × ℕ) := [(3, 2357), (79, 2207), (5, 2357), (11, 2347), (31, 2309), (11, 2351), (41, 2293), (3, 2371), (11, 2357), (5, 2371), (3, 2377), (67, 2251), (3, 2381), (3, 2383), (5, 2381), (5, 2383), (3, 2389), (43, 2311), (3, 2393), (31, 2339), (5, 2393), (3, 2399), (67, 2273), (5, 2399), (11, 2389), (31, 2351), (11, 2393), (3, 2411), (31, 2357), (5, 2411), (3, 2417), (43, 2339), (5, 2417), (3, 2423), (67, 2297), (5, 2423), (47, 2341), (43, 2351), (11, 2417), (47, 2347), (3, 2437), (11, 2423), (3, 2441), (223, 2003), (5, 2441), (3, 2447), (31, 2393), (5, 2447), (11, 2437), (31, 2399)]
theorem len23 : w23.length = 50 := rfl

def w24 : List (ℕ × ℕ) := [(11, 2441), (3, 2459), (43, 2381), (5, 2459), (41, 2389), (3, 2467), (41, 2393), (5, 2467), (3, 2473), (11, 2459), (3, 2477), (31, 2423), (5, 2477), (11, 2467), (67, 2357), (41, 2411), (11, 2473), (43, 2411), (11, 2477), (107, 2287), (31, 2441), (41, 2423), (107, 2293), (3, 2503), (47, 2417), (5, 2503), (67, 2381), (47, 2423), (41, 2437), (31, 2459), (41, 2441), (11, 2503), (3, 2521), (31, 2467), (5, 2521), (43, 2447), (31, 2473), (3, 2531), (31, 2477), (5, 2531), (11, 2521), (3, 2539), (79, 2389), (3, 2543), (67, 2417), (5, 2543), (3, 2549), (3, 2551), (5, 2549), (5, 2551)]
theorem len24 : w24.length = 50 := rfl

def w25 : List (ℕ × ℕ) := [(3, 2557), (11, 2543), (5, 2557), (79, 2411), (11, 2549), (11, 2551), (67, 2441), (199, 2179), (11, 2557), (67, 2447), (31, 2521), (3, 2579), (223, 2141), (5, 2579), (107, 2377), (31, 2531), (79, 2437), (3, 2591), (3, 2593), (5, 2591), (5, 2593), (31, 2543), (43, 2521), (263, 2083), (31, 2549), (11, 2591), (3, 2609), (43, 2531), (5, 2609), (41, 2539), (3, 2617), (41, 2543), (3, 2621), (43, 2543), (5, 2621), (41, 2551), (43, 2549), (43, 2551), (3, 2633), (31, 2579), (5, 2633), (47, 2551), (577, 1493), (199, 2251), (47, 2557), (3, 2647), (11, 2633), (5, 2647), (223, 2213), (41, 2579)]
theorem len25 : w25.length = 50 := rfl

def w26 : List (ℕ × ℕ) := [(3, 2657), (3, 2659), (5, 2657), (3, 2663), (31, 2609), (5, 2663), (41, 2593), (3, 2671), (11, 2657), (5, 2671), (3, 2677), (11, 2663), (5, 2677), (3, 2683), (41, 2609), (3, 2687), (3, 2689), (5, 2687), (3, 2693), (79, 2543), (5, 2693), (3, 2699), (43, 2621), (5, 2699), (11, 2689), (3, 2707), (11, 2693), (3, 2711), (3, 2713), (5, 2711), (5, 2713), (3, 2719), (47, 2633), (5, 2719), (199, 2333), (11, 2711), (3, 2729), (3, 2731), (5, 2729), (5, 2731), (43, 2657), (31, 2683), (3, 2741), (31, 2687), (5, 2741), (11, 2731), (3, 2749), (43, 2671), (3, 2753), (31, 2699)]
theorem len26 : w26.length = 50 := rfl

def w27 : List (ℕ × ℕ) := [(5, 2753), (41, 2683), (67, 2633), (31, 2707), (11, 2749), (3, 2767), (11, 2753), (5, 2767), (43, 2693), (31, 2719), (3, 2777), (43, 2699), (5, 2777), (11, 2767), (31, 2729), (31, 2731), (3, 2789), (3, 2791), (5, 2789), (5, 2791), (3, 2797), (43, 2719), (3, 2801), (3, 2803), (5, 2801), (5, 2803), (31, 2753), (43, 2731), (11, 2797), (67, 2687), (11, 2801), (3, 2819), (43, 2741), (5, 2819), (41, 2749), (67, 2699), (41, 2753), (263, 2311), (3, 2833), (11, 2819), (3, 2837), (67, 2711), (5, 2837), (3, 2843), (31, 2789), (5, 2843), (11, 2833), (3, 2851), (11, 2837), (5, 2851)]
theorem len27 : w27.length = 50 := rfl

def w28 : List (ℕ × ℕ) := [(3, 2857), (11, 2843), (3, 2861), (79, 2711), (5, 2861), (11, 2851), (43, 2789), (43, 2791), (11, 2857), (31, 2819), (11, 2861), (3, 2879), (43, 2801), (5, 2879), (47, 2797), (3, 2887), (31, 2833), (5, 2887), (31, 2837), (11, 2879), (3, 2897), (31, 2843), (5, 2897), (3, 2903), (67, 2777), (5, 2903), (3, 2909), (1303, 311), (5, 2909), (107, 2707), (3, 2917), (11, 2903), (5, 2917), (43, 2843), (11, 2909), (3, 2927), (67, 2801), (5, 2927), (11, 2917), (31, 2879), (41, 2861), (3, 2939), (43, 2861), (5, 2939), (47, 2857), (67, 2819), (47, 2861), (599, 1759), (3, 2953), (11, 2939)]
theorem len28 : w28.length = 50 := rfl

def w29 : List (ℕ × ℕ) := [(3, 2957), (31, 2903), (5, 2957), (3, 2963), (31, 2909), (5, 2963), (3, 2969), (3, 2971), (5, 2969), (5, 2971), (43, 2897), (11, 2963), (467, 2053), (31, 2927), (11, 2969), (11, 2971), (43, 2909), (47, 2903), (41, 2917), (31, 2939), (43, 2917), (3, 2999), (3, 3001), (5, 2999), (5, 3001), (43, 2927), (31, 2953), (3, 3011), (31, 2957), (5, 3011), (11, 3001), (3, 3019), (499, 2029), (3, 3023), (31, 2969), (5, 3023), (41, 2953), (67, 2903), (41, 2957), (11, 3019), (3, 3037), (11, 3023), (3, 3041), (43, 2963), (5, 3041), (41, 2971), (3, 3049), (43, 2971), (5, 3049), (31, 2999)]
theorem len29 : w29.length = 50 := rfl

def w30 : List (ℕ × ℕ) := [(11, 3041), (47, 2971), (3, 3061), (199, 2671), (5, 3061), (3, 3067), (79, 2917), (5, 3067), (223, 2633), (31, 3019), (11, 3061), (3, 3079), (43, 3001), (3, 3083), (67, 2957), (5, 3083), (3, 3089), (43, 3011), (5, 3089), (11, 3079), (31, 3041), (11, 3083), (743, 1621), (43, 3023), (11, 3089), (47, 3019), (3, 3109), (47, 3023), (5, 3109), (79, 2963), (31, 3061), (3, 3119), (3, 3121), (5, 3119), (5, 3121), (67, 2999), (43, 3049), (467, 2203), (199, 2741), (11, 3119), (3, 3137), (31, 3083), (5, 3137), (41, 3067), (31, 3089), (43, 3067), (47, 3061), (67, 3023), (11, 3137), (41, 3079)]
theorem len30 : w30.length = 50 := rfl

def w31 : List (ℕ × ℕ) := [(727, 1709), (41, 3083), (107, 2953), (3, 3163), (31, 3109), (3, 3167), (3, 3169), (5, 3167), (5, 3169), (31, 3119), (31, 3121), (11, 3163), (3, 3181), (11, 3167), (5, 3181), (3, 3187), (43, 3109), (3, 3191), (31, 3137), (5, 3191), (11, 3181), (43, 3119), (43, 3121), (3, 3203), (499, 2213), (5, 3203), (3, 3209), (67, 3083), (5, 3209), (251, 2719), (3, 3217), (11, 3203), (3, 3221), (31, 3167), (5, 3221), (107, 3019), (3, 3229), (79, 3079), (5, 3229), (79, 3083), (11, 3221), (41, 3163), (79, 3089), (31, 3187), (11, 3229), (31, 3191), (43, 3169), (3, 3251), (3, 3253), (5, 3251)]
theorem len31 : w31.length = 50 := rfl

def w32 : List (ℕ × ℕ) := [(3, 3257), (3, 3259), (5, 3257), (5, 3259), (31, 3209), (11, 3251), (11, 3253), (3, 3271), (11, 3257), (5, 3271), (31, 3221), (41, 3203), (599, 2089), (43, 3203), (31, 3229), (11, 3271), (43, 3209), (47, 3203), (41, 3217), (67, 3167), (41, 3221), (3, 3299), (3, 3301), (5, 3299), (5, 3301), (3, 3307), (31, 3253), (5, 3307), (3, 3313), (11, 3299), (5, 3313), (3, 3319), (79, 3169), (3, 3323), (499, 2333), (5, 3323), (3, 3329), (3, 3331), (5, 3329), (5, 3331), (43, 3257), (11, 3323), (47, 3253), (3, 3343), (11, 3329), (3, 3347), (67, 3221), (5, 3347), (251, 2857), (31, 3299)]
theorem len32 : w32.length = 50 := rfl

def w33 : List (ℕ × ℕ) := [(31, 3301), (3, 3359), (3, 3361), (5, 3359), (5, 3361), (223, 2927), (31, 3313), (3, 3371), (3, 3373), (5, 3371), (5, 3373), (31, 3323), (43, 3301), (41, 3307), (31, 3329), (11, 3371), (3, 3389), (3, 3391), (5, 3389), (5, 3391), (223, 2957), (31, 3343), (47, 3313), (31, 3347), (11, 3389), (3, 3407), (43, 3329), (5, 3407), (3, 3413), (31, 3359), (5, 3413), (41, 3343), (313, 2801), (11, 3407), (107, 3217), (31, 3371), (11, 3413), (47, 3343), (3, 3433), (41, 3359), (5, 3433), (43, 3359), (43, 3361), (599, 2251), (31, 3389), (31, 3391), (3, 3449), (43, 3371), (5, 3449), (461, 2539)]
theorem len33 : w33.length = 50 := rfl

def w34 : List (ℕ × ℕ) := [(3, 3457), (47, 3371), (3, 3461), (3, 3463), (5, 3461), (3, 3467), (3, 3469), (5, 3467), (5, 3469), (67, 3347), (11, 3461), (11, 3463), (79, 3329), (11, 3467), (11, 3469), (43, 3407), (31, 3433), (3, 3491), (43, 3413), (5, 3491), (251, 3001), (3, 3499), (47, 3413), (5, 3499), (31, 3449), (11, 3491), (41, 3433), (3, 3511), (31, 3457), (5, 3511), (3, 3517), (31, 3463), (5, 3517), (31, 3467), (31, 3469), (3, 3527), (3, 3529), (5, 3527), (3, 3533), (67, 3407), (5, 3533), (3, 3539), (3, 3541), (5, 3539), (5, 3541), (3, 3547), (11, 3533), (5, 3547), (919, 1721), (11, 3539)]
theorem len34 : w34.length = 50 := rfl

def w35 : List (ℕ × ℕ) := [(3, 3557), (3, 3559), (5, 3557), (5, 3559), (79, 3413), (31, 3511), (107, 3361), (3, 3571), (11, 3557), (5, 3571), (67, 3449), (43, 3499), (3, 3581), (3, 3583), (5, 3581), (5, 3583), (31, 3533), (43, 3511), (3, 3593), (31, 3539), (5, 3593), (11, 3583), (79, 3449), (31, 3547), (41, 3529), (3, 3607), (11, 3593), (5, 3607), (3, 3613), (31, 3559), (3, 3617), (43, 3539), (5, 3617), (3, 3623), (499, 2633), (5, 3623), (11, 3613), (3, 3631), (11, 3617), (5, 3631), (3, 3637), (11, 3623), (5, 3637), (3, 3643), (47, 3557), (5, 3643), (31, 3593), (43, 3571), (11, 3637), (67, 3527)]
theorem len35 : w35.length = 50 := rfl

def w36 : List (ℕ × ℕ) := [(41, 3581), (3, 3659), (43, 3581), (5, 3659), (107, 3457), (67, 3539), (31, 3613), (3, 3671), (3, 3673), (5, 3671), (3, 3677), (31, 3623), (5, 3677), (41, 3607), (67, 3557), (11, 3671), (11, 3673), (3, 3691), (11, 3677), (5, 3691), (3, 3697), (31, 3643), (3, 3701), (43, 3623), (5, 3701), (11, 3691), (3, 3709), (43, 3631), (5, 3709), (31, 3659), (11, 3701), (3, 3719), (67, 3593), (5, 3719), (11, 3709), (3, 3727), (31, 3673), (5, 3727), (3, 3733), (11, 3719), (5, 3733), (3, 3739), (67, 3613), (5, 3739), (67, 3617), (31, 3691), (11, 3733), (43, 3671), (31, 3697), (11, 3739)]
theorem len36 : w36.length = 50 := rfl

def w37 : List (ℕ × ℕ) := [(31, 3701), (47, 3671), (3, 3761), (199, 3371), (5, 3761), (3, 3767), (3, 3769), (5, 3767), (5, 3769), (31, 3719), (11, 3761), (3, 3779), (43, 3701), (5, 3779), (11, 3769), (67, 3659), (31, 3733), (107, 3583), (3, 3793), (11, 3779), (3, 3797), (43, 3719), (5, 3797), (3, 3803), (67, 3677), (5, 3803), (11, 3793), (79, 3659), (11, 3797), (41, 3739), (31, 3761), (11, 3803), (3, 3821), (3, 3823), (5, 3821), (5, 3823), (67, 3701), (107, 3623), (3, 3833), (31, 3779), (5, 3833), (11, 3823), (43, 3761), (41, 3767), (41, 3769), (3, 3847), (11, 3833), (3, 3851), (3, 3853), (5, 3851)]
theorem len37 : w37.length = 50 := rfl

def w38 : List (ℕ × ℕ) := [(5, 3853), (31, 3803), (67, 3733), (3, 3863), (727, 2417), (5, 3863), (11, 3853), (79, 3719), (41, 3797), (311, 3259), (3, 3877), (11, 3863), (3, 3881), (43, 3803), (5, 3881), (251, 3391), (3, 3889), (47, 3803), (5, 3889), (67, 3767), (11, 3881), (41, 3823), (43, 3821), (31, 3847), (11, 3889), (3, 3907), (31, 3853), (3, 3911), (43, 3833), (5, 3911), (3, 3917), (3, 3919), (5, 3917), (3, 3923), (67, 3797), (5, 3923), (3, 3929), (3, 3931), (5, 3929), (5, 3931), (31, 3881), (11, 3923), (47, 3853), (3, 3943), (11, 3929), (3, 3947), (67, 3821), (5, 3947), (41, 3877), (79, 3803)]
theorem len38 : w38.length = 50 := rfl

def w39 : List (ℕ × ℕ) := [(41, 3881), (11, 3943), (43, 3881), (11, 3947), (41, 3889), (3, 3967), (43, 3889), (5, 3967), (31, 3917), (31, 3919), (47, 3889), (31, 3923), (67, 3853), (11, 3967), (31, 3929), (31, 3931), (3, 3989), (43, 3911), (5, 3989), (41, 3919), (43, 3917), (31, 3943), (3, 4001), (3, 4003), (5, 4001), (3, 4007), (43, 3929), (5, 4007), (3, 4013), (79, 3863), (5, 4013), (3, 4019), (3, 4021), (5, 4019), (5, 4021), (3, 4027), (11, 4013), (5, 4027), (79, 3881), (11, 4019), (11, 4021), (67, 3911), (79, 3889), (11, 4027), (31, 3989), (43, 3967), (3, 4049), (3, 4051), (5, 4049), (5, 4051)]
theorem len39 : w39.length = 50 := rfl

def w40 : List (ℕ × ℕ) := [(3, 4057), (31, 4003), (5, 4057), (31, 4007), (11, 4049), (11, 4051), (31, 4013), (67, 3943), (3, 4073), (31, 4019), (5, 4073), (3, 4079), (43, 4001), (5, 4079), (107, 3877), (43, 4007), (11, 4073), (3, 4091), (3, 4093), (5, 4091), (5, 4093), (3, 4099), (43, 4021), (5, 4099), (31, 4049), (11, 4091), (11, 4093), (3, 4111), (31, 4057), (5, 4111), (67, 3989), (79, 3967), (929, 2269), (1303, 1523), (41, 4049), (3, 4127), (3, 4129), (5, 4127), (3, 4133), (31, 4079), (5, 4133), (3, 4139), (67, 4013), (5, 4139), (11, 4129), (31, 4091), (11, 4133), (107, 3943), (3, 4153), (11, 4139)]
theorem len40 : w40.length = 50 := rfl

def w41 : List (ℕ × ℕ) := [(3, 4157), (3, 4159), (5, 4157), (5, 4159), (79, 4013), (31, 4111), (11, 4153), (43, 4091), (11, 4157), (11, 4159), (3, 4177), (43, 4099), (5, 4177), (31, 4127), (31, 4129), (41, 4111), (31, 4133), (43, 4111), (11, 4177), (31, 4139), (107, 3989), (47, 4111), (3, 4201), (41, 4127), (5, 4201), (43, 4127), (31, 4153), (3, 4211), (31, 4157), (5, 4211), (3, 4217), (3, 4219), (5, 4217), (5, 4219), (79, 4073), (11, 4211), (3, 4229), (3, 4231), (5, 4229), (5, 4231), (43, 4157), (43, 4159), (3, 4241), (3, 4243), (5, 4241), (5, 4243), (499, 3257), (79, 4099), (3, 4253), (67, 4127)]
theorem len41 : w41.length = 50 := rfl

def w42 : List (ℕ × ℕ) := [(5, 4253), (3, 4259), (3, 4261), (5, 4259), (5, 4261), (31, 4211), (11, 4253), (3, 4271), (3, 4273), (5, 4271), (5, 4273), (79, 4127), (43, 4201), (3, 4283), (31, 4229), (5, 4283), (3, 4289), (43, 4211), (5, 4289), (41, 4219), (3, 4297), (11, 4283), (5, 4297), (199, 3911), (11, 4289), (41, 4231), (31, 4253), (43, 4231), (11, 4297), (31, 4259), (31, 4261), (41, 4243), (43, 4241), (43, 4243), (311, 3709), (3, 4327), (31, 4273), (5, 4327), (43, 4253), (41, 4259), (3, 4337), (3, 4339), (5, 4337), (5, 4339), (31, 4289), (41, 4271), (3, 4349), (43, 4271), (5, 4349), (11, 4339)]
theorem len42 : w42.length = 50 := rfl

def w43 : List (ℕ × ℕ) := [(3, 4357), (41, 4283), (5, 4357), (3, 4363), (11, 4349), (5, 4363), (43, 4289), (47, 4283), (3, 4373), (727, 2927), (5, 4373), (11, 4363), (67, 4253), (31, 4327), (47, 4297), (67, 4259), (11, 4373), (3, 4391), (31, 4337), (5, 4391), (3, 4397), (67, 4271), (5, 4397), (41, 4327), (31, 4349), (11, 4391), (3, 4409), (67, 4283), (5, 4409), (41, 4339), (43, 4337), (31, 4363), (3, 4421), (3, 4423), (5, 4421), (5, 4423), (31, 4373), (263, 3911), (41, 4357), (79, 4283), (11, 4421), (11, 4423), (3, 4441), (43, 4363), (5, 4441), (3, 4447), (41, 4373), (3, 4451), (31, 4397), (5, 4451)]
theorem len43 : w43.length = 50 := rfl

def w44 : List (ℕ × ℕ) := [(3, 4457), (223, 4019), (5, 4457), (3, 4463), (31, 4409), (5, 4463), (107, 4261), (43, 4391), (11, 4457), (461, 3559), (31, 4421), (11, 4463), (3, 4481), (3, 4483), (5, 4481), (5, 4483), (43, 4409), (67, 4363), (3, 4493), (577, 3347), (5, 4493), (11, 4483), (43, 4421), (31, 4447), (107, 4297), (3, 4507), (11, 4493), (5, 4507), (3, 4513), (79, 4363), (3, 4517), (3, 4519), (5, 4517), (3, 4523), (67, 4397), (5, 4523), (11, 4513), (43, 4451), (11, 4517), (11, 4519), (31, 4481), (11, 4523), (263, 4021), (43, 4463), (47, 4457), (3, 4547), (3, 4549), (5, 4547), (5, 4549), (577, 3407)]
theorem len44 : w44.length = 50 := rfl

def w45 : List (ℕ × ℕ) := [(41, 4481), (41, 4483), (3, 4561), (11, 4547), (5, 4561), (3, 4567), (31, 4513), (5, 4567), (31, 4517), (31, 4519), (11, 4561), (31, 4523), (47, 4493), (3, 4583), (67, 4457), (5, 4583), (41, 4513), (3, 4591), (41, 4517), (5, 4591), (3, 4597), (11, 4583), (5, 4597), (3, 4603), (31, 4549), (5, 4603), (67, 4481), (47, 4523), (11, 4597), (79, 4463), (31, 4561), (11, 4603), (3, 4621), (31, 4567), (5, 4621), (43, 4547), (43, 4549), (107, 4423), (79, 4481), (47, 4547), (3, 4637), (3, 4639), (5, 4637), (3, 4643), (67, 4517), (5, 4643), (3, 4649), (3, 4651), (5, 4649), (5, 4651)]
theorem len45 : w45.length = 50 := rfl

def w46 : List (ℕ × ℕ) := [(3, 4657), (11, 4643), (5, 4657), (3, 4663), (11, 4649), (5, 4663), (79, 4517), (43, 4591), (3, 4673), (67, 4547), (5, 4673), (3, 4679), (199, 4289), (5, 4679), (47, 4597), (577, 3539), (11, 4673), (3, 4691), (31, 4637), (5, 4691), (41, 4621), (31, 4643), (43, 4621), (3, 4703), (31, 4649), (5, 4703), (47, 4621), (67, 4583), (31, 4657), (41, 4639), (43, 4637), (11, 4703), (3, 4721), (3, 4723), (5, 4721), (5, 4723), (3, 4729), (43, 4651), (3, 4733), (31, 4679), (5, 4733), (11, 4723), (199, 4349), (43, 4663), (11, 4729), (31, 4691), (11, 4733), (3, 4751), (43, 4673), (5, 4751)]
theorem len46 : w46.length = 50 := rfl

def w47 : List (ℕ × ℕ) := [(107, 4549), (3, 4759), (47, 4673), (5, 4759), (67, 4637), (11, 4751), (107, 4561), (43, 4691), (79, 4621), (11, 4759), (31, 4721), (31, 4723), (263, 4261), (3, 4783), (31, 4729), (3, 4787), (3, 4789), (5, 4787), (3, 4793), (79, 4643), (5, 4793), (3, 4799), (3, 4801), (5, 4799), (5, 4801), (31, 4751), (11, 4793), (47, 4723), (3, 4813), (11, 4799), (3, 4817), (67, 4691), (5, 4817), (251, 4327), (79, 4673), (41, 4751), (11, 4813), (3, 4831), (11, 4817), (5, 4831), (223, 4397), (31, 4783), (743, 3361), (31, 4787), (31, 4789), (11, 4831), (31, 4793), (67, 4723), (251, 4357), (31, 4799)]
theorem len47 : w47.length = 50 := rfl

def w48 : List (ℕ × ℕ) := [(31, 4801), (41, 4783), (3, 4861), (41, 4787), (5, 4861), (43, 4787), (31, 4813), (3, 4871), (31, 4817), (5, 4871), (3, 4877), (43, 4799), (5, 4877), (263, 4363), (79, 4733), (11, 4871), (3, 4889), (223, 4451), (5, 4889), (467, 3967), (43, 4817), (107, 4691), (47, 4813), (3, 4903), (11, 4889), (5, 4903), (3, 4909), (43, 4831), (5, 4909), (67, 4787), (31, 4861), (3, 4919), (67, 4793), (5, 4919), (11, 4909), (31, 4871), (67, 4801), (3, 4931), (3, 4933), (5, 4931), (3, 4937), (79, 4787), (5, 4937), (3, 4943), (31, 4889), (5, 4943), (11, 4933), (3, 4951), (11, 4937), (5, 4951)]
theorem len48 : w48.length = 50 := rfl

def w49 : List (ℕ × ℕ) := [(3, 4957), (11, 4943), (5, 4957), (223, 4523), (31, 4909), (3, 4967), (3, 4969), (5, 4967), (3, 4973), (31, 4919), (5, 4973), (41, 4903), (499, 3989), (11, 4967), (11, 4969), (3, 4987), (11, 4973), (5, 4987), (3, 4993), (41, 4919), (5, 4993), (3, 4999), (107, 4793), (3, 5003), (67, 4877), (5, 5003), (3, 5009), (3, 5011), (5, 5009), (5, 5011), (43, 4937), (11, 5003), (3, 5021), (3, 5023), (5, 5021), (5, 5023), (31, 4973), (43, 4951), (41, 4957), (199, 4643), (11, 5021), (3, 5039), (79, 4889), (5, 5039), (41, 4969), (43, 4967), (31, 4993), (3, 5051), (43, 4973), (5, 5051)]
theorem len49 : w49.length = 50 := rfl

def w50 : List (ℕ × ℕ) := [(47, 4969), (3, 5059), (47, 4973), (5, 5059), (31, 5009), (11, 5051), (41, 4993), (67, 4943), (43, 4993), (11, 5059), (3, 5077), (31, 5023), (3, 5081), (43, 5003), (5, 5081), (3, 5087), (43, 5009), (5, 5087), (11, 5077), (31, 5039), (11, 5081), (3, 5099), (3, 5101), (5, 5099), (5, 5101), (3, 5107), (47, 5021), (5, 5107), (3, 5113), (11, 5099), (5, 5113), (3, 5119), (67, 4993), (5, 5119), (79, 4973), (41, 5051), (11, 5113), (43, 5051), (31, 5077), (11, 5119), (31, 5081), (43, 5059), (107, 4933), (31, 5087), (79, 4993), (3, 5147), (67, 5021), (5, 5147), (3, 5153), (31, 5099)]
theorem len50 : w50.length = 50 := rfl

def w51 : List (ℕ × ℕ) := [(5, 5153), (107, 4951), (43, 5081), (11, 5147), (47, 5077), (3, 5167), (11, 5153), (3, 5171), (79, 5021), (5, 5171), (41, 5101), (3, 5179), (43, 5101), (5, 5179), (199, 4793), (11, 5171), (3, 5189), (79, 5039), (5, 5189), (11, 5179), (3, 5197), (43, 5119), (5, 5197), (31, 5147), (11, 5189), (47, 5119), (3, 5209), (79, 5059), (5, 5209), (67, 5087), (107, 5009), (107, 5011), (499, 4229), (31, 5167), (11, 5209), (3, 5227), (41, 5153), (3, 5231), (3, 5233), (5, 5231), (3, 5237), (79, 5087), (5, 5237), (11, 5227), (31, 5189), (11, 5231), (11, 5233), (43, 5171), (11, 5237), (41, 5179)]
theorem len51 : w51.length = 50 := rfl

def w52 : List (ℕ × ℕ) := [(223, 4817), (43, 5179), (3, 5261), (199, 4871), (5, 5261), (47, 5179), (43, 5189), (79, 5119), (3, 5273), (67, 5147), (5, 5273), (3, 5279), (3, 5281), (5, 5279), (5, 5281), (31, 5231), (11, 5273), (467, 4363), (31, 5237), (11, 5279), (3, 5297), (67, 5171), (5, 5297), (3, 5303), (79, 5153), (5, 5303), (3, 5309), (43, 5231), (5, 5309), (47, 5227), (31, 5261), (11, 5303), (47, 5233), (3, 5323), (11, 5309), (5, 5323), (31, 5273), (79, 5179), (3, 5333), (31, 5279), (5, 5333), (11, 5323), (43, 5261), (199, 4951), (311, 4729), (3, 5347), (11, 5333), (3, 5351), (31, 5297), (5, 5351)]
theorem len52 : w52.length = 50 := rfl

def w53 : List (ℕ × ℕ) := [(41, 5281), (31, 5303), (43, 5281), (11, 5347), (31, 5309), (11, 5351), (47, 5281), (223, 4931), (41, 5297), (107, 5167), (43, 5297), (31, 5323), (3, 5381), (43, 5303), (5, 5381), (3, 5387), (31, 5333), (5, 5387), (3, 5393), (199, 5003), (5, 5393), (3, 5399), (67, 5273), (5, 5399), (107, 5197), (3, 5407), (11, 5393), (5, 5407), (3, 5413), (11, 5399), (3, 5417), (3, 5419), (5, 5417), (5, 5419), (67, 5297), (41, 5351), (11, 5413), (3, 5431), (11, 5417), (5, 5431), (3, 5437), (47, 5351), (3, 5441), (3, 5443), (5, 5441), (5, 5443), (3, 5449), (67, 5323), (5, 5449), (31, 5399)]
theorem len53 : w53.length = 50 := rfl

def w54 : List (ℕ × ℕ) := [(11, 5441), (11, 5443), (43, 5381), (31, 5407), (11, 5449), (43, 5387), (31, 5413), (3, 5471), (31, 5417), (5, 5471), (3, 5477), (3, 5479), (5, 5477), (3, 5483), (79, 5333), (5, 5483), (41, 5413), (199, 5099), (11, 5477), (11, 5479), (31, 5441), (11, 5483), (3, 5501), (3, 5503), (5, 5501), (3, 5507), (67, 5381), (5, 5507), (41, 5437), (67, 5387), (11, 5501), (3, 5519), (3, 5521), (5, 5519), (5, 5521), (3, 5527), (43, 5449), (3, 5531), (31, 5477), (5, 5531), (11, 5521), (31, 5483), (67, 5413), (11, 5527), (67, 5417), (11, 5531), (311, 4933), (43, 5471), (41, 5477), (41, 5479)]
theorem len54 : w54.length = 50 := rfl

def w55 : List (ℕ × ℕ) := [(3, 5557), (31, 5503), (5, 5557), (3, 5563), (47, 5477), (5, 5563), (3, 5569), (47, 5483), (3, 5573), (31, 5519), (5, 5573), (11, 5563), (3, 5581), (31, 5527), (5, 5581), (31, 5531), (11, 5573), (3, 5591), (79, 5441), (5, 5591), (11, 5581), (43, 5519), (43, 5521), (41, 5527), (67, 5477), (11, 5591), (47, 5521), (43, 5531), (31, 5557), (47, 5527), (1447, 2729), (31, 5563), (107, 5413), (3, 5623), (31, 5569), (5, 5623), (31, 5573), (67, 5503), (41, 5557), (67, 5507), (31, 5581), (3, 5639), (3, 5641), (5, 5639), (5, 5641), (3, 5647), (41, 5573), (3, 5651), (3, 5653), (5, 5651)]
theorem len55 : w55.length = 50 := rfl

def w56 : List (ℕ × ℕ) := [(3, 5657), (3, 5659), (5, 5657), (5, 5659), (199, 5273), (11, 5651), (3, 5669), (43, 5591), (5, 5669), (11, 5659), (223, 5237), (31, 5623), (743, 4201), (3, 5683), (11, 5669), (5, 5683), (3, 5689), (67, 5563), (3, 5693), (31, 5639), (5, 5693), (11, 5683), (3, 5701), (31, 5647), (5, 5701), (31, 5651), (11, 5693), (3, 5711), (31, 5657), (5, 5711), (3, 5717), (43, 5639), (5, 5717), (41, 5647), (31, 5669), (11, 5711), (41, 5653), (43, 5651), (11, 5717), (41, 5659), (3, 5737), (31, 5683), (3, 5741), (3, 5743), (5, 5741), (5, 5743), (3, 5749), (67, 5623), (5, 5749), (919, 3923)]
theorem len56 : w56.length = 50 := rfl

def w57 : List (ℕ × ℕ) := [(11, 5741), (11, 5743), (919, 3929), (43, 5683), (11, 5749), (31, 5711), (41, 5693), (47, 5683), (31, 5717), (67, 5647), (41, 5701), (3, 5779), (43, 5701), (3, 5783), (67, 5657), (5, 5783), (47, 5701), (3, 5791), (31, 5737), (5, 5791), (31, 5741), (11, 5783), (3, 5801), (79, 5651), (5, 5801), (3, 5807), (79, 5657), (5, 5807), (3, 5813), (1429, 2963), (5, 5813), (41, 5743), (3, 5821), (11, 5807), (5, 5821), (3, 5827), (11, 5813), (5, 5827), (199, 5441), (31, 5779), (11, 5821), (3, 5839), (79, 5689), (3, 5843), (67, 5717), (5, 5843), (3, 5849), (3, 5851), (5, 5849), (5, 5851)]
theorem len57 : w57.length = 50 := rfl

def w58 : List (ℕ × ℕ) := [(3, 5857), (11, 5843), (3, 5861), (31, 5807), (5, 5861), (3, 5867), (3, 5869), (5, 5867), (5, 5869), (199, 5483), (11, 5861), (3, 5879), (3, 5881), (5, 5879), (5, 5881), (43, 5807), (41, 5813), (107, 5683), (43, 5813), (11, 5879), (3, 5897), (31, 5843), (5, 5897), (3, 5903), (31, 5849), (5, 5903), (47, 5821), (67, 5783), (11, 5897), (41, 5839), (31, 5861), (11, 5903), (467, 4993), (3, 5923), (31, 5869), (3, 5927), (43, 5849), (5, 5927), (41, 5857), (31, 5879), (31, 5881), (3, 5939), (43, 5861), (5, 5939), (41, 5869), (43, 5867), (43, 5869), (107, 5743), (3, 5953), (11, 5939)]
theorem len58 : w58.length = 50 := rfl

def w59 : List (ℕ × ℕ) := [(5, 5953), (31, 5903), (43, 5881), (263, 5443), (79, 5813), (47, 5879), (11, 5953), (67, 5843), (41, 5897), (251, 5479), (43, 5897), (31, 5923), (3, 5981), (31, 5927), (5, 5981), (3, 5987), (67, 5861), (5, 5987), (461, 5077), (31, 5939), (11, 5981), (41, 5923), (79, 5849), (11, 5987), (467, 5077), (3, 6007), (31, 5953), (3, 6011), (79, 5861), (5, 6011), (251, 5521), (43, 5939), (79, 5869), (11, 6007), (67, 5897), (11, 6011), (3, 6029), (67, 5903), (5, 6029), (107, 5827), (3, 6037), (199, 5647), (5, 6037), (3, 6043), (11, 6029), (3, 6047), (79, 5897), (5, 6047), (3, 6053), (67, 5927)]
theorem len59 : w59.length = 50 := rfl

def w60 : List (ℕ × ℕ) := [(5, 6053), (11, 6043), (43, 5981), (11, 6047), (107, 5857), (3, 6067), (11, 6053), (5, 6067), (3, 6073), (47, 5987), (5, 6073), (3, 6079), (67, 5953), (5, 6079), (31, 6029), (41, 6011), (3, 6089), (3, 6091), (5, 6089), (5, 6091), (223, 5657), (31, 6043), (3, 6101), (31, 6047), (5, 6101), (11, 6091), (31, 6053), (107, 5903), (3, 6113), (67, 5987), (5, 6113), (41, 6043), (3, 6121), (31, 6067), (5, 6121), (43, 6047), (11, 6113), (3, 6131), (3, 6133), (5, 6131), (5, 6133), (67, 6011), (47, 6053), (3, 6143), (31, 6089), (5, 6143), (11, 6133), (3, 6151), (43, 6073), (5, 6151)]
theorem len60 : w60.length = 50 := rfl

def w61 : List (ℕ × ℕ) := [(31, 6101), (11, 6143), (47, 6073), (3, 6163), (41, 6089), (5, 6163), (31, 6113), (43, 6091), (3, 6173), (67, 6047), (5, 6173), (11, 6163), (43, 6101), (199, 5791), (251, 5689), (31, 6131), (11, 6173), (599, 4999), (43, 6113), (67, 6067), (3, 6197), (3, 6199), (5, 6197), (3, 6203), (79, 6053), (5, 6203), (41, 6133), (3, 6211), (11, 6197), (5, 6211), (3, 6217), (11, 6203), (3, 6221), (43, 6143), (5, 6221), (11, 6211), (3, 6229), (43, 6151), (5, 6229), (199, 5843), (11, 6221), (41, 6163), (67, 6113), (43, 6163), (11, 6229), (3, 6247), (41, 6173), (5, 6247), (31, 6197), (31, 6199)]
theorem len61 : w61.length = 50 := rfl

def w62 : List (ℕ × ℕ) := [(3, 6257), (31, 6203), (5, 6257), (3, 6263), (79, 6113), (5, 6263), (3, 6269), (3, 6271), (5, 6269), (5, 6271), (3, 6277), (11, 6263), (5, 6277), (43, 6203), (11, 6269), (3, 6287), (199, 5897), (5, 6287), (11, 6277), (79, 6143), (41, 6221), (3, 6299), (3, 6301), (5, 6299), (5, 6301), (223, 5867), (43, 6229), (3, 6311), (31, 6257), (5, 6311), (3, 6317), (31, 6263), (5, 6317), (3, 6323), (31, 6269), (5, 6323), (3, 6329), (67, 6203), (5, 6329), (47, 6247), (3, 6337), (11, 6323), (5, 6337), (3, 6343), (11, 6329), (5, 6343), (43, 6269), (43, 6271), (3, 6353), (31, 6299)]
theorem len62 : w62.length = 50 := rfl

def w63 : List (ℕ × ℕ) := [(5, 6353), (3, 6359), (3, 6361), (5, 6359), (5, 6361), (3, 6367), (11, 6353), (5, 6367), (3, 6373), (11, 6359), (5, 6373), (3, 6379), (43, 6301), (5, 6379), (31, 6329), (41, 6311), (3, 6389), (43, 6311), (5, 6389), (11, 6379), (3, 6397), (31, 6343), (5, 6397), (43, 6323), (11, 6389), (107, 6199), (31, 6353), (47, 6323), (11, 6397), (31, 6359), (31, 6361), (41, 6343), (3, 6421), (31, 6367), (5, 6421), (3, 6427), (31, 6373), (5, 6427), (43, 6353), (31, 6379), (11, 6421), (43, 6359), (43, 6361), (11, 6427), (31, 6389), (43, 6367), (3, 6449), (3, 6451), (5, 6449), (5, 6451)]
theorem len63 : w63.length = 50 := rfl

def w64 : List (ℕ × ℕ) := [(67, 6329), (43, 6379), (47, 6373), (79, 6311), (11, 6449), (11, 6451), (3, 6469), (67, 6343), (3, 6473), (79, 6323), (5, 6473), (107, 6271), (3, 6481), (31, 6427), (5, 6481), (67, 6359), (11, 6473), (3, 6491), (199, 6101), (5, 6491), (11, 6481), (313, 5879), (43, 6421), (41, 6427), (31, 6449), (11, 6491), (47, 6421), (79, 6359), (79, 6361), (47, 6427), (67, 6389), (79, 6367), (3, 6521), (199, 6131), (5, 6521), (41, 6451), (3, 6529), (43, 6451), (5, 6529), (199, 6143), (11, 6521), (47, 6451), (79, 6389), (199, 6151), (11, 6529), (3, 6547), (41, 6473), (3, 6551), (3, 6553), (5, 6551)]
theorem len64 : w64.length = 50 := rfl

def w65 : List (ℕ × ℕ) := [(5, 6553), (313, 5939), (43, 6481), (3, 6563), (199, 6173), (5, 6563), (3, 6569), (3, 6571), (5, 6569), (5, 6571), (3, 6577), (11, 6563), (3, 6581), (223, 6143), (5, 6581), (11, 6571), (199, 6197), (199, 6199), (11, 6577), (199, 6203), (11, 6581), (3, 6599), (43, 6521), (5, 6599), (41, 6529), (3, 6607), (31, 6553), (5, 6607), (199, 6221), (11, 6599), (47, 6529), (3, 6619), (79, 6469), (5, 6619), (31, 6569), (31, 6571), (41, 6553), (43, 6551), (31, 6577), (11, 6619), (3, 6637), (41, 6563), (5, 6637), (43, 6563), (41, 6569), (41, 6571), (43, 6569), (43, 6571), (3, 6653), (31, 6599)]
theorem len65 : w65.length = 50 := rfl

def w66 : List (ℕ × ℕ) := [(5, 6653), (3, 6659), (3, 6661), (5, 6659), (5, 6661), (313, 6047), (11, 6653), (263, 6151), (3, 6673), (11, 6659), (5, 6673), (3, 6679), (67, 6553), (5, 6679), (499, 5693), (43, 6607), (3, 6689), (3, 6691), (5, 6689), (5, 6691), (67, 6569), (43, 6619), (3, 6701), (3, 6703), (5, 6701), (5, 6703), (3, 6709), (223, 6271), (5, 6709), (31, 6659), (11, 6701), (3, 6719), (79, 6569), (5, 6719), (11, 6709), (67, 6599), (31, 6673), (263, 6211), (3, 6733), (11, 6719), (3, 6737), (43, 6659), (5, 6737), (251, 6247), (31, 6689), (31, 6691), (11, 6733), (79, 6599), (11, 6737), (41, 6679)]
theorem len66 : w66.length = 50 := rfl

def w67 : List (ℕ × ℕ) := [(31, 6701), (31, 6703), (3, 6761), (3, 6763), (5, 6761), (5, 6763), (43, 6689), (43, 6691), (251, 6277), (31, 6719), (11, 6761), (3, 6779), (3, 6781), (5, 6779), (5, 6781), (67, 6659), (31, 6733), (3, 6791), (3, 6793), (5, 6791), (5, 6793), (43, 6719), (67, 6673), (3, 6803), (79, 6653), (5, 6803), (11, 6793), (79, 6659), (41, 6737), (107, 6607), (31, 6761), (11, 6803), (47, 6733), (3, 6823), (47, 6737), (3, 6827), (3, 6829), (5, 6827), (3, 6833), (31, 6779), (5, 6833), (11, 6823), (3, 6841), (11, 6827), (5, 6841), (31, 6791), (11, 6833), (47, 6763), (79, 6701), (41, 6779)]
theorem len67 : w67.length = 50 := rfl

def w68 : List (ℕ × ℕ) := [(3, 6857), (31, 6803), (5, 6857), (3, 6863), (67, 6737), (5, 6863), (3, 6869), (3, 6871), (5, 6869), (5, 6871), (313, 6257), (11, 6863), (47, 6793), (3, 6883), (11, 6869), (5, 6883), (31, 6833), (47, 6803), (251, 6397), (499, 5903), (31, 6841), (3, 6899), (1429, 4049), (5, 6899), (41, 6829), (3, 6907), (41, 6833), (3, 6911), (31, 6857), (5, 6911), (3, 6917), (31, 6863), (5, 6917), (11, 6907), (31, 6869), (11, 6911), (47, 6841), (67, 6803), (11, 6917), (467, 6007), (43, 6857), (31, 6883), (107, 6733), (43, 6863), (41, 6869), (3, 6947), (3, 6949), (5, 6947), (5, 6949), (31, 6899)]
theorem len68 : w68.length = 50 := rfl

def w69 : List (ℕ × ℕ) := [(47, 6869), (3, 6959), (3, 6961), (5, 6959), (5, 6961), (3, 6967), (67, 6841), (3, 6971), (31, 6917), (5, 6971), (3, 6977), (43, 6899), (5, 6977), (3, 6983), (67, 6857), (5, 6983), (107, 6781), (3, 6991), (11, 6977), (5, 6991), (3, 6997), (11, 6983), (3, 7001), (31, 6947), (5, 7001), (11, 6991), (79, 6857), (67, 6883), (3, 7013), (31, 6959), (5, 7013), (3, 7019), (79, 6869), (5, 7019), (41, 6949), (3, 7027), (11, 7013), (5, 7027), (31, 6977), (11, 7019), (41, 6961), (3, 7039), (43, 6961), (3, 7043), (67, 6917), (5, 7043), (47, 6961), (43, 6971), (31, 6997), (11, 7039)]
theorem len69 : w69.length = 50 := rfl

def w70 : List (ℕ × ℕ) := [(3, 7057), (11, 7043), (5, 7057), (43, 6983), (47, 6977), (41, 6991), (3, 7069), (43, 6991), (5, 7069), (31, 7019), (41, 7001), (3, 7079), (43, 7001), (5, 7079), (11, 7069), (67, 6959), (41, 7013), (107, 6883), (43, 7013), (11, 7079), (263, 6577), (31, 7043), (47, 7013), (3, 7103), (67, 6977), (5, 7103), (3, 7109), (67, 6983), (5, 7109), (41, 7039), (727, 5669), (11, 7103), (3, 7121), (43, 7043), (5, 7121), (3, 7127), (3, 7129), (5, 7127), (5, 7129), (31, 7079), (11, 7121), (263, 6619), (67, 7013), (11, 7127), (11, 7129), (67, 7019), (43, 7069), (3, 7151), (79, 7001), (5, 7151)]
theorem len70 : w70.length = 50 := rfl

def w71 : List (ℕ × ℕ) := [(47, 7069), (3, 7159), (797, 5573), (5, 7159), (31, 7109), (11, 7151), (107, 6961), (67, 7043), (199, 6781), (11, 7159), (3, 7177), (41, 7103), (5, 7177), (31, 7127), (31, 7129), (3, 7187), (43, 7109), (5, 7187), (3, 7193), (79, 7043), (5, 7193), (107, 6991), (43, 7121), (11, 7187), (41, 7129), (3, 7207), (11, 7193), (3, 7211), (3, 7213), (5, 7211), (5, 7213), (3, 7219), (79, 7069), (5, 7219), (199, 6833), (11, 7211), (3, 7229), (43, 7151), (5, 7229), (11, 7219), (3, 7237), (43, 7159), (5, 7237), (3, 7243), (11, 7229), (3, 7247), (31, 7193), (5, 7247), (3, 7253), (67, 7127)]
theorem len71 : w71.length = 50 := rfl

def w72 : List (ℕ × ℕ) := [(5, 7253), (11, 7243), (79, 7109), (11, 7247), (47, 7177), (31, 7211), (11, 7253), (467, 6343), (43, 7193), (31, 7219), (107, 7069), (67, 7151), (47, 7193), (3, 7283), (31, 7229), (5, 7283), (41, 7213), (43, 7211), (31, 7237), (41, 7219), (3, 7297), (11, 7283), (5, 7297), (31, 7247), (41, 7229), (3, 7307), (3, 7309), (5, 7307), (5, 7309), (67, 7187), (43, 7237), (41, 7243), (3, 7321), (11, 7307), (5, 7321), (43, 7247), (41, 7253), (3, 7331), (3, 7333), (5, 7331), (5, 7333), (31, 7283), (47, 7253), (263, 6823), (79, 7193), (11, 7331), (3, 7349), (3, 7351), (5, 7349), (5, 7351)]
theorem len72 : w72.length = 50 := rfl

def w73 : List (ℕ × ℕ) := [(67, 7229), (41, 7283), (263, 6841), (31, 7307), (11, 7349), (11, 7351), (3, 7369), (47, 7283), (5, 7369), (67, 7247), (31, 7321), (251, 6883), (67, 7253), (41, 7307), (11, 7369), (31, 7331), (31, 7333), (263, 6871), (3, 7393), (47, 7307), (5, 7393), (79, 7247), (43, 7321), (251, 6907), (31, 7349), (31, 7351), (11, 7393), (3, 7411), (43, 7333), (5, 7411), (3, 7417), (47, 7331), (5, 7417), (223, 6983), (31, 7369), (11, 7411), (43, 7349), (43, 7351), (3, 7433), (67, 7307), (5, 7433), (47, 7351), (223, 7001), (251, 6947), (41, 7369), (313, 6827), (11, 7433), (3, 7451), (223, 7013), (5, 7451)]
theorem len73 : w73.length = 50 := rfl

def w74 : List (ℕ × ℕ) := [(3, 7457), (3, 7459), (5, 7457), (5, 7459), (499, 6473), (11, 7451), (41, 7393), (199, 7079), (11, 7457), (11, 7459), (3, 7477), (67, 7351), (3, 7481), (79, 7331), (5, 7481), (3, 7487), (3, 7489), (5, 7487), (5, 7489), (199, 7103), (11, 7481), (3, 7499), (79, 7349), (5, 7499), (11, 7489), (3, 7507), (41, 7433), (5, 7507), (31, 7457), (11, 7499), (3, 7517), (199, 7127), (5, 7517), (3, 7523), (919, 5693), (5, 7523), (3, 7529), (43, 7451), (5, 7529), (41, 7459), (3, 7537), (11, 7523), (3, 7541), (31, 7487), (5, 7541), (3, 7547), (3, 7549), (5, 7547), (5, 7549), (31, 7499)]
theorem len74 : w74.length = 50 := rfl

def w75 : List (ℕ × ℕ) := [(11, 7541), (3, 7559), (3, 7561), (5, 7559), (5, 7561), (43, 7487), (43, 7489), (599, 6379), (3, 7573), (11, 7559), (3, 7577), (31, 7523), (5, 7577), (3, 7583), (31, 7529), (5, 7583), (3, 7589), (3, 7591), (5, 7589), (5, 7591), (31, 7541), (11, 7583), (107, 7393), (3, 7603), (11, 7589), (3, 7607), (43, 7529), (5, 7607), (41, 7537), (31, 7559), (31, 7561), (11, 7603), (3, 7621), (11, 7607), (5, 7621), (43, 7547), (31, 7573), (467, 6703), (31, 7577), (41, 7559), (11, 7621), (3, 7639), (43, 7561), (3, 7643), (31, 7589), (5, 7643), (3, 7649), (67, 7523), (5, 7649), (11, 7639)]
theorem len75 : w75.length = 50 := rfl

def w76 : List (ℕ × ℕ) := [(43, 7577), (11, 7643), (47, 7573), (31, 7607), (11, 7649), (41, 7591), (3, 7669), (43, 7591), (3, 7673), (67, 7547), (5, 7673), (41, 7603), (3, 7681), (41, 7607), (5, 7681), (3, 7687), (11, 7673), (3, 7691), (79, 7541), (5, 7691), (11, 7681), (3, 7699), (43, 7621), (3, 7703), (31, 7649), (5, 7703), (47, 7621), (67, 7583), (79, 7561), (11, 7699), (3, 7717), (11, 7703), (5, 7717), (3, 7723), (31, 7669), (3, 7727), (31, 7673), (5, 7727), (11, 7717), (67, 7607), (31, 7681), (11, 7723), (3, 7741), (11, 7727), (5, 7741), (31, 7691), (41, 7673), (467, 6823), (3, 7753), (31, 7699)]
theorem len76 : w76.length = 50 := rfl

def w77 : List (ℕ × ℕ) := [(3, 7757), (3, 7759), (5, 7757), (5, 7759), (727, 6317), (41, 7691), (11, 7753), (43, 7691), (11, 7757), (11, 7759), (67, 7649), (31, 7723), (107, 7573), (31, 7727), (107, 7577), (47, 7699), (3, 7789), (47, 7703), (3, 7793), (79, 7643), (5, 7793), (41, 7723), (67, 7673), (41, 7727), (11, 7789), (43, 7727), (11, 7793), (47, 7723), (31, 7757), (31, 7759), (3, 7817), (67, 7691), (5, 7817), (3, 7823), (79, 7673), (5, 7823), (3, 7829), (67, 7703), (5, 7829), (41, 7759), (43, 7757), (11, 7823), (3, 7841), (79, 7691), (5, 7841), (47, 7759), (31, 7793), (67, 7723), (3, 7853), (67, 7727)]
theorem len77 : w77.length = 50 := rfl

def w78 : List (ℕ × ℕ) := [(5, 7853), (311, 7243), (499, 6869), (311, 7247), (41, 7789), (3, 7867), (11, 7853), (5, 7867), (3, 7873), (79, 7723), (3, 7877), (3, 7879), (5, 7877), (3, 7883), (31, 7829), (5, 7883), (11, 7873), (199, 7499), (11, 7877), (11, 7879), (31, 7841), (11, 7883), (3, 7901), (43, 7823), (5, 7901), (3, 7907), (31, 7853), (5, 7907), (251, 7417), (199, 7523), (11, 7901), (3, 7919), (43, 7841), (5, 7919), (107, 7717), (3, 7927), (31, 7873), (5, 7927), (3, 7933), (11, 7919), (3, 7937), (31, 7883), (5, 7937), (11, 7927), (67, 7817), (43, 7867), (3, 7949), (3, 7951), (5, 7949), (5, 7951)]
theorem len78 : w78.length = 50 := rfl

def w79 : List (ℕ × ℕ) := [(31, 7901), (41, 7883), (47, 7873), (3, 7963), (11, 7949), (5, 7963), (67, 7841), (47, 7883), (251, 7477), (31, 7919), (41, 7901), (11, 7963), (43, 7901), (31, 7927), (251, 7489), (43, 7907), (31, 7933), (1187, 5623), (3, 7993), (41, 7919)]
theorem len79 : w79.length = 20 := rfl

theorem allRowsChecked :
    checkList 31 w0 = true ∧
    checkList 81 w1 = true ∧
    checkList 131 w2 = true ∧
    checkList 181 w3 = true ∧
    checkList 231 w4 = true ∧
    checkList 281 w5 = true ∧
    checkList 331 w6 = true ∧
    checkList 381 w7 = true ∧
    checkList 431 w8 = true ∧
    checkList 481 w9 = true ∧
    checkList 531 w10 = true ∧
    checkList 581 w11 = true ∧
    checkList 631 w12 = true ∧
    checkList 681 w13 = true ∧
    checkList 731 w14 = true ∧
    checkList 781 w15 = true ∧
    checkList 831 w16 = true ∧
    checkList 881 w17 = true ∧
    checkList 931 w18 = true ∧
    checkList 981 w19 = true ∧
    checkList 1031 w20 = true ∧
    checkList 1081 w21 = true ∧
    checkList 1131 w22 = true ∧
    checkList 1181 w23 = true ∧
    checkList 1231 w24 = true ∧
    checkList 1281 w25 = true ∧
    checkList 1331 w26 = true ∧
    checkList 1381 w27 = true ∧
    checkList 1431 w28 = true ∧
    checkList 1481 w29 = true ∧
    checkList 1531 w30 = true ∧
    checkList 1581 w31 = true ∧
    checkList 1631 w32 = true ∧
    checkList 1681 w33 = true ∧
    checkList 1731 w34 = true ∧
    checkList 1781 w35 = true ∧
    checkList 1831 w36 = true ∧
    checkList 1881 w37 = true ∧
    checkList 1931 w38 = true ∧
    checkList 1981 w39 = true ∧
    checkList 2031 w40 = true ∧
    checkList 2081 w41 = true ∧
    checkList 2131 w42 = true ∧
    checkList 2181 w43 = true ∧
    checkList 2231 w44 = true ∧
    checkList 2281 w45 = true ∧
    checkList 2331 w46 = true ∧
    checkList 2381 w47 = true ∧
    checkList 2431 w48 = true ∧
    checkList 2481 w49 = true ∧
    checkList 2531 w50 = true ∧
    checkList 2581 w51 = true ∧
    checkList 2631 w52 = true ∧
    checkList 2681 w53 = true ∧
    checkList 2731 w54 = true ∧
    checkList 2781 w55 = true ∧
    checkList 2831 w56 = true ∧
    checkList 2881 w57 = true ∧
    checkList 2931 w58 = true ∧
    checkList 2981 w59 = true ∧
    checkList 3031 w60 = true ∧
    checkList 3081 w61 = true ∧
    checkList 3131 w62 = true ∧
    checkList 3181 w63 = true ∧
    checkList 3231 w64 = true ∧
    checkList 3281 w65 = true ∧
    checkList 3331 w66 = true ∧
    checkList 3381 w67 = true ∧
    checkList 3431 w68 = true ∧
    checkList 3481 w69 = true ∧
    checkList 3531 w70 = true ∧
    checkList 3581 w71 = true ∧
    checkList 3631 w72 = true ∧
    checkList 3681 w73 = true ∧
    checkList 3731 w74 = true ∧
    checkList 3781 w75 = true ∧
    checkList 3831 w76 = true ∧
    checkList 3881 w77 = true ∧
    checkList 3931 w78 = true ∧
    checkList 3981 w79 = true := by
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

theorem ok0 : checkList 31 w0 = true := allRowsChecked.1
theorem ok1 : checkList 81 w1 = true := allRowsChecked.2.1
theorem ok2 : checkList 131 w2 = true := allRowsChecked.2.2.1
theorem ok3 : checkList 181 w3 = true := allRowsChecked.2.2.2.1
theorem ok4 : checkList 231 w4 = true := allRowsChecked.2.2.2.2.1
theorem ok5 : checkList 281 w5 = true := allRowsChecked.2.2.2.2.2.1
theorem ok6 : checkList 331 w6 = true := allRowsChecked.2.2.2.2.2.2.1
theorem ok7 : checkList 381 w7 = true := allRowsChecked.2.2.2.2.2.2.2.1
theorem ok8 : checkList 431 w8 = true := allRowsChecked.2.2.2.2.2.2.2.2.1
theorem ok9 : checkList 481 w9 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.1
theorem ok10 : checkList 531 w10 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.1
theorem ok11 : checkList 581 w11 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok12 : checkList 631 w12 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok13 : checkList 681 w13 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok14 : checkList 731 w14 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok15 : checkList 781 w15 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok16 : checkList 831 w16 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok17 : checkList 881 w17 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok18 : checkList 931 w18 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok19 : checkList 981 w19 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok20 : checkList 1031 w20 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok21 : checkList 1081 w21 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok22 : checkList 1131 w22 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok23 : checkList 1181 w23 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok24 : checkList 1231 w24 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok25 : checkList 1281 w25 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok26 : checkList 1331 w26 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok27 : checkList 1381 w27 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok28 : checkList 1431 w28 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok29 : checkList 1481 w29 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok30 : checkList 1531 w30 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok31 : checkList 1581 w31 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok32 : checkList 1631 w32 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok33 : checkList 1681 w33 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok34 : checkList 1731 w34 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok35 : checkList 1781 w35 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok36 : checkList 1831 w36 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok37 : checkList 1881 w37 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok38 : checkList 1931 w38 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok39 : checkList 1981 w39 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok40 : checkList 2031 w40 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok41 : checkList 2081 w41 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok42 : checkList 2131 w42 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok43 : checkList 2181 w43 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok44 : checkList 2231 w44 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok45 : checkList 2281 w45 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok46 : checkList 2331 w46 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok47 : checkList 2381 w47 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok48 : checkList 2431 w48 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok49 : checkList 2481 w49 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok50 : checkList 2531 w50 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok51 : checkList 2581 w51 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok52 : checkList 2631 w52 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok53 : checkList 2681 w53 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok54 : checkList 2731 w54 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok55 : checkList 2781 w55 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok56 : checkList 2831 w56 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok57 : checkList 2881 w57 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok58 : checkList 2931 w58 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok59 : checkList 2981 w59 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok60 : checkList 3031 w60 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok61 : checkList 3081 w61 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok62 : checkList 3131 w62 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok63 : checkList 3181 w63 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok64 : checkList 3231 w64 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok65 : checkList 3281 w65 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok66 : checkList 3331 w66 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok67 : checkList 3381 w67 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok68 : checkList 3431 w68 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok69 : checkList 3481 w69 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok70 : checkList 3531 w70 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok71 : checkList 3581 w71 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok72 : checkList 3631 w72 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok73 : checkList 3681 w73 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok74 : checkList 3731 w74 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok75 : checkList 3781 w75 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok76 : checkList 3831 w76 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok77 : checkList 3881 w77 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok78 : checkList 3931 w78 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ok79 : checkList 3981 w79 = true := allRowsChecked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem chunk {ws : List (ℕ × ℕ)} {s L n : ℕ}
    (hok : checkList s ws = true) (hlen : ws.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ w, goodB n w = true := by
  obtain ⟨w, hw⟩ := checkList_sound ws s hok (n - s) (by omega)
  exact ⟨w, by rwa [show s + (n - s) = n by omega] at hw⟩

theorem cover (n : ℕ) (h1 : 31 ≤ n) (h2 : n ≤ 4000) : ∃ w, goodB n w = true := by
  by_cases c0 : n < 81
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 131
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 181
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 231
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 281
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 331
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 381
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 431
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 481
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 531
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 581
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 631
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 681
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 731
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 781
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 831
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 881
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 931
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 981
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 1031
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 1081
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 1131
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 1181
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 1231
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 1281
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 1331
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 1381
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 1431
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 1481
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 1531
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 1581
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 1631
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 1681
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 1731
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 1781
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 1831
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 1881
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 1931
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 1981
  · exact chunk ok38 len38 (by omega) (by omega)
  by_cases c39 : n < 2031
  · exact chunk ok39 len39 (by omega) (by omega)
  by_cases c40 : n < 2081
  · exact chunk ok40 len40 (by omega) (by omega)
  by_cases c41 : n < 2131
  · exact chunk ok41 len41 (by omega) (by omega)
  by_cases c42 : n < 2181
  · exact chunk ok42 len42 (by omega) (by omega)
  by_cases c43 : n < 2231
  · exact chunk ok43 len43 (by omega) (by omega)
  by_cases c44 : n < 2281
  · exact chunk ok44 len44 (by omega) (by omega)
  by_cases c45 : n < 2331
  · exact chunk ok45 len45 (by omega) (by omega)
  by_cases c46 : n < 2381
  · exact chunk ok46 len46 (by omega) (by omega)
  by_cases c47 : n < 2431
  · exact chunk ok47 len47 (by omega) (by omega)
  by_cases c48 : n < 2481
  · exact chunk ok48 len48 (by omega) (by omega)
  by_cases c49 : n < 2531
  · exact chunk ok49 len49 (by omega) (by omega)
  by_cases c50 : n < 2581
  · exact chunk ok50 len50 (by omega) (by omega)
  by_cases c51 : n < 2631
  · exact chunk ok51 len51 (by omega) (by omega)
  by_cases c52 : n < 2681
  · exact chunk ok52 len52 (by omega) (by omega)
  by_cases c53 : n < 2731
  · exact chunk ok53 len53 (by omega) (by omega)
  by_cases c54 : n < 2781
  · exact chunk ok54 len54 (by omega) (by omega)
  by_cases c55 : n < 2831
  · exact chunk ok55 len55 (by omega) (by omega)
  by_cases c56 : n < 2881
  · exact chunk ok56 len56 (by omega) (by omega)
  by_cases c57 : n < 2931
  · exact chunk ok57 len57 (by omega) (by omega)
  by_cases c58 : n < 2981
  · exact chunk ok58 len58 (by omega) (by omega)
  by_cases c59 : n < 3031
  · exact chunk ok59 len59 (by omega) (by omega)
  by_cases c60 : n < 3081
  · exact chunk ok60 len60 (by omega) (by omega)
  by_cases c61 : n < 3131
  · exact chunk ok61 len61 (by omega) (by omega)
  by_cases c62 : n < 3181
  · exact chunk ok62 len62 (by omega) (by omega)
  by_cases c63 : n < 3231
  · exact chunk ok63 len63 (by omega) (by omega)
  by_cases c64 : n < 3281
  · exact chunk ok64 len64 (by omega) (by omega)
  by_cases c65 : n < 3331
  · exact chunk ok65 len65 (by omega) (by omega)
  by_cases c66 : n < 3381
  · exact chunk ok66 len66 (by omega) (by omega)
  by_cases c67 : n < 3431
  · exact chunk ok67 len67 (by omega) (by omega)
  by_cases c68 : n < 3481
  · exact chunk ok68 len68 (by omega) (by omega)
  by_cases c69 : n < 3531
  · exact chunk ok69 len69 (by omega) (by omega)
  by_cases c70 : n < 3581
  · exact chunk ok70 len70 (by omega) (by omega)
  by_cases c71 : n < 3631
  · exact chunk ok71 len71 (by omega) (by omega)
  by_cases c72 : n < 3681
  · exact chunk ok72 len72 (by omega) (by omega)
  by_cases c73 : n < 3731
  · exact chunk ok73 len73 (by omega) (by omega)
  by_cases c74 : n < 3781
  · exact chunk ok74 len74 (by omega) (by omega)
  by_cases c75 : n < 3831
  · exact chunk ok75 len75 (by omega) (by omega)
  by_cases c76 : n < 3881
  · exact chunk ok76 len76 (by omega) (by omega)
  by_cases c77 : n < 3931
  · exact chunk ok77 len77 (by omega) (by omega)
  by_cases c78 : n < 3981
  · exact chunk ok78 len78 (by omega) (by omega)
  exact chunk ok79 len79 (by omega) (by omega)

theorem nthValue_correct (p : ℕ) (hp : p ∈ supported) :
    Nat.nth Nat.Prime (p + 1) = nthValue p := by
  simp only [supported, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nth_3
  · exact nth_5
  · exact nth_11
  · exact nth_31
  · exact nth_41
  · exact nth_43
  · exact nth_47
  · exact nth_67
  · exact nth_79
  · exact nth_107
  · exact nth_199
  · exact nth_223
  · exact nth_251
  · exact nth_263
  · exact nth_311
  · exact nth_313
  · exact nth_461
  · exact nth_467
  · exact nth_499
  · exact nth_577
  · exact nth_599
  · exact nth_727
  · exact nth_743
  · exact nth_797
  · exact nth_919
  · exact nth_929
  · exact nth_1187
  · exact nth_1303
  · exact nth_1429
  · exact nth_1447

theorem all_checked : ∀ n : ℕ, 30 < n → n ≤ 4000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime ∧
      2 * n + 1 = 2 * p + q := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  obtain ⟨hs, hp, hq, hr, he⟩ := goodB_sound n w hw
  refine ⟨w.1, w.2, hp, hq, ?_, he⟩
  rw [nthValue_correct w.1 hs]
  exact hr

end OMA.A236566CheckedRange

theorem OMA.solution : OMA.R_OeisA236566_conjecture_2_R1.H1 :=
  OMA.A236566CheckedRange.all_checked
