import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1
import Mathlib

-- Credit: @rodolfoquint

/-!
# Fixed-source bound for the direct-seed branch of Erdős 1052

The repeated support in the last case contains 5953 and at least six
primes. A hypothetical prime leaf at 11905 would be divisible by 5.
Removing it gives an upper bound of 115 ppm, below the physical lower
bound of 164 ppm. The index split and earlier branches are proved below.

Credit: @rodolfoquint. The proof incorporates @overhex's index split from
#70377 and @AlfredMelson's cardinality result from #56972. The component
proofs retain the credits for the earlier arithmetic and path arguments.
-/

/- A shared Lucas criterion for a supplied factorization into prime powers. -/
namespace DirectLucas

private theorem divisor {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hd : q ∣ (fs.map (fun t => t.1 ^ t.2)).prod) :
    ∃ t ∈ fs, q ∣ t.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp (show q ∣ t.1^t.2 * (ts.map (fun t => t.1^t.2)).prod by simpa using hd) with ht | hr
    · exact ⟨t,List.mem_cons_self,hq.dvd_of_dvd_pow ht⟩
    · obtain ⟨z,hz,d⟩ := ih hr
      exact ⟨z,List.mem_cons_of_mem _ hz,d⟩

theorem cert {p : ℕ} (a : ZMod p) (fs : List (ℕ × ℕ))
    (prod : p-1=(fs.map (fun t => t.1^t.2)).prod)
    (one : a^(p-1)=1)
    (parts : ∀ t ∈ fs, t.1.Prime ∧ a^((p-1)/t.1)≠1) : p.Prime := by
  apply lucas_primality p a one
  intro q hq hd
  obtain ⟨t,ht,d⟩ := divisor hq fs (prod ▸ hd)
  have pair := parts t ht
  exact (Nat.prime_dvd_prime_iff_eq hq pair.1).mp d ▸ pair.2

end DirectLucas

/- Every modular power in the Lucas test is computed by repeated squaring. -/
namespace DirectLucas

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1,e =>
    let b := residue p a k (e/2)
    (b*b*(if e%2=0 then 1 else a))%p

theorem residue_spec {p a : ℕ} (k e : ℕ) (bound : e<2^k) :
    (residue p a k e : ZMod p)=(a:ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have h : e=0 := by simpa using bound
    simp [residue,h]
  | succ k ih =>
    have b : e/2<2^k := by rw [pow_succ] at bound; omega
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, ih _ b]
    split_ifs with he
    · have eq : e/2+e/2=e := by omega
      simp [← pow_add,eq]
    · have eq : e/2+e/2+1=e := by omega
      simp [← pow_add, ← pow_succ,eq]

theorem certify {p : ℕ} (a bits : ℕ) (fs : List (ℕ × ℕ))
    (bound : p-1 < 2^bits) (prod : p-1=(fs.map (fun t => t.1^t.2)).prod)
    (one : (residue p a bits (p-1) : ZMod p)=1)
    (powers : fs.all (fun t => decide ((residue p a bits ((p-1)/t.1) : ZMod p)≠1))=true)
    (pr : ∀t∈fs,t.1.Prime) : p.Prime := by
  apply cert (a:ZMod p) fs prod (by rwa [residue_spec bits _ bound] at one)
  intro t ht
  have h := of_decide_eq_true (List.all_eq_true.mp powers t ht)
  rw [residue_spec bits _ ((Nat.div_le_self ..).trans_lt bound)] at h
  exact ⟨pr t ht,h⟩

end DirectLucas

/- A compact Lucas certificate records its witness and the factors of p-1. -/
namespace DirectLucas

def primeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | t :: ts => t.1.Prime ∧ primeFactors ts

private theorem prime_of_parts {fs : List (ℕ × ℕ)} (h : primeFactors fs) :
    ∀ t ∈ fs, t.1.Prime := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | rest
    · exact h.1
    · exact ih h.2 t rest

theorem checked {p : ℕ} (a bits : ℕ) (fs : List (ℕ × ℕ))
    (test : p-1 < 2^bits ∧ p-1=(fs.map (fun t => t.1^t.2)).prod ∧
      (residue p a bits (p-1) : ZMod p)=1 ∧
      fs.all (fun t => decide ((residue p a bits ((p-1)/t.1) : ZMod p)≠1))=true)
    (pr : primeFactors fs) : p.Prime :=
  certify a bits fs test.1 test.2.1 test.2.2.1 test.2.2.2 (prime_of_parts pr)

end DirectLucas

namespace DirectLucas

theorem prime_20249 : Nat.Prime 20249 :=
  checked 3 15 [(2,3), (2531,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, trivial⟩

theorem prime_21139 : Nat.Prime 21139 :=
  checked 2 15 [(2,1), (3,1), (13,1), (271,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_21701 : Nat.Prime 21701 :=
  checked 2 15 [(2,2), (5,2), (7,1), (31,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_21977 : Nat.Prime 21977 :=
  checked 3 15 [(2,3), (41,1), (67,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_26113 : Nat.Prime 26113 :=
  checked 7 15 [(2,9), (3,1), (17,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_27917 : Nat.Prime 27917 :=
  checked 2 15 [(2,2), (7,1), (997,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_30013 : Nat.Prime 30013 :=
  checked 2 15 [(2,2), (3,1), (41,1), (61,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_32843 : Nat.Prime 32843 :=
  checked 2 16 [(2,1), (16421,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, trivial⟩

theorem prime_34061 : Nat.Prime 34061 :=
  checked 2 16 [(2,2), (5,1), (13,1), (131,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_34759 : Nat.Prime 34759 :=
  checked 6 16 [(2,1), (3,2), (1931,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_35963 : Nat.Prime 35963 :=
  checked 2 16 [(2,1), (17981,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, trivial⟩

theorem prime_36251 : Nat.Prime 36251 :=
  checked 2 16 [(2,1), (5,4), (29,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_38039 : Nat.Prime 38039 :=
  checked 7 16 [(2,1), (7,1), (11,1), (13,1), (19,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_39929 : Nat.Prime 39929 :=
  checked 3 16 [(2,3), (7,1), (23,1), (31,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_46811 : Nat.Prime 46811 :=
  checked 2 16 [(2,1), (5,1), (31,1), (151,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_50333 : Nat.Prime 50333 :=
  checked 2 16 [(2,2), (12583,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, trivial⟩

theorem prime_52937 : Nat.Prime 52937 :=
  checked 5 16 [(2,3), (13,1), (509,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_55411 : Nat.Prime 55411 :=
  checked 2 16 [(2,1), (3,1), (5,1), (1847,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_57881 : Nat.Prime 57881 :=
  checked 3 16 [(2,3), (5,1), (1447,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_65537 : Nat.Prime 65537 :=
  checked 3 17 [(2,16)] (by decide +kernel)
    ⟨by norm_num, trivial⟩

theorem prime_65687 : Nat.Prime 65687 :=
  checked 5 17 [(2,1), (32843,1)] (by decide +kernel)
    ⟨by norm_num, prime_32843, trivial⟩

theorem prime_66841 : Nat.Prime 66841 :=
  checked 7 17 [(2,3), (3,1), (5,1), (557,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_71399 : Nat.Prime 71399 :=
  checked 11 17 [(2,1), (29,1), (1231,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_71821 : Nat.Prime 71821 :=
  checked 2 17 [(2,2), (3,3), (5,1), (7,1), (19,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_76079 : Nat.Prime 76079 :=
  checked 11 17 [(2,1), (38039,1)] (by decide +kernel)
    ⟨by norm_num, prime_38039, trivial⟩

theorem prime_77839 : Nat.Prime 77839 :=
  checked 3 17 [(2,1), (3,1), (12973,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_81307 : Nat.Prime 81307 :=
  checked 2 17 [(2,1), (3,2), (4517,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_82981 : Nat.Prime 82981 :=
  checked 2 17 [(2,2), (3,2), (5,1), (461,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_84509 : Nat.Prime 84509 :=
  checked 2 17 [(2,2), (37,1), (571,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_84649 : Nat.Prime 84649 :=
  checked 13 17 [(2,3), (3,1), (3527,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_87697 : Nat.Prime 87697 :=
  checked 17 17 [(2,4), (3,3), (7,1), (29,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_87977 : Nat.Prime 87977 :=
  checked 3 17 [(2,3), (7,1), (1571,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_100511 : Nat.Prime 100511 :=
  checked 11 17 [(2,1), (5,1), (19,1), (23,2)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_101501 : Nat.Prime 101501 :=
  checked 2 17 [(2,2), (5,3), (7,1), (29,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_102593 : Nat.Prime 102593 :=
  checked 3 17 [(2,6), (7,1), (229,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_109367 : Nat.Prime 109367 :=
  checked 5 17 [(2,1), (149,1), (367,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_127951 : Nat.Prime 127951 :=
  checked 3 17 [(2,1), (3,1), (5,2), (853,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_139511 : Nat.Prime 139511 :=
  checked 7 18 [(2,1), (5,1), (7,1), (1993,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_142799 : Nat.Prime 142799 :=
  checked 13 18 [(2,1), (71399,1)] (by decide +kernel)
    ⟨by norm_num, prime_71399, trivial⟩

theorem prime_154877 : Nat.Prime 154877 :=
  checked 2 18 [(2,2), (31,1), (1249,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_178807 : Nat.Prime 178807 :=
  checked 5 18 [(2,1), (3,1), (17,1), (1753,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_192161 : Nat.Prime 192161 :=
  checked 3 18 [(2,5), (5,1), (1201,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_251969 : Nat.Prime 251969 :=
  checked 3 18 [(2,6), (31,1), (127,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_281581 : Nat.Prime 281581 :=
  checked 2 19 [(2,2), (3,1), (5,1), (13,1), (19,2)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_301999 : Nat.Prime 301999 :=
  checked 3 19 [(2,1), (3,1), (50333,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_50333, trivial⟩

theorem prime_317371 : Nat.Prime 317371 :=
  checked 12 19 [(2,1), (3,1), (5,1), (71,1), (149,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_347287 : Nat.Prime 347287 :=
  checked 6 19 [(2,1), (3,1), (57881,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_57881, trivial⟩

theorem prime_375083 : Nat.Prime 375083 :=
  checked 2 19 [(2,1), (167,1), (1123,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_414721 : Nat.Prime 414721 :=
  checked 13 19 [(2,10), (3,4), (5,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_425519 : Nat.Prime 425519 :=
  checked 29 19 [(2,1), (151,1), (1409,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_473981 : Nat.Prime 473981 :=
  checked 2 19 [(2,2), (5,1), (13,1), (1823,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_487843 : Nat.Prime 487843 :=
  checked 2 19 [(2,1), (3,1), (81307,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_81307, trivial⟩

theorem prime_582457 : Nat.Prime 582457 :=
  checked 5 20 [(2,3), (3,1), (7,1), (3467,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_608633 : Nat.Prime 608633 :=
  checked 3 20 [(2,3), (76079,1)] (by decide +kernel)
    ⟨by norm_num, prime_76079, trivial⟩

theorem prime_635267 : Nat.Prime 635267 :=
  checked 2 20 [(2,1), (191,1), (1663,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_647557 : Nat.Prime 647557 :=
  checked 6 20 [(2,2), (3,1), (7,1), (13,1), (593,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_758299 : Nat.Prime 758299 :=
  checked 2 20 [(2,1), (3,1), (47,1), (2689,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_914941 : Nat.Prime 914941 :=
  checked 6 20 [(2,2), (3,2), (5,1), (13,1), (17,1), (23,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_934069 : Nat.Prime 934069 :=
  checked 2 20 [(2,2), (3,1), (77839,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_77839, trivial⟩

theorem prime_1035409 : Nat.Prime 1035409 :=
  checked 13 20 [(2,4), (3,1), (11,1), (37,1), (53,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1048447 : Nat.Prime 1048447 :=
  checked 5 20 [(2,1), (3,2), (7,1), (53,1), (157,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1078081 : Nat.Prime 1078081 :=
  checked 19 21 [(2,6), (3,1), (5,1), (1123,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_1280183 : Nat.Prime 1280183 :=
  checked 5 21 [(2,1), (19,1), (59,1), (571,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2179153 : Nat.Prime 2179153 :=
  checked 5 22 [(2,4), (3,2), (37,1), (409,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2312809 : Nat.Prime 2312809 :=
  checked 13 22 [(2,3), (3,1), (29,1), (3323,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2686043 : Nat.Prime 2686043 :=
  checked 2 22 [(2,1), (1091,1), (1231,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3192151 : Nat.Prime 3192151 :=
  checked 3 22 [(2,1), (3,1), (5,2), (13,1), (1637,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3239279 : Nat.Prime 3239279 :=
  checked 7 22 [(2,1), (7,1), (401,1), (577,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3477431 : Nat.Prime 3477431 :=
  checked 11 22 [(2,1), (5,1), (11,1), (101,1), (313,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_4116643 : Nat.Prime 4116643 :=
  checked 3 22 [(2,1), (3,1), (179,1), (3833,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_4193789 : Nat.Prime 4193789 :=
  checked 2 22 [(2,2), (1048447,1)] (by decide +kernel)
    ⟨by norm_num, prime_1048447, trivial⟩

theorem prime_5105341 : Nat.Prime 5105341 :=
  checked 2 23 [(2,2), (3,2), (5,1), (113,1), (251,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_5741893 : Nat.Prime 5741893 :=
  checked 2 23 [(2,2), (3,2), (13,1), (12269,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_6096383 : Nat.Prime 6096383 :=
  checked 5 23 [(2,1), (179,1), (17029,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_6478559 : Nat.Prime 6478559 :=
  checked 17 23 [(2,1), (3239279,1)] (by decide +kernel)
    ⟨by norm_num, prime_3239279, trivial⟩

theorem prime_7921021 : Nat.Prime 7921021 :=
  checked 2 23 [(2,2), (3,1), (5,1), (97,1), (1361,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_13307461 : Nat.Prime 13307461 :=
  checked 6 24 [(2,2), (3,1), (5,1), (257,1), (863,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_13978969 : Nat.Prime 13978969 :=
  checked 17 24 [(2,3), (3,1), (582457,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_582457, trivial⟩

theorem prime_14973499 : Nat.Prime 14973499 :=
  checked 3 24 [(2,1), (3,4), (17,1), (5437,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_18313553 : Nat.Prime 18313553 :=
  checked 3 25 [(2,4), (41,1), (27917,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_27917, trivial⟩

theorem prime_20820001 : Nat.Prime 20820001 :=
  checked 7 25 [(2,5), (3,1), (5,4), (347,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_23569921 : Nat.Prime 23569921 :=
  checked 13 25 [(2,9), (3,3), (5,1), (11,1), (31,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_25782919 : Nat.Prime 25782919 :=
  checked 3 25 [(2,1), (3,1), (7,2), (87697,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_87697, trivial⟩

theorem prime_28937261 : Nat.Prime 28937261 :=
  checked 2 25 [(2,2), (5,1), (11,1), (31,1), (4243,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_33641327 : Nat.Prime 33641327 :=
  checked 5 26 [(2,1), (53,1), (317371,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_317371, trivial⟩

theorem prime_35474167 : Nat.Prime 35474167 :=
  checked 3 26 [(2,1), (3,3), (7,1), (13,1), (7219,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_37993159 : Nat.Prime 37993159 :=
  checked 3 26 [(2,1), (3,3), (7,1), (100511,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_100511, trivial⟩

theorem prime_47402561 : Nat.Prime 47402561 :=
  checked 11 26 [(2,6), (5,1), (41,1), (3613,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_51828473 : Nat.Prime 51828473 :=
  checked 3 26 [(2,3), (6478559,1)] (by decide +kernel)
    ⟨by norm_num, prime_6478559, trivial⟩

theorem prime_59893997 : Nat.Prime 59893997 :=
  checked 2 26 [(2,2), (14973499,1)] (by decide +kernel)
    ⟨by norm_num, prime_14973499, trivial⟩

theorem prime_62224837 : Nat.Prime 62224837 :=
  checked 2 26 [(2,2), (3,1), (29,1), (178807,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_178807, trivial⟩

theorem prime_80396681 : Nat.Prime 80396681 :=
  checked 3 27 [(2,3), (5,1), (7,1), (13,2), (1699,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_80981939 : Nat.Prime 80981939 :=
  checked 2 27 [(2,1), (83,1), (487843,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_487843, trivial⟩

theorem prime_92172833 : Nat.Prime 92172833 :=
  checked 3 27 [(2,5), (941,1), (3061,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_100650937 : Nat.Prime 100650937 :=
  checked 5 27 [(2,3), (3,1), (4193789,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_4193789, trivial⟩

theorem prime_108780437 : Nat.Prime 108780437 :=
  checked 2 27 [(2,2), (1409,1), (19301,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_113741347 : Nat.Prime 113741347 :=
  checked 2 27 [(2,1), (3,1), (3137,1), (6043,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_123167801 : Nat.Prime 123167801 :=
  checked 3 27 [(2,3), (5,2), (7,1), (87977,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_87977, trivial⟩

theorem prime_141896669 : Nat.Prime 141896669 :=
  checked 2 28 [(2,2), (35474167,1)] (by decide +kernel)
    ⟨by norm_num, prime_35474167, trivial⟩

theorem prime_150418409 : Nat.Prime 150418409 :=
  checked 6 28 [(2,3), (7,1), (2686043,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_2686043, trivial⟩

theorem prime_162497089 : Nat.Prime 162497089 :=
  checked 11 28 [(2,6), (3,2), (13,1), (21701,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_21701, trivial⟩

theorem prime_175418497 : Nat.Prime 175418497 :=
  checked 5 28 [(2,7), (3,2), (11,1), (109,1), (127,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_316840841 : Nat.Prime 316840841 :=
  checked 6 29 [(2,3), (5,1), (7921021,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_7921021, trivial⟩

theorem prime_553036999 : Nat.Prime 553036999 :=
  checked 3 30 [(2,1), (3,1), (92172833,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_92172833, trivial⟩

theorem prime_567125497 : Nat.Prime 567125497 :=
  checked 5 30 [(2,3), (3,3), (7,1), (375083,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_375083, trivial⟩

theorem prime_665315501 : Nat.Prime 665315501 :=
  checked 2 30 [(2,2), (5,3), (37,1), (35963,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_35963, trivial⟩

theorem prime_675979253 : Nat.Prime 675979253 :=
  checked 3 30 [(2,2), (13,1), (181,1), (71821,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_71821, trivial⟩

theorem prime_838515959 : Nat.Prime 838515959 :=
  checked 7 30 [(2,1), (7,1), (59893997,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_59893997, trivial⟩

theorem prime_1278859849 : Nat.Prime 1278859849 :=
  checked 13 31 [(2,3), (3,1), (7,1), (47,1), (149,1), (1087,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_2483493479 : Nat.Prime 2483493479 :=
  checked 11 32 [(2,1), (389,1), (3192151,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_3192151, trivial⟩

theorem prime_3674051959 : Nat.Prime 3674051959 :=
  checked 3 32 [(2,1), (3,1), (281,1), (2179153,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_2179153, trivial⟩

theorem prime_5056722851 : Nat.Prime 5056722851 :=
  checked 2 33 [(2,1), (5,2), (79,1), (1280183,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1280183, trivial⟩

theorem prime_5459584657 : Nat.Prime 5459584657 :=
  checked 5 33 [(2,4), (3,1), (113741347,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_113741347, trivial⟩

theorem prime_6802482877 : Nat.Prime 6802482877 :=
  checked 5 33 [(2,2), (3,1), (7,1), (80981939,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_80981939, trivial⟩

theorem prime_7018307311 : Nat.Prime 7018307311 :=
  checked 6 33 [(2,1), (3,1), (5,1), (7,1), (31,1), (1078081,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1078081, trivial⟩

theorem prime_7798338113 : Nat.Prime 7798338113 :=
  checked 3 33 [(2,6), (19,1), (137,1), (46811,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_46811, trivial⟩

theorem prime_22909481779 : Nat.Prime 22909481779 :=
  checked 2 35 [(2,1), (3,1), (43,1), (8963,1), (9907,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_24063822521 : Nat.Prime 24063822521 :=
  checked 3 35 [(2,3), (5,1), (173,1), (3477431,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_3477431, trivial⟩

theorem prime_34852492511 : Nat.Prime 34852492511 :=
  checked 7 36 [(2,1), (5,1), (11,1), (316840841,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_316840841, trivial⟩

theorem prime_37768598939 : Nat.Prime 37768598939 :=
  checked 2 36 [(2,1), (7,1), (8933,1), (301999,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_301999, trivial⟩

theorem prime_39893500481 : Nat.Prime 39893500481 :=
  checked 3 36 [(2,6), (5,1), (19,1), (181,1), (36251,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_36251, trivial⟩

theorem prime_48919385089 : Nat.Prime 48919385089 :=
  checked 47 36 [(2,10), (3,2), (7,1), (758299,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_758299, trivial⟩

theorem prime_103789218157 : Nat.Prime 103789218157 :=
  checked 6 37 [(2,2), (3,1), (13,1), (665315501,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_665315501, trivial⟩

theorem prime_107813198851 : Nat.Prime 107813198851 :=
  checked 3 37 [(2,1), (3,1), (5,2), (7,1), (1213,1), (84649,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_84649, trivial⟩

theorem prime_339430154689 : Nat.Prime 339430154689 :=
  checked 7 39 [(2,6), (3,2), (83,1), (461,1), (15401,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_474357649807 : Nat.Prime 474357649807 :=
  checked 3 39 [(2,1), (3,2), (1439,1), (18313553,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_18313553, trivial⟩

theorem prime_572765416193 : Nat.Prime 572765416193 :=
  checked 3 40 [(2,8), (34061,1), (65687,1)] (by decide +kernel)
    ⟨by norm_num, prime_34061, prime_65687, trivial⟩

theorem prime_1873910269789 : Nat.Prime 1873910269789 :=
  checked 7 41 [(2,2), (3,1), (23,1), (131,1), (51828473,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_51828473, trivial⟩

theorem prime_1937933140999 : Nat.Prime 1937933140999 :=
  checked 3 41 [(2,1), (3,1), (3209,1), (100650937,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_100650937, trivial⟩

theorem prime_2428334329607 : Nat.Prime 2428334329607 :=
  checked 5 42 [(2,1), (173,1), (7018307311,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_7018307311, trivial⟩

theorem prime_3637500363131 : Nat.Prime 3637500363131 :=
  checked 2 42 [(2,1), (5,1), (941,1), (2707,1), (142799,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_142799, trivial⟩

theorem prime_4500779702563 : Nat.Prime 4500779702563 :=
  checked 2 43 [(2,1), (3,2), (11,1), (13,1), (181,1), (457,1), (21139,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_21139, trivial⟩

theorem prime_5197785664537 : Nat.Prime 5197785664537 :=
  checked 13 43 [(2,3), (3,3), (24063822521,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_24063822521, trivial⟩

theorem prime_18193902879301 : Nat.Prime 18193902879301 :=
  checked 2 45 [(2,2), (3,1), (5,2), (127951,1), (473981,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_127951, prime_473981, trivial⟩

theorem prime_18884299469501 : Nat.Prime 18884299469501 :=
  checked 2 45 [(2,2), (5,3), (37768598939,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_37768598939, trivial⟩

theorem prime_27733723987969 : Nat.Prime 27733723987969 :=
  checked 7 45 [(2,14), (3,2), (17,1), (109,1), (101501,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_101501, trivial⟩

theorem prime_35967743720317 : Nat.Prime 35967743720317 :=
  checked 2 46 [(2,2), (3,3), (61,1), (5459584657,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_5459584657, trivial⟩

theorem prime_37768598939003 : Nat.Prime 37768598939003 :=
  checked 2 46 [(2,1), (18884299469501,1)] (by decide +kernel)
    ⟨by norm_num, prime_18884299469501, trivial⟩

theorem prime_37802517468739 : Nat.Prime 37802517468739 :=
  checked 2 46 [(2,1), (3,1), (11,1), (572765416193,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_572765416193, trivial⟩

theorem prime_42079838982127 : Nat.Prime 42079838982127 :=
  checked 3 46 [(2,1), (3,1), (11,1), (154877,1), (4116643,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_154877, prime_4116643, trivial⟩

theorem prime_44479210368001 : Nat.Prime 44479210368001 :=
  checked 13 46 [(2,10), (3,1), (5,3), (19,1), (6096383,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_6096383, trivial⟩

theorem prime_55042286654779 : Nat.Prime 55042286654779 :=
  checked 7 46 [(2,1), (3,1), (41,1), (331,1), (675979253,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_675979253, trivial⟩

theorem prime_84885296460737 : Nat.Prime 84885296460737 :=
  checked 3 47 [(2,6), (19,2), (3674051959,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_3674051959, trivial⟩

theorem prime_85329633085441 : Nat.Prime 85329633085441 :=
  checked 14 47 [(2,11), (3,1), (5,1), (137,1), (383,1), (52937,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_52937, trivial⟩

theorem prime_263861159964737 : Nat.Prime 263861159964737 :=
  checked 3 48 [(2,6), (17,1), (229,1), (373,1), (857,1), (3313,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_597312965317121 : Nat.Prime 597312965317121 :=
  checked 3 50 [(2,9), (5,1), (13,2), (17,1), (31,2), (84509,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_84509, trivial⟩

theorem prime_599266224375083 : Nat.Prime 599266224375083 :=
  checked 2 50 [(2,1), (11,1), (29,1), (41,1), (22909481779,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_22909481779, trivial⟩

theorem prime_643966863870017 : Nat.Prime 643966863870017 :=
  checked 3 50 [(2,6), (19,1), (3259,1), (162497089,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_162497089, trivial⟩

theorem prime_1028919454842049 : Nat.Prime 1028919454842049 :=
  checked 17 50 [(2,6), (3,1), (7,1), (11,1), (83,1), (838515959,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_838515959, trivial⟩

theorem prime_1035435153039281 : Nat.Prime 1035435153039281 :=
  checked 3 50 [(2,4), (5,1), (7,1), (23,1), (34759,1), (2312809,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_34759, prime_2312809, trivial⟩

theorem prime_1776230230835549 : Nat.Prime 1776230230835549 :=
  checked 2 51 [(2,2), (23,1), (97,1), (14957,1), (13307461,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_13307461, trivial⟩

theorem prime_2016740837840357 : Nat.Prime 2016740837840357 :=
  checked 2 51 [(2,2), (97,1), (5197785664537,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_5197785664537, trivial⟩

theorem prime_45213301836948227 : Nat.Prime 45213301836948227 :=
  checked 2 56 [(2,1), (43,1), (181,1), (139511,1), (20820001,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_139511, prime_20820001, trivial⟩

theorem prime_125845907118767431 : Nat.Prime 125845907118767431 :=
  checked 3 57 [(2,1), (3,1), (5,1), (7,1), (599266224375083,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_599266224375083, trivial⟩

theorem prime_375317081677981031 : Nat.Prime 375317081677981031 :=
  checked 7 59 [(2,1), (5,1), (7,2), (21977,1), (34852492511,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_21977, prime_34852492511, trivial⟩

theorem prime_454010980164478921 : Nat.Prime 454010980164478921 :=
  checked 11 59 [(2,3), (3,2), (5,1), (673,1), (1873910269789,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1873910269789, trivial⟩

theorem prime_591100350038949953 : Nat.Prime 591100350038949953 :=
  checked 3 60 [(2,6), (41,1), (71,1), (5737,1), (553036999,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_553036999, trivial⟩

theorem prime_1452417519994576991 : Nat.Prime 1452417519994576991 :=
  checked 11 61 [(2,1), (5,1), (39929,1), (3637500363131,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_39929, prime_3637500363131, trivial⟩

theorem prime_3592994388016967449 : Nat.Prime 3592994388016967449 :=
  checked 7 62 [(2,3), (3,1), (193,1), (887,1), (6163,1), (141896669,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_141896669, trivial⟩

theorem prime_5659846138409757443 : Nat.Prime 5659846138409757443 :=
  checked 2 63 [(2,1), (37,1), (61,1), (647,1), (1937933140999,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1937933140999, trivial⟩

theorem prime_11619340159956615929 : Nat.Prime 11619340159956615929 :=
  checked 3 64 [(2,3), (1452417519994576991,1)] (by decide +kernel)
    ⟨by norm_num, prime_1452417519994576991, trivial⟩

theorem prime_11808555662383313927 : Nat.Prime 11808555662383313927 :=
  checked 5 64 [(2,1), (317,1), (1741,1), (281581,1), (37993159,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_281581, prime_37993159, trivial⟩

theorem prime_39257233394241687553 : Nat.Prime 39257233394241687553 :=
  checked 5 66 [(2,12), (3,3), (7,1), (13,1), (83,1), (167,1), (443,1), (635267,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_635267, trivial⟩

theorem prime_44314553679775148239 : Nat.Prime 44314553679775148239 :=
  checked 3 66 [(2,1), (3,1), (7,1), (1019,1), (1035435153039281,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1035435153039281, trivial⟩

theorem prime_1668576469005068046209 : Nat.Prime 1668576469005068046209 :=
  checked 3 71 [(2,7), (41,1), (179,1), (1776230230835549,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1776230230835549, trivial⟩

theorem prime_1941652873379861968057 : Nat.Prime 1941652873379861968057 :=
  checked 10 71 [(2,3), (3,1), (199,1), (80396681,1), (5056722851,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_80396681, prime_5056722851, trivial⟩

theorem prime_2541017560058523154339 : Nat.Prime 2541017560058523154339 :=
  checked 2 72 [(2,1), (3,1), (19,1), (73,1), (97,1), (28937261,1), (108780437,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_28937261, prime_108780437, trivial⟩

theorem prime_2892049943647730726771 : Nat.Prime 2892049943647730726771 :=
  checked 7 72 [(2,1), (5,1), (7,2), (13,1), (454010980164478921,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_454010980164478921, trivial⟩

theorem prime_8560231469306820683833 : Nat.Prime 8560231469306820683833 :=
  checked 5 73 [(2,3), (3,1), (41,1), (1278859849,1), (6802482877,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1278859849, prime_6802482877, trivial⟩

theorem prime_8658565074311022385171 : Nat.Prime 8658565074311022385171 :=
  checked 2 73 [(2,1), (3,1), (5,1), (769,1), (375317081677981031,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_375317081677981031, trivial⟩

theorem prime_19301855478655894221313 : Nat.Prime 19301855478655894221313 :=
  checked 5 75 [(2,9), (3,2), (31,1), (67,1), (2016740837840357,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2016740837840357, trivial⟩

theorem prime_20528439005046674987321 : Nat.Prime 20528439005046674987321 :=
  checked 3 75 [(2,3), (5,1), (7,1), (353,1), (66841,1), (608633,1), (5105341,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_66841, prime_608633, prime_5105341, trivial⟩

theorem prime_256315378483819457414377 : Nat.Prime 256315378483819457414377 :=
  checked 5 78 [(2,3), (3,1), (241,1), (44314553679775148239,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_44314553679775148239, trivial⟩

theorem prime_945929930653739550435841 : Nat.Prime 945929930653739550435841 :=
  checked 19 80 [(2,9), (3,3), (5,1), (7,1), (11,1), (3229,1), (55042286654779,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_55042286654779, trivial⟩

theorem prime_6507323030553372081125959 : Nat.Prime 6507323030553372081125959 :=
  checked 3 83 [(2,1), (3,1), (17,1), (29,1), (1399,1), (647557,1), (2428334329607,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_647557, prime_2428334329607, trivial⟩

theorem prime_9081635623247840421845761 : Nat.Prime 9081635623247840421845761 :=
  checked 35 83 [(2,8), (3,1), (5,1), (31,1), (109,1), (16633,1), (42079838982127,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_42079838982127, trivial⟩

theorem prime_11105471783607285990800641 : Nat.Prime 11105471783607285990800641 :=
  checked 13 84 [(2,8), (3,1), (5,1), (2892049943647730726771,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_2892049943647730726771, trivial⟩

theorem prime_32206359010364528536290817 : Nat.Prime 32206359010364528536290817 :=
  checked 5 85 [(2,9), (3,2), (17,1), (31,1), (907,1), (25782919,1), (567125497,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_25782919, prime_567125497, trivial⟩

theorem prime_347464358599420020835395247 : Nat.Prime 347464358599420020835395247 :=
  checked 5 89 [(2,1), (3,1), (7,1), (13,1), (31,1), (20528439005046674987321,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_20528439005046674987321, trivial⟩

theorem prime_9112210939212746840571062273 : Nat.Prime 9112210939212746840571062273 :=
  checked 3 93 [(2,11), (17,1), (103,1), (2541017560058523154339,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_2541017560058523154339, trivial⟩

theorem prime_9385306495906616750434715279 : Nat.Prime 9385306495906616750434715279 :=
  checked 19 93 [(2,1), (103789218157,1), (45213301836948227,1)] (by decide +kernel)
    ⟨by norm_num, prime_103789218157, prime_45213301836948227, trivial⟩

theorem prime_691139211252664387247610936257 : Nat.Prime 691139211252664387247610936257 :=
  checked 3 100 [(2,6), (13,1), (97,1), (109,1), (113,1), (971,1), (18959,1), (37768598939003,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_37768598939003, trivial⟩

theorem prime_7771646317471635593256655841281 : Nat.Prime 7771646317471635593256655841281 :=
  checked 13 103 [(2,11), (3,2), (5,1), (7,1), (47,1), (256315378483819457414377,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_256315378483819457414377, trivial⟩

theorem prime_33148414754521377158661653339009 : Nat.Prime 33148414754521377158661653339009 :=
  checked 3 105 [(2,7), (229,1), (401,1), (1035409,1), (5741893,1), (474357649807,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_1035409, prime_5741893, prime_474357649807, trivial⟩

theorem prime_50371820661280557468591822606083 : Nat.Prime 50371820661280557468591822606083 :=
  checked 2 106 [(2,1), (11,1), (18193902879301,1), (125845907118767431,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_18193902879301, prime_125845907118767431, trivial⟩

theorem prime_87706468640521797294901519524699649 : Nat.Prime 87706468640521797294901519524699649 :=
  checked 35 117 [(2,9), (3,3), (11,1), (19,1), (934069,1), (123167801,1), (263861159964737,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_934069, prime_123167801, prime_263861159964737, trivial⟩

theorem prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 :=
  checked 3 119 [(2,7), (17,1), (569,1), (1949,1), (109367,1), (33641327,1), (37802517468739,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_109367, prime_33641327, prime_37802517468739, trivial⟩

theorem prime_663490630862181023420758843785056257 : Nat.Prime 663490630862181023420758843785056257 :=
  checked 11 119 [(2,12), (3,3), (83,1), (30013,1), (425519,1), (5659846138409757443,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_30013, prime_425519, prime_5659846138409757443, trivial⟩

theorem prime_40537064117578080824403756706178964481 : Nat.Prime 40537064117578080824403756706178964481 :=
  checked 43 125 [(2,10), (3,1), (5,1), (17,1), (13978969,1), (11105471783607285990800641,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_13978969, prime_11105471783607285990800641, trivial⟩

theorem prime_63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 :=
  checked 7 126 [(2,6), (3,1), (11,1), (17,1), (251,1), (20249,1), (347464358599420020835395247,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_20249, prime_347464358599420020835395247, trivial⟩

theorem prime_200124615191081898173937731774136911189 : Nat.Prime 200124615191081898173937731774136911189 :=
  checked 2 128 [(2,2), (157,1), (787,1), (62224837,1), (6507323030553372081125959,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_62224837, prime_6507323030553372081125959, trivial⟩

theorem prime_328516339886958171419482857961643272193 : Nat.Prime 328516339886958171419482857961643272193 :=
  checked 3 128 [(2,11), (7,1), (373,1), (2129,1), (2483493479,1), (11619340159956615929,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_2483493479, prime_11619340159956615929, trivial⟩

theorem prime_506060190832207779694850270816882633281 : Nat.Prime 506060190832207779694850270816882633281 :=
  checked 11 129 [(2,6), (3,1), (5,1), (41,1), (10099,1), (107813198851,1), (11808555662383313927,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_107813198851, prime_11808555662383313927, trivial⟩

theorem prime_5189667641633884250428103426001434457601 : Nat.Prime 5189667641633884250428103426001434457601 :=
  checked 11 132 [(2,9), (3,1), (5,2), (2683,1), (50371820661280557468591822606083,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_50371820661280557468591822606083, trivial⟩

theorem prime_24616619374763459476215125737554777509377 : Nat.Prime 24616619374763459476215125737554777509377 :=
  checked 5 135 [(2,9), (3,2), (11,1), (149,1), (347287,1), (9385306495906616750434715279,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_347287, prime_9385306495906616750434715279, trivial⟩

theorem prime_12914340854285079433782775726161803964147713 : Nat.Prime 12914340854285079433782775726161803964147713 :=
  checked 3 144 [(2,11), (7,1), (8431,1), (82981,1), (150418409,1), (8560231469306820683833,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_82981, prime_150418409, prime_8560231469306820683833, trivial⟩

theorem prime_15624307475317816130204755452289007981717441 : Nat.Prime 15624307475317816130204755452289007981717441 :=
  checked 3 144 [(2,6), (5,1), (19,1), (31,1), (1187,1), (35967743720317,1), (1941652873379861968057,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_35967743720317, prime_1941652873379861968057, trivial⟩

theorem prime_331192380488114152600457428497953408512758882817 : Nat.Prime 331192380488114152600457428497953408512758882817 :=
  checked 5 158 [(2,9), (3,1), (263,1), (55411,1), (914941,1), (4500779702563,1), (3592994388016967449,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_55411, prime_914941, prime_4500779702563, prime_3592994388016967449, trivial⟩

theorem prime_229129451218312636212271855141890456413162628857895305855807471764733953 : Nat.Prime 229129451218312636212271855141890456413162628857895305855807471764733953 :=
  checked 19 238 [(2,15), (3,1), (7,1), (192161,1), (8658565074311022385171,1), (200124615191081898173937731774136911189,1)] (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_192161, prime_8658565074311022385171, prime_200124615191081898173937731774136911189, trivial⟩

end DirectLucas

section
/-
# Two exclusions in the direct-source branch of Erdős 1052

Write a for the exponent of 2 in the unitary perfect number n. Under the
hypotheses of #57115.H1, the cases a=64u and a=128u with u odd are
impossible. In particular the exact fixed-source bound is equivalent to
the remaining a=16u case from @overhex's reduction #70377.

At index six a finite sieve and a discounted reciprocal bound force
13 or 713 to divide u. The former forces four distinct repeated primes
where the admissibility product permits only three. In the latter case
three specified repeated primes give a five-prime cap, and the remaining
weighted sum falls below the necessary lower bound.

At index seven the odd part u must be divisible by 7, 15, 9, or 51.
In the first two cases eight explicit prime divisors of the binary seed
must repeat, exceeding the seven-prime cap. In the last two, seven forced
primes exhaust the support, and their product of (1+5/p) is too small.

Credit: @overhex's #70377 supplies the index split, the index-eight
exclusion, and several of the seed transfers. The proof below includes
@AlfredMelson's #56972 seven-prime theorem specialized to this parent.
The normalized source and unique-parent identities are @adammcarter's;
the two classical Fermat prime certificates come from work credited
to @jaredsaintaubin (PR #39881) and @adammcarter. Integer factors used
for the index-seven certificates were obtained from the Cunningham Project
November 2026 main tables and FactorDB. All primality, divisibility,
support, and rational inequalities are checked in Lean.

Cunningham main tables: https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
FactorDB queries: https://factordb.com/index.php?query=2%5E1920%2B1
and https://factordb.com/index.php?query=2%5E6528%2B1.
-/

/-
For the direct-seed branch of Erdős 1052, write a for the exponent of 2
in n. The repeated odd prime support has at most ten elements. When a
is 256 times an odd integer, the forced large prime divisors and the
finite menu for the remaining primes give a rate below 176/1000000,
contradicting the strict lower bound from the parent reduction.

The three cases below concern a equal to 16, 64 or 128 times an
odd integer. Each step records the extra arithmetic restrictions proved
below. The direct-seed target and rate lower bound come from @rodolfoquint's
#57115. We use its ten-prime bound, based on @drdedge's #43421 and
@sanchan's #24494, and adapt the odd-order argument from #65535.
-/

namespace LowerDirectOrder

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]

end LowerDirectOrder

/- Arithmetic certificates for the exact dyadic-index-eight seed. -/

namespace DirectEight

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem menu_eight {p u : ℕ} (hp : p.Prime) (h2 : 2 < p) (hlt : p < 280000)
    (hu : Odd u) (hd : p ∣ 2^(256*u)+1) :
    p ∈ ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,
          119809,151553,187393,228353,242689} : Finset ℕ) := by
  let C : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,
    101377,119809,151553,187393,228353,242689}
  let pass (j : ℕ) : Bool :=
    let q := 512*j+1
    let v := j / j.gcd 1024
    decide (j ≠ 0 → v % 2 = 1 ∧ q-1 ∣ 256*v*2048 ∧ (q ∣ 2^(256*v)+1 → q ∈ C))
  have tab : (List.range 547).all pass = true := by
    dsimp only [pass, C]
    decide +kernel
  have hd' : p ∣ (2^u)^(2^8)+1 := by
    simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have eq : p=512*j+1 := by omega
  have hr := List.all_eq_true.mp tab j (List.mem_range.mpr (by omega))
  simp only [pass, decide_eq_true_eq] at hr
  rw [← eq] at hr
  have nonzero : j ≠ 0 := by intro h; subst j; simp at eq; omega
  obtain ⟨ho,hm,hc⟩ := hr nonzero
  exact hc (LowerDirectOrder.neg_one_at_odd_part (mult:=1024) hp h2 hu ⟨(j / j.gcd 1024)/2, by omega⟩ hm ((Nat.coprime_two_right.mpr hu).pow_right 10) hd)

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^256)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^256)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(256*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^256)^(u%k))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k, Nat.mod_lt _ hk⟩ hr
  rw [← Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem no_thirteen {S : Finset ℕ} {u : ℕ} (h13 : ¬13 ∣ u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1) :
    13313∉S ∧ 39937∉S ∧ 119809∉S := by
  refine ⟨fun h => h13 (period_dvd (p:=13313) (k:=26) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))), ?_, ?_⟩
  · intro h
    exact h13 (period_dvd (p:=39937) (k:=26) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))
  · intro h
    exact h13 (period_dvd (p:=119809) (k:=234) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (pure _ h (by decide)))

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

private theorem odd_quot {d u : ℕ} (hu : Odd u) (hd : d ∣ u) :
    ∃ v, u=d*v ∧ Odd v := by
  obtain ⟨v,hv⟩ := hd
  refine ⟨v,hv,?_⟩
  rw [hv] at hu
  exact (Nat.odd_mul.mp hu).2

theorem partner37 {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^(256*u)+1)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S)
    (h : 37889∈S) : 151553∈S := by
  have h37 : 37 ∣ u := period_dvd (p:=37889) (k:=74) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (pure _ h (by decide))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h37
  apply rep _ (by norm_num) (by decide) (by decide)
  rw [hv, ← Nat.mul_assoc]
  exact (by decide +kernel : 151553 ∣ (2:ℕ)^(256*37)+1).trans (odd_lift hodd)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem large_rows : (List.range 1954).all (fun j =>
    decide (j = 0 ∨ (¬ 512*j+1 ∣ (2^256+1 : ℕ)) ∧ ¬512*j+1 ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ))) = true := by
  decide +kernel

private theorem large_factor {p : ℕ} (hp : p.Prime) (hd : p ∣ (2^256+1 : ℕ) ∨ p ∣ ((2^3328+1)/((2^256+1)*13313*39937) : ℕ)) :
    1000000 ≤ p := by
  have hwhole : p ∣ (2^13)^(2^8)+1 := by
    rcases hd with ha | hb
    · exact ha.trans (by decide +kernel : (2^256+1 : ℕ) ∣ (2^13)^(2^8)+1)
    · exact hb.trans (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2^13)^(2^8)+1)
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (by decide +kernel : ¬2 ∣ (2^13)^(2^8)+1) hwhole
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by have := hp.two_le; omega) hwhole
  norm_num at hj
  have eq : p=512*j+1 := by omega
  by_contra! hsmall
  have hrow := List.all_eq_true.mp large_rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rcases hrow with hzero | hbad
  · have := hp.two_le
    omega
  · rw [← eq] at hbad
    exact hd.elim hbad.1 hbad.2

theorem large_pair {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h13 : 13 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(256*u)+1 → p∈S) :
    ∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s := by
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (2^256+1 : ℕ) (by decide +kernel)
  obtain ⟨s,hps,hs,hs3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) (by decide +kernel)
  have lr := large_factor hpr (.inl hr)
  have ls := large_factor hps (.inr hs)
  have hrS := rep r hpr (by omega) hr3 (hr.trans (odd_lift hu))
  obtain ⟨v,hv,hodd⟩ := odd_quot hu h13
  have hd : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ 2^(256*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact (by decide +kernel : ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) ∣ (2:ℕ)^(256*13)+1).trans (odd_lift hodd)
  have hsS := rep s hps (by omega) hs3 (hs.trans hd)
  refine ⟨r,hrS,s,hsS,?_,lr,ls⟩
  rintro rfl
  have hg := Nat.dvd_gcd hr hs
  rw [show (2^256+1 : ℕ).gcd ((2^3328+1)/((2^256+1)*13313*39937) : ℕ) = 1 by decide +kernel] at hg
  exact hpr.not_dvd_one hg

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem seed_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (floor : ∀z∈S,2100≤z) :
    ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^padicValNat 2 n+1 → p∈S := by
  intro p hpr h5p hmod hd
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  by_contra hpS
  have hm := seed p hpr (by omega) hpS hd
  have m5 : 5 ∈ P := (hmem _).mpr ⟨by norm_num, by decide, h5, big_notMem floor (by decide)⟩
  have h3 : 3 ∣ p+1 := by omega
  have he := unique 3 (by norm_num) (by decide) (big_notMem floor (by decide))
    p hm 5 m5 h3 (by decide)
  omega

end DirectEight

namespace LowIndexRate

private theorem product_loss (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    (∏ z ∈ S, (1+x z)) - 1 ≤ (∏ z ∈ S, (1+x z)) * ∑ z ∈ S, x z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₀ : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have h₁ := hx a (Finset.mem_insert_self ..)
    have hp : 0 ≤ ∏ z ∈ s, (1+x z) :=
      Finset.prod_nonneg (fun z hz => by linarith only [h₀ z hz])
    have hs : 0 ≤ ∑ z ∈ s, x z := Finset.sum_nonneg h₀
    have extra := mul_nonneg (mul_nonneg h₁ hp)
      (add_nonneg h₁ hs)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith only [ih h₀, extra]

/-- Linear upper bound on the discounted rate. -/
theorem linear_rate (S : Finset ℕ) (hcard : S.card ≤ 10) (hfloor : ∀ z ∈ S, 13313 ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    let d := fun z : ℕ => c/z-2/(3*(z:ℚ)-2)
    let w := fun z : ℕ => (1001/1000)*c/((z:ℚ)-1) - (if z%3=2 then d z else 0)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - (∑ z ∈ S.filter (fun z => z%3=2), d z) ≤
      ∑ z ∈ S, w z := by
  intro c d w
  let x := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  have floorQ (z : ℕ) (hz : z ∈ S) : (13313:ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hnon (z : ℕ) (hz : z ∈ S) : 0 ≤ x z :=
    div_nonneg zero_le_one (by linarith only [floorQ z hz])
  have bound (z : ℕ) (hz : z ∈ S) : x z ≤ 1/13312 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [floorQ z hz])
  have hprod : (∏ z ∈ S, (1+x z)) ≤ (1001:ℚ)/1000 := by
    calc
      _ ≤ ∏ _z ∈ S, (1+(1:ℚ)/13312) :=
        Finset.prod_le_prod (fun z hz => by linarith only [hnon z hz])
          (fun z hz => by linarith only [bound z hz])
      _ = (1+1/13312 : ℚ)^S.card := by simp
      _ ≤ (1+1/13312 : ℚ)^10 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ _ := by norm_num
  have eqprod : (∏ z ∈ S, (z:ℚ)/(z-1)) = ∏ z ∈ S, (1+x z) := by
    apply Finset.prod_congr rfl
    intro z hz
    have hn : (z:ℚ)-1 ≠ 0 := by linarith only [floorQ z hz]
    dsimp only [x]
    field_simp
    ring
  have hb := (product_loss S x hnon).trans
    (mul_le_mul_of_nonneg_right hprod (Finset.sum_nonneg hnon))
  rw [eqprod]
  simp only [w, Finset.sum_sub_distrib, Finset.sum_filter]
  apply sub_le_sub_right
  calc
    _ ≤ c*((1001/1000)*∑ z ∈ S, x z) := mul_le_mul_of_nonneg_left hb (by norm_num [c])
    _ = ∑ z ∈ S, (1001/1000)*c/((z:ℚ)-1) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [x]
      ring

/-- Pad the sum to k slots at rate m; only the positive excess on Q is charged. -/
theorem slots (S Q : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hc : S.card ≤ k) (hm : 0 ≤ m) (hout : ∀ z ∈ S, z ∉ Q → w z ≤ m) :
    ∑ z ∈ S, w z ≤ k*m + ∑ z ∈ Q, max (w z-m) 0 := by
  classical
  have h := Finset.sum_le_sum (s:=S) (g:=fun z => m +
    (if z∈Q then max (w z-m) 0 else 0)) (f:=w) (fun z hz => by
      split_ifs with h
      · linarith only [le_max_left (w z-m) (0:ℚ)]
      · linarith only [hout z hz h])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card:ℚ) ≤ k) hm)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_right _ _)))

theorem tail_weight (z L : ℕ) (hL : 2 ≤ L) (hz : L ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    (1001/1000)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0) ≤
      (1001/1000)*c/((L:ℚ)-1) := by
  intro c
  have h₁ : (2:ℚ) ≤ L := by exact_mod_cast hL
  have h₂ : (L:ℚ) ≤ z := by exact_mod_cast hz
  have ht : (1001/1000)*c/((z:ℚ)-1) ≤ (1001/1000)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have hd : 2/(3*(z:ℚ)-2) ≤ c/z := by
    calc _ ≤ 1/(z:ℚ) := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [c]) (by linarith)
  split_ifs <;> linarith

end LowIndexRate

namespace LowIndexRate

private theorem reserve (S Q T : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hT : T ⊆ S) (hc : (S \ T).card ≤ k) (hm : 0 ≤ m)
    (cover : ∀ z ∈ S, z < 280000 → z ∉ T → z ∈ Q)
    (tail : ∀ z : ℕ, 280000 ≤ z → w z ≤ m) :
    ∑ z ∈ S, w z ≤ (k*m + ∑ z ∈ Q, max (w z-m) 0) + ∑ z ∈ T, w z := by
  have h := slots (S \ T) Q w m k hc hm (by
    intro z hz hn
    apply tail
    by_contra! hl
    exact hn (cover z (Finset.mem_sdiff.mp hz).1 hl (Finset.mem_sdiff.mp hz).2))
  calc _ = (∑ z ∈ S \ T, w z) + ∑ z ∈ T, w z := (Finset.sum_sdiff hT).symm
       _ ≤ _ := add_le_add h (le_refl _)

theorem eight_rate (S : Finset ℕ) (hc : S.card ≤ 10)
    (cover : ∀ z ∈ S, z < 280000 → z ∈
        ({13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689} : Finset ℕ))
    (cases8 : (13313 ∉ S ∧ 39937 ∉ S ∧ 119809 ∉ S) ∨
      (∃ r ∈ S, ∃ s ∈ S, r ≠ s ∧ 1000000 ≤ r ∧ 1000000 ≤ s ∧ (37889 ∈ S → 151553 ∈ S))) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) -
      (∑ z ∈ S.filter (fun z => z%3=2), (c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  let w := fun z : ℕ => (1001/1000)*c/((z:ℚ)-1) -
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  have low : ∀ z ∈ M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 13313 ≤ z := by
    by_cases hl : z < 280000
    · exact low z (cover z hz hl)
    · exact (by decide : 13313 ≤ 280000).trans (Nat.le_of_not_gt hl)
  apply lt_of_le_of_lt (linear_rate S hc floor)
  change ∑ z ∈ S, w z < 176/1000000
  have tail (z : ℕ) (hz : 280000 ≤ z) : w z ≤ (1001/1000)*c/279999 :=
    by simpa only [Nat.cast_ofNat, show (280000:ℚ)-1=279999 by norm_num] using (tail_weight z 280000 (by decide) hz)
  rcases cases8 with ⟨h13,h39,h119⟩ | ⟨r,hr,s,hs,hrs,hrL,hsL,hpartner⟩
  · let Q := ((M.erase 13313).erase 39937).erase 119809
    let m : ℚ := 1/200000
    have h := reserve S Q ∅ w m 10 (Finset.empty_subset _) (by simpa using hc)
      (by norm_num [m]) (by
        intro z hz hl _
        simp only [Q, Finset.mem_erase]
        exact ⟨fun he => h119 (he ▸ hz),fun he => h39 (he ▸ hz),
          fun he => h13 (he ▸ hz),cover z hz hl⟩)
      (fun z hz => (tail z hz).trans (by norm_num [m,c]))
    exact h.trans_lt (by dsimp only [Q,M,m,w,c]; decide +kernel)
  · let big : ℚ := (1001/1000)*c/999999
    have wr : w r ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight r 1000000 (by decide) hrL)
    have ws : w s ≤ big := by simpa only [Nat.cast_ofNat, show (1000000:ℚ)-1=999999 by norm_num] using (tail_weight s 1000000 (by decide) hsL)
    by_cases h37889 : 37889 ∈ S
    · let Q := M.erase 151553
      let T : Finset ℕ := {r,s,151553}
      let m : ℚ := 1/80000
      have hrn : r ≠ 151553 := by omega
      have hsn : s ≠ 151553 := by omega
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.insert_subset hs
        (Finset.singleton_subset_iff.mpr (hpartner h37889)))
      have tc : T.card = 3 := by simp [T, hrs, hrn, hsn]
      have card : (S \ T).card ≤ 7 := by rw [Finset.card_sdiff_of_subset inc, tc]; omega
      have h := reserve S Q T w m 7 inc card (by norm_num [m]) (by
        intro z hz hl hout
        apply Finset.mem_erase.mpr
        refine ⟨?_,cover z hz hl⟩
        rintro rfl
        exact hout (by simp [T]))
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big + w 151553 := by
        simp only [T, Finset.sum_insert (by simp [hrs,hrn] : r ∉ ({s,151553}:Finset ℕ)),
          Finset.sum_insert (by simpa using hsn : s ∉ ({151553}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel
    · let Q := M.erase 37889
      let T : Finset ℕ := {r,s}
      let m : ℚ := 1/125000
      have inc : T ⊆ S := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hs)
      have tc : T.card = 2 := by simp [T,hrs]
      have card : (S \ T).card ≤ 8 := by rw [Finset.card_sdiff_of_subset inc,tc]; omega
      have h := reserve S Q T w m 8 inc card (by norm_num [m]) (by
        intro z hz hl _
        exact Finset.mem_erase.mpr ⟨fun he => h37889 (he ▸ hz),cover z hz hl⟩)
        (fun z hz => (tail z hz).trans (by norm_num [m,c]))
      have cost : ∑ z ∈ T, w z ≤ 2*big := by
        simp only [T, Finset.sum_insert (by simpa using hrs : r ∉ ({s}:Finset ℕ)), Finset.sum_singleton]
        linarith only [wr,ws]
      apply h.trans_lt
      apply lt_of_le_of_lt (add_le_add (le_refl _) cost)
      dsimp only [Q,M,m,w,c,big]; decide +kernel

end LowIndexRate

namespace LowerDirect

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem least_rate (p q : Prop) [Decidable p] [Decidable q] :
    (176 : ℚ)/1000000 ≤ (if p then (if q then 176 else 361) else if q then 239 else 424)/1000000 := by
  split_ifs <;> norm_num

theorem two_of_floor {S : Finset ℕ} (floor : ∀ z ∈ S, 13313 ≤ z)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ))) : 2 ≤ S.card := by
  by_contra! h
  have hb : (∏ z ∈ S, (1+5/(z:ℚ))) ≤ (1+5/13313 : ℚ)^1 := by
    calc _ ≤ ∏ _z ∈ S, (1+5/13313 : ℚ) := by
              apply Finset.prod_le_prod (fun z _ => by positivity)
              intro z hz
              have hh : (13313:ℚ) ≤ z := by exact_mod_cast floor z hz
              have := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
                (by norm_num : (0:ℚ)<13313) hh
              linarith only [this]
         _ = (1+5/13313 : ℚ)^S.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (hb.trans (by norm_num))) thick

theorem impossible_eight {n : ℕ} {S : Finset ℕ} {u : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (fat : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48 ≤ padicValNat 2 n)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hc : S.card ≤ 10) (eqn : padicValNat 2 n = 256*u) (odd : Odd u)
    (pure : ∀z∈S, z<280000 → z∣2^(padicValNat 2 n)+1) : False := by
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,(adm z hz).1,(adm z hz).2⟩) fat
  have pp : ∀z∈S, z<280000 → z∣2^(256*u)+1 := by simpa only [eqn] using pure
  have hrep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at hrep
  let M : Finset ℕ := {13313,37889,39937,64513,76801,80897,83969,87041,95233,101377,119809,151553,187393,228353,242689}
  have cover (z : ℕ) (hz : z∈S) (hl : z<280000) : z∈M :=
    DirectEight.menu_eight ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl odd (pp z hz hl)
  have base : ∀z∈M, 13313 ≤ z := by dsimp only [M]; decide +kernel
  have fl (z : ℕ) (hz : z∈S) : 13313 ≤ z := by
    by_cases hl : z<280000
    · exact base z (cover z hz hl)
    · exact (by decide : 13313≤280000).trans (Nat.le_of_not_gt hl)
  have hi := LowIndexRate.eight_rate S hc cover (by
    by_cases h13 : 13∣u
    · obtain ⟨r,hr,s,hs,ne,hrL,hsL⟩ := DirectEight.large_pair odd h13 hrep
      exact Or.inr ⟨r,hr,s,hs,ne,hrL,hsL, DirectEight.partner37 odd pp hrep⟩
    · exact Or.inl (DirectEight.no_thirteen h13 pp))
  have lo := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    (two_of_floor fl thick) (Or.inr rfl) (fun z hz => (by decide : 7000≤13313).trans (fl z hz))
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge hi.le) ((least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

theorem dyadic_cases {a : ℕ} (h16 : 16∣a) (hne : a%64≠32) (h512 : ¬512∣a) :
    (∃ u, a=16*u ∧ Odd u) ∨ (∃ u, a=64*u ∧ Odd u) ∨
      (∃ u, a=128*u ∧ Odd u) ∨ (∃ u, a=256*u ∧ Odd u) := by
  by_cases h32 : 32∣a
  · have h64 : 64∣a := by omega
    by_cases h128 : 128∣a
    · by_cases h256 : 256∣a
      · exact Or.inr (Or.inr (Or.inr ⟨a/256,by omega,a/512,by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a/128,by omega,a/256,by omega⟩))
    · exact Or.inr (Or.inl ⟨a/64,by omega,a/128,by omega⟩)
  · exact Or.inl ⟨a/16,by omega,a/32,by omega⟩

private theorem base_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    {q : ℕ} (hp : q.Prime) (hodd : q≠2) (hd : q ∣ 2^(padicValNat 2 n)+1) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at hprod
  exact (hp.dvd_mul.mp (hd.trans hprod)).resolve_left (fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))

private theorem seed_multiple {d u q : ℕ} (odd : Odd u) (hd : q∣2^d+1) : q∣2^(d*u)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^d : ℕ) 1 odd
  rw [one_pow, ← pow_mul] at h
  exact hd.trans h

theorem four_restrictions {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2∣n)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(padicValNat 2 n)+1 → p∈S)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 16*u) (odd : Odd u) :
    65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u := by
  have block (p d : ℕ) (hp : p.Prime) (hodd : p≠2) (bad : ¬p∣n)
      (base : p ∣ 2^(16*d)+1) : ¬ d∣u := by
    rintro ⟨v,hv⟩
    have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
    apply bad
    apply base_component hn h2 hp hodd
    rw [eqn,hv,← Nat.mul_assoc]
    exact seed_multiple ov base
  refine ⟨rep 65537 (by norm_num) (by decide) (by decide) (by rw [eqn]; exact seed_multiple odd (by decide : 65537∣2^16+1)),?_,?_⟩
  · refine block 193 3 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(193=2 ∨ 193=3 ∨ 193=5 ∨ 193=7 ∨ 193=19 ∨ 193=31 ∨ 193=223 ∨ 193=991 ∨ 193=1783)) (small 193 (by norm_num) h (by decide))
  · refine block 449 7 (by norm_num) (by decide) ?_ (by decide)
    intro h
    exact (by decide : ¬(449=2 ∨ 449=3 ∨ 449=5 ∨ 449=7 ∨ 449=19 ∨ 449=31 ∨ 449=223 ∨ 449=991 ∨ 449=1783)) (small 449 (by norm_num) h (by decide))

end LowerDirect

namespace DirectIndexSix

/-- The odd order of 2^64 modulo 137089 excludes it from the binary seed. -/
theorem not_seed_137089 (u : ℕ) : ¬137089 ∣ 2 ^ (64*u) + 1 := by
  intro hd
  have hp : ((2^64 : ℕ)^1071) ≡ 1 [MOD 137089] := by decide +kernel
  have hneg : 137089 ∣ (2^(64*u))^1071 + 1 :=
    hd.trans (by
      have h := Odd.nat_add_dvd_pow_add_pow (2^(64*u)) 1 (by decide : Odd 1071)
      simpa only [one_pow] using h)
  have hreord : (2^(64*u))^1071 = ((2^64)^1071)^u := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_right_comm, Nat.mul_assoc]
  rw [hreord] at hneg
  have himp := ((hp.pow u).add_right 1).dvd_iff (dvd_refl 137089)
  have htwo : 137089 ∣ 2 := by simpa using himp.mp hneg
  exact (by decide : ¬137089 ∣ 2) htwo

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- At index six, the direct-kernel condition forces the smaller F6 factor
to repeat. Its putative simple successor chain would give 5 two sources. -/
theorem forced_274177 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (pure : ∀ q ∈ S, q < 280000 → q ∣ 2^padicValNat 2 n + 1)
    (ha : padicValNat 2 n = 64*u) (hu : Odd u) :
    137089 ∉ S ∧ 274177 ∈ S := by
  have h137 : 137089 ∉ S := fun h => not_seed_137089 u (ha ▸ pure _ h (by decide))
  refine ⟨h137, ?_⟩
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS
    (dvd_of_one_le_padicValNat (by omega))
  obtain ⟨child, seed, uniqueParent, _⟩ := facts hP hK E
  have outside (q : ℕ) (hq : q < 128) : q ∉ S := fun h => (not_le.mpr hq) (hmin q h)
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by decide, by decide, h19, outside 19 (by decide)⟩
  have hd : 274177 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow (2^64) 1 hu
    exact (by decide : 274177 ∣ 2^64+1).trans (by simpa only [one_pow] using h)
  by_contra h274
  have p₁ := seed 274177 (by norm_num) (by decide) h274 hd
  have p₂ := child 137089 (by norm_num) (by decide) h137 274177 p₁ (by decide)
  have eq := uniqueParent 5 (by norm_num) (by decide) (outside 5 (by decide))
    137089 p₂ 19 m19 (by decide) (by decide)
  omega

end DirectIndexSix

/- In the direct-seed branch, order and discounted-product bounds restrict the odd cofactor at index seven to four divisibility cases. -/

namespace K7Direct

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) 128 (42^9)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rows3 : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) 384 (3570^9)) = true := by decide +kernel

private theorem pool_by_rows {p t j b m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 100000)
    (he : p=256*j+1) (ht : Odd t) (hc : t.Coprime m) (hd : p∣2^(b*t)+1)
    (table : (List.range 391).all ((fun b m j : ℕ => let p := 256*j+1; let v := j / j.gcd m; decide (j ≠ 0 → v%2 = 1 ∧ p-1 ∣ b*v*(2*m) ∧ (p ∣ 2^(b*v)+1 → p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)))) b m)=true) : p∈({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
  have hrow := List.all_eq_true.mp table j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rw [← he] at hrow
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨hv,hm,imp⟩ := hrow hj0
  exact imp (LowerDirectOrder.neg_one_at_odd_part hp hp2 ht ⟨(j/j.gcd m)/2, by omega⟩ hm hc hd)

private theorem kernel_mod {p u : ℕ} (hp : p.Prime) (hp2 : 2<p) (hd : p∣2^(128*u)+1) :
    ∃ j, p=256*j+1 := by
  have hd' : p ∣ (2^u)^(2^7)+1 := by simpa [← pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  exact ⟨j, by omega⟩

private theorem pool_outside_cases {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p < 100000)
    (hu : Odd u) (h7 : ¬7∣u) (h15 : ¬15∣u) (h9 : ¬9∣u) (h51 : ¬51∣u)
    (hd : p ∣ 2^(128*u)+1) : p ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
  obtain ⟨j,he⟩ := kernel_mod hp hp2 hd
  by_cases h3 : 3∣u
  · obtain ⟨w,rfl⟩ := h3
    have hwo : Odd w := by exact (Nat.odd_mul.mp hu).2
    have h3w : ¬3∣w := by omega
    have h5w : ¬5∣w := by omega
    have h7w : ¬7∣w := by omega
    have h17w : ¬17∣w := by omega
    have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3w).symm
    have hc5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5w).symm
    have hc7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7w).symm
    have hc17 := ((by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr h17w).symm
    have hc : w.Coprime (3570^9) := by
      apply Nat.Coprime.pow_right
      change w.Coprime (2*3*5*7*17)
      exact (((((Nat.coprime_two_right.mpr hwo).mul_right hc3).mul_right hc5).mul_right hc7).mul_right hc17)
    have hd384 : p ∣ 2^(384*w)+1 := by simpa only [← Nat.mul_assoc] using hd
    exact pool_by_rows hp hp2 hl he hwo hc hd384 rows3
  · have hc : u.Coprime (42^9) := by
      apply Nat.Coprime.pow_right
      change u.Coprime (2 * 3 * 7)
      exact ((Nat.coprime_two_right.mpr hu).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
        (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm)
    exact pool_by_rows hp hp2 hl he hu hc hd rows

set_option maxRecDepth 5000 in
private theorem subsets : ∀ R ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ).powerset,
    ((4/3*(7866/7862)) : ℚ)*((∏ z ∈ R, (fun z : ℕ => (z:ℚ)/(z-1)) z) * (fun z : ℕ => (z:ℚ)/(z-1)) 100000^(10-R.card) - 1) -
      (∑ z ∈ R.filter (fun z => z%3=2),(fun z : ℕ => ((4/3*(7866/7862)) : ℚ)/z - 2/(3*(z:ℚ)-2)) z) < 176/1000000 := by decide +kernel

private theorem anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : (fun z : ℕ => (z:ℚ)/(z-1)) y ≤ (fun z : ℕ => (z:ℚ)/(z-1)) x := by
  have xx : (2:ℚ) ≤ x := by exact_mod_cast hx
  have yy : (x:ℚ) ≤ y := by exact_mod_cast hxy
  apply (div_le_div_iff₀ (by linarith : 0 < (y:ℚ)-1) (by linarith : 0 < (x:ℚ)-1)).mpr
  nlinarith only [yy]

private theorem rate_witness {S : Finset ℕ} (hc : S.card ≤ 10)
    (hmin : ∀ z ∈ S, 2 ≤ z) (hcov : ∀ z ∈ S, z < 100000 → z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)) :
    ∃ B ⊆ S, (∀ z ∈ B, z%3=2) ∧
      ((4/3*(7866/7862)) : ℚ)*((∏ z ∈ S,(fun z : ℕ => (z:ℚ)/(z-1)) z)-1) - (∑ z ∈ B, (fun z : ℕ => ((4/3*(7866/7862)) : ℚ)/z - 2/(3*(z:ℚ)-2)) z) < 176/1000000 := by
  let R := S ∩ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ)
  let B := R.filter fun z => z%3=2
  have hRS : R ⊆ S := Finset.inter_subset_left
  have hRP : R ⊆ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := Finset.inter_subset_right
  have hBounds : ∀ z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ), 19000 ≤ z ∧ z ≤ 100000 := by decide
  have hraw := Erdos1052DirectEnvelope.product_majorant S R (fun z : ℕ => (z:ℚ)/(z-1)) (fun z : ℕ => (z:ℚ)/(z-1)) ((fun z : ℕ => (z:ℚ)/(z-1)) 100000) 10 hc
    ((Finset.card_le_card hRS).trans hc) (by norm_num) (by
      intro p hp
      have h : (2:ℚ) ≤ p := by exact_mod_cast hmin p hp
      exact div_nonneg (by linarith) (by linarith))
    (fun _ _ _ => le_rfl) (by
      intro z hz hzR
      apply anti (by decide : 2 ≤ 100000)
      by_contra! hlt
      exact hzR (Finset.mem_inter.mpr ⟨hz,hcov z hz hlt⟩))
    (fun z hz => anti ((by decide : 2≤19000).trans (hBounds z (hRP hz)).1) (hBounds z (hRP hz)).2)
  have htable := subsets R (Finset.mem_powerset.mpr hRP)
  refine ⟨B, (Finset.filter_subset _ _).trans hRS, fun z hz => (Finset.mem_filter.mp hz).2, ?_⟩
  have hcoef : 0 ≤ ((4/3*(7866/7862)) : ℚ) := by norm_num
  exact lt_of_le_of_lt (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hraw _) hcoef) _)
    htable

set_option maxHeartbeats 1000000 in
theorem forced_k7_cases {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hfat : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hdirect : ∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1)
    (he : padicValNat 2 n = 128*u) (ho : Odd u) : 7∣u ∨ 15∣u ∨ 9∣u ∨ 51∣u := by
  by_cases hu7 : 7∣u
  · exact Or.inl hu7
  by_cases hu15 : 15∣u
  · exact Or.inr (Or.inl hu15)
  by_cases hu9 : 9∣u
  · exact Or.inr (Or.inr (Or.inl hu9))
  by_cases hu51 : 51∣u
  · exact Or.inr (Or.inr (Or.inr hu51))
  exfalso
  have hcov : ∀ z ∈ S, z < 100000 → z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ) := by
    intro z hz hlt
    have hd := hdirect z hz (hlt.trans (by decide))
    rw [he] at hd
    exact pool_outside_cases ((hS z).mp hz).1 ((by decide : 2 < 128).trans_le (hadm z hz).1)
      hlt ho hu7 hu15 hu9 hu51 hd
  have hmin : ∀ z ∈ S, 19000 ≤ z := by
    have hb : ∀ z ∈ ({19457,36353,45569,51713,58369,70657,76289} : Finset ℕ), 19000 ≤ z := by decide
    intro z hz
    by_cases hl : z < 100000
    · exact hb z (hcov z hz hl)
    · exact (by decide : 19000 ≤ 100000).trans (Nat.le_of_not_lt hl)
  have h2s := LowerDirect.two_of_floor (fun z hz => (by decide : 13313 ≤ 19000).trans (hmin z hz)) hthick
  have h10 := Erdos1052HighCardinality.thick_card_ten hn hS hadm hfat h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  obtain ⟨B,hB,hbad,upper⟩ := rate_witness h10 (fun z hz => (by decide : 2 ≤ 19000).trans (hmin z hz)) hcov
  have lo := KernelRestriction.necessary (B:=B) (L:=7000) hn hS hadm hfat h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha h2s (Or.inr rfl) (fun z hz => (by decide : 7000 ≤ 19000).trans (hmin z hz)) hB hbad
  exact (not_lt_of_ge upper.le) ((LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end K7Direct

namespace LowerDirect

/-- The forbidden prime 769 rules out odd cofactors divisible by three at index six. -/
theorem six_not_three {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (eqn : padicValNat 2 n = 64*u) (odd : Odd u) : ¬ 3 ∣ u := by
  rintro ⟨v, hv⟩
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ odd)).2
  have hd : 769 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [eqn, hv, ← Nat.mul_assoc]
    exact seed_multiple ov (by decide : 769 ∣ 2 ^ (64*3) + 1)
  have hn769 := base_component hn h2 (by norm_num : Nat.Prime 769) (by decide) hd
  have h := small 769 (by norm_num) hn769 (by decide)
  omega

end LowerDirect

namespace DirectIndexResolution

def H1 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 10 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 16*u → Odd u →
      (65537 ∈ S ∧ ¬3∣u ∧ ¬7∣u) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 10 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 64*u → Odd u →
      (137089 ∉ S ∧ 274177 ∈ S ∧ ¬3∣u) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 10 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ u : ℕ, padicValNat 2 n = 128*u → Odd u →
      (7∣u ∨ 15∣u ∨ 9∣u ∨ 51∣u) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  intro four six seven r
  obtain ⟨A,hA⟩ := four r
  obtain ⟨B,hB⟩ := six r
  obtain ⟨C,hC⟩ := seven r
  refine ⟨max A (max B C), ?_⟩
  intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
    h223 h991 h1783 ha thick _ hr hrlt pure _ h512
  have hc := Erdos1052HighCardinality.thick_card_ten hn hS adm fat h3 h5 h7 h19
    h31 small h223 h991 h1783 ha
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  rcases LowerDirect.dyadic_cases h16 hmod h512 with
    ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩ | ⟨u,he,ho⟩
  · have fl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,(adm z hz).1,(adm z hz).2⟩) fat
    have h := LowerDirect.four_restrictions hn h2 (DirectEight.seed_repeats hn hS h2 h5 fl) small he ho
    exact (hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick hc hr hrlt pure u he ho h).trans (le_max_left _ _)
  · have h := DirectIndexSix.forced_274177 hn hS (fun z hz => (adm z hz).1) h19 ha pure he ho
    exact (hB n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick hc hr hrlt pure u he ho ⟨h.1, h.2, LowerDirect.six_not_three hn h2 small he ho⟩).trans ((le_max_left B C).trans (le_max_right _ _))
  · have h := K7Direct.forced_k7_cases hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha thick pure he ho
    exact (hC n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick hc hr hrlt pure u he ho h).trans ((le_max_right B C).trans (le_max_right _ _))
  · exact (LowerDirect.impossible_eight hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha thick hc he ho pure).elim

end DirectIndexResolution

/-
# The thick repeated-prime branch of Erdős 1052

This proves the exact registered implication from at most twenty repeated odd
primes to at most seven, under the stated fixed simple-prime core and fat-product
bound. It does not assert a solution of the original Erdős 1052 problem.

The proof formalizes the written certificate in desk notes #229823, #229827 and
#229841 by AlfredMelson, with Graham/Mersenne-path and coefficient-recursion
work credited there to sanchan (#24494, #204800, #204813, #204927). The path
extraction also adapts the merged SingleThreeCore proof; attribution is retained
at that component. The finite prime calculation uses elementary divisibility
filters and ordinary kernel-checked decisions. No native decision axiom is used.

The three rational budget cases are h=8 with 6841 in the repeated-prime set,
h=8 without 6841, and h>=9. Their combined path abundance is strictly below two,
contradicting the exact unitary-perfect abundance identity.
-/

-- Component: lean/SelectedPaths.lean
/-
The path extraction follows the checked SingleThreeCore proof by @ryansolves.
Here each supplier chooses only its least simple odd child, as in the
Graham path bound used in notes #24494 and #229823.
-/

namespace E1052ThickPaths

open scoped BigOperators

def LeastChild (P : Finset ℕ) (c q : ℕ) : Prop :=
  c ∣ q + 1 ∧ ∀ r ∈ P, r ∣ q + 1 → c ≤ r

def Terminal (P : Finset ℕ) (q : ℕ) : Prop :=
  ∀ r ∈ P, ¬ r ∣ q + 1

def pathAbundance (r : ℕ) (xs : List ℕ) : ℚ :=
  ((r::xs).map (fun q : ℕ => 1+1/(q:ℚ))).prod

theorem even_multiplier {c q : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : c ∣ q + 1) :
    ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ q + 1 = m*c := by
  obtain ⟨m,hm⟩ := hd
  have hqc : (q + 1) % 2 = 0 := by
    have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    omega
  rw [hm,Nat.mul_mod,Nat.odd_iff.mp (hc.odd_of_ne_two hc2),
    Nat.one_mul,Nat.mod_mod] at hqc
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  exact ⟨m, by omega, Nat.even_iff.mpr hqc, hm.trans (Nat.mul_comm _ _)⟩

theorem child_growth {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {c q : ℕ} (hc : c ∈ P) (hq : q ∈ P) (hd : c ∣ q + 1) :
    2*c ≤ q+1 := by
  obtain ⟨m,hm,_,he⟩ := even_multiplier (hP _ hc).1 (hP _ hc).2
    (hP _ hq).1 (hP _ hq).2 hd
  rw [he]
  exact Nat.mul_le_mul_right c hm

private theorem least_child_exists {P : Finset ℕ} {q : ℕ}
    (h : ¬ Terminal P q) : ∃ c ∈ P, LeastChild P c q := by
  classical
  have hne : (P.filter (fun c => c ∣ q + 1)).Nonempty := by
    unfold Terminal at h
    push Not at h
    obtain ⟨c,hc,hd⟩ := h
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩
  let c := (P.filter (fun c => c ∣ q+1)).min' hne
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact ⟨c,hc,hd,fun r hr hrd => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hr,hrd⟩)⟩

/-- Follow the unique selected-child suppliers upward inside a finite set. -/
private theorem extract_path {P T : Finset ℕ} (hTP : T ⊆ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (r : ℕ) (hr : r ∈ T) :
    ∃ xs : List ℕ, List.IsChain (LeastChild P) (r::xs) ∧ (r::xs).Nodup ∧
      (∀ v ∈ r::xs, v ∈ T ∧ r ≤ v) ∧
      (∀ v ∈ r::xs, ∀ q ∈ T, LeastChild P v q → q ∈ r::xs) := by
  classical
  by_cases hex : ∃ s ∈ T, LeastChild P r s
  · obtain ⟨s,hs,hedge⟩ := hex
    have hg := child_growth hP (hTP hr) (hTP hs) hedge.1
    have hr2 := (hP _ (hTP hr)).1.two_le
    have hrs : r < s := by omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique s hs
    refine ⟨s::xs,.cons_cons hedge hchain, List.nodup_cons.mpr
      ⟨fun h => (Nat.not_le_of_gt hrs) (hin r h).2,hnd⟩,?_ ,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hr,le_rfl⟩
      · exact ⟨(hin v hv).1,hrs.le.trans (hin v hv).2⟩
    · intro v hv q hq he
      rcases List.mem_cons.mp hv with heq | hv
      · subst v
        have hqs : q = s :=
          hUnique r (hTP hr) q (hTP hq) s (hTP hs) he.1 hedge.1
        simp [hqs]
      · exact List.mem_cons_of_mem _ (hsafe v hv q hq he)
  · refine ⟨[],.singleton _,by simp,?_ ,?_⟩
    · simpa using hr
    · intro v hv q hq he
      have eq : v = r := by simpa using hv
      exact (hex ⟨q,hq,eq ▸ he⟩).elim
termination_by T.sup id - r
decreasing_by
  have cap : s ≤ T.sup id := Finset.le_sup (f := id) hs
  omega

private theorem forest_aux {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r)
    (T : Finset ℕ) (hTP : T ⊆ P)
    (hClose : ∀ q ∈ T, ∀ c ∈ P, LeastChild P c q → c ∈ T) :
    ∃ R : Finset ℕ, R ⊆ T ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ T, (1+1/(q:ℚ))) ≤ ∏ r ∈ R, W r := by
  classical
  by_cases hT : T.Nonempty
  · let r := T.min' hT
    have hr : r ∈ T := T.min'_mem _
    have hterm : Terminal P r := by
      by_contra he
      obtain ⟨c,hc,hedge⟩ := least_child_exists he
      have hcT := hClose r hr c hc hedge
      have hmin := T.min'_le c hcT
      have hg := child_growth hP hc (hTP hr) hedge.1
      have hc2 := (hP c hc).1.two_le
      omega
    obtain ⟨xs,hchain,hnd,hin,hsafe⟩ := extract_path hTP hP hUnique r hr
    let path := (r::xs).toFinset
    let Q := T \ path
    have hsub : path ⊆ T := fun x hx => (hin x (List.mem_toFinset.mp hx)).1
    have hrem : Q ⊆ T := Finset.sdiff_subset
    have hQClose : ∀ q ∈ Q, ∀ c ∈ P, LeastChild P c q → c ∈ Q := by
      intro q hq c hc hd
      refine Finset.mem_sdiff.mpr ⟨hClose q (hrem hq) c hc hd, ?_⟩
      intro hpath
      exact (Finset.mem_sdiff.mp hq).2
        (List.mem_toFinset.mpr (hsafe c (List.mem_toFinset.mp hpath) q (hrem hq) hd))
    have hrpath : r ∈ path := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have hnr : r ∉ Q := fun he => (Finset.mem_sdiff.mp he).2 hrpath
    have hlt : Q.card < T.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hrem |>.mpr ⟨r,hr,hnr⟩)
    obtain ⟨R,hRQ,hRterm,hprod⟩ := forest_aux hP hUnique W hCap Q
      (hrem.trans hTP) hQClose
    refine ⟨insert r R,Finset.insert_subset hr (hRQ.trans hrem),?_ ,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | he
      · exact hterm
      · exact hRterm _ he
    · let f : ℕ → ℚ := fun q => 1+1/(q:ℚ)
      have hpw : path.prod f ≤ W r := by
        rw [show path.prod f = ((r::xs).map f).prod from List.prod_toFinset f hnd]
        simpa only [pathAbundance, f] using
          hCap r (hTP hr) hterm xs hchain (fun q hq => hTP (hin q hq).1)
      have hQ0 : 0 ≤ Q.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hp0 : 0 ≤ path.prod f := Finset.prod_nonneg (fun i _ => by
        change 0 ≤ 1+1/(i:ℚ)
        positivity)
      have hrR : r ∉ R := fun he => hnr (hRQ he)
      rw [Finset.prod_insert hrR, ← Finset.prod_sdiff hsub]
      change Q.prod f * path.prod f ≤ W r * R.prod W
      rw [mul_comm (W r)]
      exact mul_le_mul hprod hpw hp0 (hQ0.trans hprod)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    exact ⟨∅,by simp,by simp,by simp⟩
termination_by T.card
decreasing_by simpa only [Q,path,r,List.toFinset_cons] using hlt

/-- Bound the simple abundance by the product of caps at distinct terminals
of the selected-child paths. The path bound can depend on its terminal. -/
theorem forest_abundance_le {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (W : ℕ → ℚ)
    (hCap : ∀ r ∈ P, Terminal P r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ W r) :
    ∃ R : Finset ℕ, R ⊆ P ∧ (∀ r ∈ R, Terminal P r) ∧
      (∏ q ∈ P, (1+1/(q:ℚ))) ≤ ∏ r ∈ R,W r :=
  forest_aux hP hUnique W hCap P Finset.Subset.rfl (fun _ _ _ hc _ => hc)

/-- Exact rational step for the recursive path coefficients. -/
theorem coefficient_step {p q m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (he : q+1=m*p) {C : ℚ} (hC0 : 0 ≤ C) (hC2 : C ≤ 2) :
    (1+1/(p:ℚ))*(1+C/((q:ℚ)-1)) ≤ 1+(1+C/(m:ℚ))/((p:ℚ)-1) := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hm' : (2:ℚ) ≤ m := by exact_mod_cast hm
  have he' : (q:ℚ)+1=(m:ℚ)*p := by exact_mod_cast he
  rw [show ((q:ℚ)-1)=(m:ℚ)*p-2 by linarith]
  have hmp : 0 < (m:ℚ)*p-2 := by nlinarith only [hp',hm',mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hm')]
  have hp1 : 0 < (p:ℚ)-1 := by linarith
  have hgap : 0 ≤ (m:ℚ)*((m:ℚ)*p-2)+C*((m:ℚ)-2*p) := by
    by_cases h : (m:ℚ) ≤ 2*p
    · have hm2 : 0 ≤ ((m:ℚ)-2)*((m:ℚ)+2) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [mul_nonneg (by linarith : (0:ℚ)≤p) hm2,
        mul_nonneg (sub_nonneg.mpr hC2) (sub_nonneg.mpr h)]
    · exact add_nonneg (mul_nonneg (by linarith) hmp.le)
        (mul_nonneg hC0 (sub_nonneg.mpr (le_of_not_ge h)))
  have hmp' : 0 < (p:ℚ)*m-2 := by simpa only [mul_comm] using hmp
  field_simp [ne_of_gt hmp,ne_of_gt hmp',ne_of_gt hp1, show (m:ℚ) ≠ 0 by positivity,
    show (p:ℚ) ≠ 0 by positivity]
  nlinarith only [hgap]

theorem terminal_shift {P S : Finset ℕ} {q : ℕ}
    (hq : Odd q) (hTerminal : Terminal P q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ k u : ℕ, 1 ≤ k ∧ Odd u ∧ q+1=2^k*u ∧ u.primeFactors ⊆ S := by
  let k := (q+1).factorization 2
  let u := ordCompl[2] (q+1)
  have h2 : 2 ∣ q+1 := by
    obtain ⟨v,hv⟩ := hq
    exact ⟨v+1,by omega⟩
  have hk : 0 < k := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) h2
  have ho : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero _))
  refine ⟨k,u,hk,ho,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm,?_⟩
  intro r hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hd' := hd.trans (Nat.ordCompl_dvd (q+1) 2)
  exact (hCover r hp hr2 hd').resolve_left (fun hmem => hTerminal r hmem hd')

/-- The Graham cap follows directly from the doubling lower bound on each
upward edge. -/
theorem geometry_cap {r : ℕ} {xs : List ℕ} (hr : 2 ≤ r)
    (hpath : List.IsChain (fun c q : ℕ => 2*c≤q+1) (r::xs)) :
    pathAbundance r xs ≤ 1+2/((r:ℚ)-1) := by
  induction xs generalizing r with
  | nil =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    simp only [pathAbundance,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have hi : 1/(r:ℚ) ≤ 2/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ (by positivity) hr1).mpr
      linarith
    linarith
  | cons q ys ih =>
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : 0 < (r:ℚ)-1 := by linarith
    obtain ⟨hg,htail⟩ := List.isChain_cons_cons.mp hpath
    have hq2 : 2 ≤ q := by omega
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq2
    have hg' : 2*(r:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast hg
    have hq1 : 0 < (q:ℚ)-1 := by linarith
    have hh : 2/((q:ℚ)-1) ≤ 1/((r:ℚ)-1) := by
      apply (div_le_div_iff₀ hq1 hr1).mpr
      linarith
    change (1+1/(r:ℚ))*pathAbundance q ys ≤ _
    calc
      _ ≤ (1+1/(r:ℚ))*(1+2/((q:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (ih hq2 htail) (by positivity)
      _ ≤ (1+1/(r:ℚ))*(1+1/((r:ℚ)-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by
        field_simp [ne_of_gt hr1, show (r:ℚ) ≠ 0 by positivity]
        ring

/-- For a sufficiently large child, a multiplier below the cutoff must be
a power of two. The cover hypothesis includes both simple and core primes. -/
theorem selected_multiplier {P S : Finset ℕ} {p q : ℕ}
    (hP : ∀ z ∈ P, z.Prime ∧ z ≠ 2)
    (hFloor : ∀ z ∈ S, 2048 ≤ z)
    (hp : p ∈ P) (hq : q ∈ P) (hlarge : 2048 ≤ p)
    (hedge : LeastChild P p q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k) := by
  obtain ⟨m,hm,he,hmul⟩ := even_multiplier (hP _ hp).1 (hP _ hp).2
    (hP _ hq).1 (hP _ hq).2 hedge.1
  refine ⟨m,hm,hmul,?_⟩
  by_cases hmb : 2048 ≤ m
  · exact Or.inl hmb
  right
  let u := ordCompl[2] m
  have hm0 : m ≠ 0 := by omega
  have huodd : Odd u := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hm0)
  have hudvd : u ∣ m := Nat.ordCompl_dvd m 2
  have hu1 : u=1 := by
    by_contra hne
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime hne
    have hru : r ∣ u := Nat.minFac_dvd u
    have hr2 : r ≠ 2 := fun e => (Nat.not_even_iff_odd.mpr huodd)
      (even_iff_two_dvd.mpr (e ▸ hru))
    have hrm : r ∣ m := hru.trans hudvd
    have hrd : r ∣ q+1 := by rw [hmul]; exact dvd_mul_of_dvd_left hrm p
    have hr2048 : 2048≤r := by
      rcases hCover r hr hr2 hrd with hrP | hrS
      · exact hlarge.trans (hedge.2 r hrP hrd)
      · exact hFloor r hrS
    have hrle : r ≤ m := Nat.le_of_dvd (by omega) hrm
    omega
  let k := m.factorization 2
  have heq : m=2^k := by
    have hs := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    change m=2^k*u at hs
    simpa only [hu1,mul_one] using hs
  have hk1 : 1≤k := Nat.prime_two.factorization_pos_of_dvd hm0 (even_iff_two_dvd.mp he)
  have hk10 : k≤10 := by
    by_contra hh
    have hpow : (2:ℕ)^11≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←heq] at hpow
    exact hmb hpow
  exact ⟨k,Finset.mem_Icc.mpr ⟨hk1,hk10⟩,heq⟩

end E1052ThickPaths

-- Component: root/KernelBudget.lean
open scoped BigOperators

namespace E1052ThickBudget

theorem linear_product_bound (T : Finset ℕ) (f : ℕ → ℚ) :
    (∀ q ∈ T, 0 ≤ f q) → 1 + ∑ q ∈ T, f q ≤ ∏ q ∈ T, (1 + f q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    intro hf
    have hq0 := hf q (Finset.mem_insert_self q T)
    have hT := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hi := ih hT
    have hs : 0 ≤ ∑ r ∈ T, f r := Finset.sum_nonneg hT
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith [mul_nonneg hq0 hs]

theorem product_majorant (T : Finset ℕ) (f : ℕ → ℚ) :
    (∀ q ∈ T, 0 ≤ f q) → (∑ q ∈ T, f q) < 1 →
      (∏ q ∈ T, (1 + f q)) * (1 - ∑ q ∈ T, f q) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    intro hf hsum
    have hq0 := hf q (Finset.mem_insert_self q T)
    have hT := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    have hs : 0 ≤ ∑ r ∈ T, f r := Finset.sum_nonneg hT
    have hp : 0 ≤ ∏ r ∈ T, (1 + f r) :=
      Finset.prod_nonneg (fun r hr => by linarith [hT r hr])
    rw [Finset.sum_insert hq] at hsum
    have hi := ih hT (by linarith)
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    calc
      _ = (∏ r ∈ T, (1 + f r)) *
          ((1 + f q) * (1 - (f q + ∑ r ∈ T, f r))) := by ring
      _ ≤ (∏ r ∈ T, (1 + f r)) * (1 - ∑ r ∈ T, f r) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hq0 hs, sq_nonneg (f q)]
      _ ≤ 1 := hi

theorem fat_budget (S : Finset ℕ) (h : ℕ)
    (hfloor : ∀ q ∈ S, h + 3 ≤ q)
    (hfat : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - h))) ≤ 2101 / 2097) :
    (∀ q ∈ S, 2101 * h + 6299 ≤ 4 * q) ∧
    (∑ q ∈ S, 1 / (q : ℚ)) ≤ 4 / (2097 * ((h : ℚ) + 3)) := by
  classical
  have hden (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) - 2 - h := by
    have hh : (h : ℚ) + 3 ≤ q := by exact_mod_cast hfloor q hq
    linarith
  have hqpos (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) := by
    have := hden q hq
    have hh : (0 : ℚ) ≤ h := Nat.cast_nonneg h
    linarith
  let g : ℕ → ℚ := fun q => ((h : ℚ) + 3) / ((q : ℚ) - 2 - h)
  have hg (q : ℕ) (hq : q ∈ S) : 0 ≤ g q := by
    dsimp [g]
    exact div_nonneg (by positivity) (hden q hq).le
  have hfactor (q : ℕ) (hq : q ∈ S) :
      ((q : ℚ) + 1) / ((q : ℚ) - 2 - h) = 1 + g q := by
    dsimp [g]
    field_simp [(hden q hq).ne']
    ring
  have hprod : (∏ q ∈ S, (1 + g q)) ≤ (2101 : ℚ) / 2097 := by
    simpa only [Finset.prod_congr rfl hfactor] using hfat
  have hsum : (∑ q ∈ S, g q) ≤ (4 : ℚ) / 2097 := by
    have hh := linear_product_bound S g hg
    linarith
  constructor
  · intro q hq
    have hsingle : g q ≤ (4 : ℚ) / 2097 :=
      (Finset.single_le_sum hg hq).trans hsum
    have hz : (h : ℚ) + 3 ≤ (4 / 2097 : ℚ) * ((q : ℚ) - 2 - h) :=
      (div_le_iff₀ (hden q hq)).mp hsingle
    have hi : (2101 : ℚ) * h + 6299 ≤ 4 * q := by linarith
    exact_mod_cast hi
  · have hterm (q : ℕ) (hq : q ∈ S) : ((h : ℚ) + 3) * (1 / (q : ℚ)) ≤ g q := by
      dsimp [g]
      rw [mul_one_div]
      apply (div_le_div_iff₀ (hqpos q hq) (hden q hq)).mpr
      nlinarith [sq_nonneg (h : ℚ)]
    have hscaled : ((h : ℚ) + 3) * (∑ q ∈ S, 1 / (q : ℚ)) ≤ (4 : ℚ) / 2097 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans hsum
    have hh : 0 < (h : ℚ) + 3 := by positivity
    apply (le_div_iff₀ (show (0 : ℚ) < 2097 * ((h : ℚ) + 3) by positivity)).mpr
    nlinarith


theorem square_reciprocal_sum (S : Finset ℕ) (L : ℕ) (B : ℚ)
    (hL : 0 < L) (hfloor : ∀ q ∈ S, L ≤ q)
    (hsum : (∑ q ∈ S, 1 / (q : ℚ)) ≤ B) :
    (∑ q ∈ S, 1 / (q : ℚ)^2) ≤ B / L := by
  have hl : (0 : ℚ) < L := by exact_mod_cast hL
  have hterm (q : ℕ) (hq : q ∈ S) :
      1 / (q : ℚ)^2 ≤ (1 / (q : ℚ)) / L := by
    have hqL : (L : ℚ) ≤ q := by exact_mod_cast hfloor q hq
    have hq0 : (0 : ℚ) < q := lt_of_lt_of_le hl hqL
    rw [div_div, pow_two]
    apply (div_le_div_iff₀ (mul_pos hq0 hq0) (mul_pos hq0 hl)).mpr
    nlinarith
  calc
    _ ≤ ∑ q ∈ S, (1 / (q : ℚ)) / L := Finset.sum_le_sum hterm
    _ = (∑ q ∈ S, 1 / (q : ℚ)) / L := (Finset.sum_div _ _ _).symm
    _ ≤ B / L := div_le_div_of_nonneg_right hsum hl.le

theorem product_bound_of_sum (T : Finset ℕ) (f : ℕ → ℚ) (B : ℚ)
    (hf : ∀ q ∈ T, 0 ≤ f q) (hsum : (∑ q ∈ T, f q) ≤ B) (hB : B < 1) :
    (∏ q ∈ T, (1 + f q)) ≤ 1 / (1 - B) := by
  have hp := product_majorant T f hf (hsum.trans_lt hB)
  have hprod : 0 ≤ ∏ q ∈ T, (1 + f q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hf q hq])
  apply (le_div_iff₀ (sub_pos.mpr hB)).mpr
  exact (mul_le_mul_of_nonneg_left (by linarith : 1 - B ≤ 1 - ∑ q ∈ T, f q)
    hprod).trans hp

theorem nonsimple_abundance (S : Finset ℕ) (L : ℕ) (B : ℚ) (e : ℕ → ℕ)
    (hL : 0 < L) (hfloor : ∀ q ∈ S, L ≤ q) (he : ∀ q ∈ S, 2 ≤ e q)
    (hsum : (∑ q ∈ S, 1 / (q : ℚ)) ≤ B) (hB : B / L < 1) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ) ^ e q)) ≤ 1 / (1 - B / L) := by
  have hterm (q : ℕ) (hq : q ∈ S) : 1 / (q : ℚ) ^ e q ≤ 1 / (q : ℚ) ^ 2 := by
    have hn : 1 ≤ q := by have := hfloor q hq; omega
    have hh : (1 : ℚ) ≤ q := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hh (he q hq))
  apply product_bound_of_sum S (fun q => 1 / (q : ℚ) ^ e q) (B / L)
  · intro q hq
    positivity
  · exact (Finset.sum_le_sum hterm).trans (square_reciprocal_sum S L B hL hfloor hsum)
  · exact hB

end E1052ThickBudget

-- Component: root/UniformBudget.body
namespace E1052ThickBudget

theorem uniform_eight (S : Finset ℕ)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (h8 : 8 ≤ S.card) :
    (∀ z ∈ S, 5777 ≤ z) ∧ (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067 := by
  obtain ⟨hmin, hsum⟩ := fat_budget S S.card hfloor hfat
  constructor
  · intro z hz
    have hl := hmin z hz
    omega
  · apply hsum.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hq : (8 : ℚ) ≤ S.card := by exact_mod_cast h8
    linarith only [hq]

theorem uniform_nine (S : Finset ℕ)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card))) ≤ 2101 / 2097)
    (h9 : 9 ≤ S.card) :
    (∀ z ∈ S, 6302 ≤ z) ∧ (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 25164 := by
  obtain ⟨hmin, hsum⟩ := fat_budget S S.card hfloor hfat
  constructor
  · intro z hz
    have hl := hmin z hz
    omega
  · apply hsum.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hq : (9 : ℚ) ≤ S.card := by exact_mod_cast h9
    linarith only [hq]

end E1052ThickBudget

-- Component: root/SimpleStructure.lean
namespace E1052ThickSetup

theorem consumed_unavailable {P : Finset ℕ}
    (hKnown : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q)
    {p : ℕ} (hp : p ∈ P) (hp1899 : 1899 ≤ p) :
    ∀ r ∈ ({3, 5, 7, 31, 223} : Finset ℕ), ¬ r ∣ p + 1 := by
  intro r hr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have he := hUnique 3 (hKnown (by decide)) p hp 5 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 5 (hKnown (by decide)) p hp 19 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 7 (hKnown (by decide)) p hp 223 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 31 (hKnown (by decide)) p hp 991 (hKnown (by decide)) hd (by decide)
    omega
  · have he := hUnique 223 (hKnown (by decide)) p hp 1783 (hKnown (by decide)) hd (by decide)
    omega

theorem simple_mod_three {P : Finset ℕ}
    (hPrime : ∀ p ∈ P, p.Prime)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q)
    {p : ℕ} (hp : p ∈ P) (hp3 : p ≠ 3) (hp5 : p ≠ 5) : p % 3 = 1 := by
  have hnot0 : p % 3 ≠ 0 := by
    intro hz
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hPrime p hp)).mp hd
    exact hp3 he.symm
  have hnot2 : p % 3 ≠ 2 := by
    intro ht
    have hd : 3 ∣ p + 1 := by omega
    exact hp5 (hUnique 3 h3 p hp 5 h5 hd (by decide))
  have hmod := Nat.mod_lt p (by decide : 0 < 3)
  omega

theorem known_simple {n : ℕ} {P S : Finset ℕ}
    (hMem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) :
    ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
  have hi (p : ℕ) (hprime : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hsmall : p < 5777) :
      p ∈ P := by
    apply (hMem p).mpr
    exact ⟨hprime, hp2, hpn, fun hs => (not_le_of_gt hsmall) (hFloor p hs)⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hi 3 (by norm_num) (by decide) h3 (by decide)
  · exact hi 5 (by norm_num) (by decide) h5 (by decide)
  · exact hi 7 (by norm_num) (by decide) h7 (by decide)
  · exact hi 19 (by norm_num) (by decide) h19 (by decide)
  · exact hi 31 (by norm_num) (by decide) h31 (by decide)
  · exact hi 223 (by norm_num) (by decide) h223 (by decide)
  · exact hi 991 (by norm_num) (by decide) h991 (by decide)
  · exact hi 1783 (by norm_num) (by decide) h1783 (by decide)

theorem physical_gap {n : ℕ} {P S : Finset ℕ}
    (hMem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S)
    (hSmall : ∀ p, p.Prime → p ∣ n → p < 1899 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783) :
    ∀ p ∈ P, p < 1899 → p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
  intro p hp hlt
  obtain ⟨hprime, hp2, hpn, _⟩ := (hMem p).mp hp
  have hs := (hSmall p hprime hpn hlt).resolve_left hp2
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hs

end E1052ThickSetup

-- Component: lean/DyadicFiber.lean
namespace E1052ThickFibers

open scoped BigOperators

private theorem geometric_sum_le {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x^i) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem dyadic_stride_sum {K : Finset ℕ} {start step : ℕ} (hs : 0 < step)
    (hK : ∀ k ∈ K, ∃ j, k = start + step*j) :
    (∑ k ∈ K, (1:ℚ)/2^k) ≤ (1/2^start)/(1-1/2^step) := by
  let N := K.sup id + 1
  let L := (Finset.range N).image (fun i => start+step*i)
  have hsub : K ⊆ L := by
    intro k hk
    obtain ⟨j,hj⟩ := hK k hk
    have hle : j ≤ k := by
      rw [hj]
      calc
        j = 1*j := (one_mul _).symm
        _ ≤ step*j := Nat.mul_le_mul_right _ hs
        _ ≤ start+step*j := Nat.le_add_left _ _
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hle.trans (Finset.le_sup (f := id) hk))),hj.symm⟩
  have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      start+step*a = start+step*b → a=b := by
    intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  let x : ℚ := 1/2^step
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have hp : (2:ℚ)^1 ≤ 2^step := pow_le_pow_right₀ (by norm_num) hs
    apply (div_lt_iff₀ (by positivity)).mpr
    norm_num at hp ⊢
    linarith
  calc
    _ ≤ ∑ k ∈ L, (1:ℚ)/2^k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1/2^start) * ∑ i ∈ Finset.range N, x^i := by
      rw [show L = _ from rfl, Finset.sum_image hinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [x,pow_add,pow_mul,div_mul_eq_div_mul_one_div]
    _ ≤ (1/2^start) * (1/(1-x)) :=
      mul_le_mul_of_nonneg_left (geometric_sum_le hx0 hx1 N) (by positivity)
    _ = _ := by simp only [x,div_eq_mul_inv,one_mul]

/-- Uniform finite geometric tail, including exponent sets with gaps. -/
theorem dyadic_tail {K : Finset ℕ} (m : ℕ) :
    (∑ k ∈ K.filter (fun k => m<k), (1:ℚ)/2^k) ≤ 1/2^m := by
  have h := dyadic_stride_sum (K := K.filter (fun k => m<k)) (start := m+1)
    (step := 1) (by decide) (by
      intro k hk
      have hgt := (Finset.mem_filter.mp hk).2
      exact ⟨k-(m+1),by omega⟩)
  convert h using 1
  rw [pow_succ]
  norm_num

private theorem pow_two_mod_three (j : ℕ) : (2:ℕ)^(2*j) % 3 = 1 := by
  have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  simpa only [pow_mul,one_pow,Nat.ModEq,show 1%3=1 by decide] using h.pow j

private theorem pow_two_odd_mod_three (j : ℕ) : (2:ℕ)^(2*j+1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_two_mod_three]

/-- All exponents in one odd-part terminal fiber lie in one parity, so
its sum of the geometric path coefficients is at most 4/3. -/
theorem dyadic_fiber {K : Finset ℕ} {u : ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ (2^k*u)%3=2) :
    (∑ k ∈ K, (2:ℚ)/2^k) ≤ 4/3 := by
  have hs : (∑ k ∈ K, (2:ℚ)/2^k) = 2 * ∑ k ∈ K, (1:ℚ)/2^k := by
    rw [Finset.mul_sum]
    simp only [←mul_div_assoc,mul_one]
  rw [hs]
  have hmod : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases hmod with hu | hu | hu
  · have he : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by
      have h := (hK k hk).2
      rw [Nat.mul_mod,hu,mul_zero] at h ; contradiction
    rw [he]
    norm_num
  · have h := dyadic_stride_sum (K := K) (start := 1) (step := 2) (by decide) (by
      intro k hk
      rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
      · have hp := (hK k hk).2
        rw [show k=2*j by omega,Nat.mul_mod,pow_two_mod_three,hu] at hp ; contradiction
      · exact ⟨j,by omega⟩)
    norm_num at h ⊢
    linarith
  · have h := dyadic_stride_sum (K := K) (start := 2) (step := 2) (by decide) (by
      intro k hk
      have hk1 := (hK k hk).1
      rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
      · exact ⟨j-1,by omega⟩
      · have hp := (hK k hk).2
        rw [show k=2*j+1 by omega,Nat.mul_mod,pow_two_odd_mod_three,hu] at hp ; contradiction)
    norm_num at h ⊢
    linarith

end E1052ThickFibers

-- Component: lean/CompositeKernels.lean
namespace E1052ThickFibers

open scoped BigOperators

private def prepend (S : Finset ℕ) (T : Finset (List ℕ)) : Finset (List ℕ) :=
  (S ×ˢ T).image fun z => z.1::z.2

private theorem mem_prepend {S : Finset ℕ} {T : Finset (List ℕ)}
    {z : ℕ} {xs : List ℕ} (hz : z ∈ S) (hx : xs ∈ T) :
    z::xs ∈ prepend S T :=
  Finset.mem_image.mpr ⟨(z,xs),Finset.mem_product.mpr ⟨hz,hx⟩,rfl⟩

private def boundedWords (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] (prepend S (boundedWords S n))

private theorem mem_boundedWords {S : Finset ℕ} {xs : List ℕ} {n : ℕ}
    (hlen : xs.length ≤ n) (hs : ∀ z ∈ xs,z ∈ S) :
    xs ∈ boundedWords S n := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [he,boundedWords]
  | succ n ih =>
    cases xs with
    | nil => simp [boundedWords]
    | cons z zs =>
      exact Finset.mem_insert_of_mem (mem_prepend (hs z (by simp))
        (ih (by simpa using hlen) (fun r hr => hs r (by simp [hr]))))

private def wordReciprocal : List ℕ → ℚ
  | [] => 1
  | z::zs => (1/(z:ℚ)) * wordReciprocal zs

private theorem wordReciprocal_nonneg (xs : List ℕ) : 0 ≤ wordReciprocal xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons z zs ih =>
    exact mul_nonneg (by positivity) ih

private theorem wordReciprocal_eq (xs : List ℕ) :
    wordReciprocal xs = 1/(xs.prod:ℚ) := by
  induction xs with
  | nil => simp [wordReciprocal]
  | cons z zs ih => simp [wordReciprocal,ih,List.prod_cons,Nat.cast_mul,one_div,mul_comm]

private theorem sum_prepend (S : Finset ℕ) (T : Finset (List ℕ)) :
    ∑ xs ∈ prepend S T, wordReciprocal xs =
      (∑ z ∈ S, 1/(z:ℚ)) * ∑ xs ∈ T, wordReciprocal xs := by
  unfold prepend
  rw [Finset.sum_image (fun a _ b _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
    Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [wordReciprocal,Finset.mul_sum]

private theorem sum_boundedWords (S : Finset ℕ) {B : ℚ}
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1) (n : ℕ) :
    (∑ xs ∈ boundedWords S n, wordReciprocal xs) ≤ 1/(1-B) := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hB
  have hden : 0 < 1-B := sub_pos.mpr hB1
  induction n with
  | zero =>
    simp only [boundedWords,Finset.sum_singleton,wordReciprocal]
    exact (le_div_iff₀ hden).mpr (by linarith)
  | succ n ih =>
    have hnil : [] ∉ prepend S (boundedWords S n) := by
      intro h
      obtain ⟨⟨z,zs⟩,_,he⟩ := Finset.mem_image.mp h
      cases he
    rw [boundedWords,Finset.sum_insert hnil,sum_prepend,wordReciprocal]
    have hcoeff := mul_le_mul hB ih
      (Finset.sum_nonneg (fun x _ => wordReciprocal_nonneg x)) hB0
    have hgeom : 1+B*(1/(1-B)) = 1/(1-B) := by
      apply (eq_div_iff (ne_of_gt hden)).mpr
      rw [add_mul,mul_assoc,div_mul_cancel₀ _ (ne_of_gt hden)]
      ring
    rw [← hgeom]
    linarith only [hcoeff]

/-- Majorize smooth composite reciprocal weights by ordered prime words
of length at least two. Each original integer has its canonical factor list. -/
theorem sum_smooth_composites_le {S U : Finset ℕ} {B : ℚ}
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1)
    (hU : ∀ u ∈ U, 1<u ∧ ¬u.Prime ∧ u.primeFactors ⊆ S) :
    (∑ u ∈ U, 1/(u:ℚ)) ≤ B^2/(1-B) := by
  let N := U.sup (fun u => u.primeFactorsList.length)
  let T := prepend S (prepend S (boundedWords S N))
  have hfactors : ∀ u ∈ U, u.primeFactorsList ∈ T := by
    intro u hu
    obtain ⟨hu1,hun,hsub⟩ := hU u hu
    have hpos : u ≠ 0 := by omega
    have hprod := Nat.prod_primeFactorsList hpos
    have hlen : u.primeFactorsList.length ≤ N :=
      Finset.le_sup (f := fun v : ℕ => v.primeFactorsList.length) hu
    have hmem : ∀ z ∈ u.primeFactorsList,z ∈ S := by
      intro z hz
      obtain ⟨hzp,hzd⟩ := (Nat.mem_primeFactorsList hpos).mp hz
      exact hsub (Nat.mem_primeFactors.mpr ⟨hzp,hzd,hpos⟩)
    cases hlist : u.primeFactorsList with
    | nil => simp [hlist] at hprod; omega
    | cons z zs =>
      cases zs with
      | nil =>
        have hz := Nat.prime_of_mem_primeFactorsList (show z ∈ u.primeFactorsList by simp [hlist])
        simp [hlist] at hprod
        exact (hun (hprod ▸ hz)).elim
      | cons w ws =>
        rw [hlist] at hlen hmem
        exact mem_prepend (hmem z (by simp))
          (mem_prepend (hmem w (by simp))
            (mem_boundedWords (by simpa using (show ws.length ≤ N by simp at hlen; omega))
              (fun r hr => hmem r (by simp [hr]))))
  have hinj : Set.InjOn Nat.primeFactorsList U := by
    intro u hu v hv he
    have hu0 : u ≠ 0 := by have hh := (hU u hu).1; omega
    have hv0 : v ≠ 0 := by have hh := (hU v hv).1; omega
    simpa only [Nat.prod_primeFactorsList hu0,Nat.prod_primeFactorsList hv0]
      using congrArg List.prod he
  have hsub : U.image Nat.primeFactorsList ⊆ T := by
    intro xs hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    exact hfactors u hu
  let A : ℚ := ∑ z ∈ S, 1/(z:ℚ)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _ = ∑ xs ∈ U.image Nat.primeFactorsList, wordReciprocal xs := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro u hu
      have hu0 : u ≠ 0 := by have hh := (hU u hu).1; omega
      rw [wordReciprocal_eq,Nat.prod_primeFactorsList hu0]
    _ ≤ ∑ xs ∈ T, wordReciprocal xs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => wordReciprocal_nonneg x)
    _ = A^2 * ∑ xs ∈ boundedWords S N, wordReciprocal xs := by
      rw [show T = _ from rfl,sum_prepend,sum_prepend]
      change A*(A*_) = _
      rw [pow_two,mul_assoc]
    _ ≤ B^2 * (1/(1-B)) := mul_le_mul (pow_le_pow_left₀ hA0 hB _)
      (sum_boundedWords S hB hB1 _) (Finset.sum_nonneg (fun x _ => wordReciprocal_nonneg x))
      (sq_nonneg _)
    _ = _ := by rw [mul_one_div]

end E1052ThickFibers

-- Component: lean/TerminalAggregation.lean
namespace E1052ThickFibers

open scoped BigOperators

private theorem scaled_path_increment {L q u e : ℕ} {a : ℚ}
    (hL : 2 ≤ L) (hU : L ≤ u) (he : 1 ≤ e)
    (hrep : q+1=2^e*u) (ha : 0 ≤ a) :
    a/((q:ℚ)-1) ≤ ((L:ℚ)/((L:ℚ)-1)) * (a/2^e/(u:ℚ)) := by
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hU' : (L:ℚ) ≤ u := by exact_mod_cast hU
  have hm : (2:ℚ) ≤ 2^e := by
    simpa using (pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) he)
  have hrep' : (q:ℚ)+1=(2:ℚ)^e*u := by exact_mod_cast hrep
  have hqu : 2*(L:ℚ) ≤ (q:ℚ)+1 := by
    rw [hrep']
    exact mul_le_mul hm hU' (by linarith) (by positivity)
  have hq1 : 0 < (q:ℚ)-1 := by linarith
  have hQ : 1/((q:ℚ)-1) ≤ (L:ℚ)/(((L:ℚ)-1)*((2:ℚ)^e*(u:ℚ))) := by
    apply (div_le_div_iff₀ hq1 (by
      apply mul_pos (by linarith)
      exact mul_pos (by positivity) (by linarith))).mpr
    rw [← hrep',one_mul]
    nlinarith only [hqu]
  have hl := mul_le_mul_of_nonneg_left hQ ha
  rw [mul_one_div,← mul_div_assoc] at hl
  rw [div_div,div_mul_div_comm,mul_comm (L:ℚ) a]
  exact hl

/-- Transfer weighted terminal increments to bounds on the exponent sums
at each fixed odd part. The exponent is injective inside each fiber. -/
theorem sum_terminal_fibers_le {T U : Finset ℕ} {u e : ℕ → ℕ}
    {a C : ℕ → ℚ} {L : ℕ} (hL : 2≤L)
    (hU : ∀ z ∈ U, L≤z)
    (hmap : ∀ q ∈ T, u q ∈ U)
    (hrep : ∀ q ∈ T, 1≤e q ∧ q+1=2^(e q)*u q)
    (ha : ∀ q ∈ T, 0≤a q)
    (hcap : ∀ z ∈ U, (∑ k ∈ (T.filter (fun q => u q=z)).image e,
      a (2^k*z-1)/2^k) ≤ C z) :
    (∑ q ∈ T, a q/((q:ℚ)-1)) ≤
      ((L:ℚ)/((L:ℚ)-1)) * ∑ z ∈ U, C z/(z:ℚ) := by
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hf0 : 0 ≤ (L:ℚ)/((L:ℚ)-1) :=
    div_nonneg (by positivity) (by linarith)
  calc
    _ ≤ ∑ q ∈ T, ((L:ℚ)/((L:ℚ)-1)) * (a q/2^(e q)/(u q:ℚ)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact scaled_path_increment hL (hU _ (hmap q hq)) (hrep q hq).1 (hrep q hq).2 (ha q hq)
    _ = ((L:ℚ)/((L:ℚ)-1)) * ∑ q ∈ T, a q/2^(e q)/(u q:ℚ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hf0
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_le_sum
      intro z hz
      let F := T.filter (fun q => u q=z)
      have hz0 : 0 ≤ (z:ℚ) := by positivity
      have hinj : Set.InjOn e F := by
        intro q hq r hr he
        obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
        obtain ⟨hrT,hrz⟩ := Finset.mem_filter.mp hr
        have h1 := (hrep q hqT).2
        have h2 := (hrep r hrT).2
        rw [he,hqz] at h1
        rw [hrz] at h2
        omega
      calc
        _ = (∑ q ∈ F,a q/2^(e q))/(z:ℚ) := by
          rw [div_eq_mul_inv,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q hq
          rw [(Finset.mem_filter.mp hq).2,← div_eq_mul_inv]
        _ = (∑ k ∈ F.image e,a (2^k*z-1)/2^k)/(z:ℚ) := by
          rw [Finset.sum_image hinj]
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
          have h1 := (hrep q hqT).2
          rw [hqz] at h1
          rw [show 2^(e q)*z-1=q by omega]
        _ ≤ _ := div_le_div_of_nonneg_right (hcap z hz) hz0

/-- Sum the universal parity coefficient over all terminals whose odd part
is composite and supported on the repeated-prime set. -/
theorem sum_composite_terminal_increments {S T : Finset ℕ} {u e : ℕ → ℕ}
    {B : ℚ} {L : ℕ} (hL : 2≤L)
    (hFloor : ∀ z ∈ S, L≤z)
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B<1)
    (hrep : ∀ q ∈ T, 1≤e q ∧ q+1=2^(e q)*u q)
    (hcomp : ∀ q ∈ T, 1<u q ∧ ¬(u q).Prime ∧ (u q).primeFactors ⊆ S)
    (hmod : ∀ q ∈ T, q%3=1) :
    (∑ q ∈ T,2/((q:ℚ)-1)) ≤
      ((L:ℚ)/((L:ℚ)-1)) * (4/3) * (B^2/(1-B)) := by
  let U := T.image u
  have hU : ∀ z∈U, 1<z ∧ ¬z.Prime ∧ z.primeFactors ⊆ S := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact hcomp q hq
  have hUf : ∀ z ∈ U, L≤z := by
    intro z hz
    obtain ⟨hz1,_,hsub⟩ := hU z hz
    have hp := Nat.minFac_prime (show z ≠ 1 by omega)
    have hd := Nat.minFac_dvd z
    exact (hFloor _ (hsub (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))).trans
      (Nat.le_of_dvd (by omega) hd)
  have hbound := sum_terminal_fibers_le (T := T) (U := U) (u := u) (e := e)
    (a := fun _ => 2) (C := fun _ => 4/3) hL hUf
    (fun _ hq => Finset.mem_image_of_mem _ hq) hrep (by norm_num)
    (by
      intro z _
      apply dyadic_fiber (u := z)
      intro k hk
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
      refine ⟨(hrep q hqT).1,?_⟩
      rw [← hqz,← (hrep q hqT).2]
      have h := hmod q hqT
      omega)
  have hL' : (2:ℚ) ≤ L := by exact_mod_cast hL
  have hn : 0 ≤ (L:ℚ)/((L:ℚ)-1)*(4/3) :=
    mul_nonneg (div_nonneg (by positivity) (by linarith)) (by norm_num)
  apply hbound.trans
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [one_mul,div_eq_mul_inv] using sum_smooth_composites_le hB hB1 hU) hn

end E1052ThickFibers

-- Component: lean/ForestMajorant.lean
namespace E1052ThickPaths

open scoped BigOperators

/-- Express the smooth terminal shift using the actual valuation and odd part. -/
theorem terminal_shift_canonical {P S : Finset ℕ} {q : ℕ}
    (hq : Odd q) (hTerminal : Terminal P q)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S) :
    let k := (q+1).factorization 2
    let u := ordCompl[2] (q+1)
    1 ≤ k ∧ Odd u ∧ q+1=2^k*u ∧ u.primeFactors ⊆ S := by
  obtain ⟨k,u,hk,hu,he,hS⟩ := terminal_shift hq hTerminal hCover
  have hn : ¬ 2 ∣ u := fun hd =>
    (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have hval : (q+1).factorization 2 = k := by
    rw [he,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hu.pos.ne',
      Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
  have hoddPart : ordCompl[2] (q+1) = u := by
    rw [he,Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hn]
  dsimp only
  rw [hoddPart,hval]
  exact ⟨hk,hu,he,hS⟩

/-- Combine separate product and additive path bounds on the two terminal
classes. The individual path estimates may depend on the terminal. -/
theorem forest_majorant {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hUnique : ∀ r ∈ P, ∀ u ∈ P, ∀ v ∈ P, r ∣ u+1 → r ∣ v+1 → u=v)
    (M : ℕ → Prop) (b f : ℕ → ℚ) (F D : ℚ)
    (hM : ∀ r ∈ P, Terminal P r → M r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ b r)
    (hN : ∀ r ∈ P, Terminal P r → ¬ M r → ∀ xs : List ℕ,
      List.IsChain (LeastChild P) (r::xs) →
      (∀ q ∈ r::xs, q ∈ P) → pathAbundance r xs ≤ 1+f r)
    (hf : ∀ r ∈ P, Terminal P r → ¬ M r → 0 ≤ f r)
    (hF : ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ M r) →
      (∏ r ∈ T, b r) ≤ F)
    (hDsum : ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ ¬ M r) →
      (∑ r ∈ T, f r) ≤ D) (hD : D < 1) :
    (∏ p ∈ P, (1+1/(p:ℚ))) * (1-D) ≤ F := by
  classical
  let W : ℕ → ℚ := fun r => if M r then b r else 1+f r
  have hW (r : ℕ) (hr : r ∈ P) (hT : Terminal P r) (xs : List ℕ)
      (hc : List.IsChain (LeastChild P) (r::xs))
      (hmem : ∀ q ∈ r::xs, q ∈ P) : pathAbundance r xs ≤ W r := by
    by_cases hm : M r
    · simpa only [W,if_pos hm] using hM r hr hT hm xs hc hmem
    · simpa only [W,if_neg hm] using hN r hr hT hm xs hc hmem
  obtain ⟨R,hRP,hRT,hprod⟩ := forest_abundance_le hP hUnique W hW
  let B := R.filter M
  let U := R.filter (fun r => ¬ M r)
  have hB (r : ℕ) (hr : r ∈ B) : r ∈ P ∧ Terminal P r ∧ M r :=
    ⟨hRP (Finset.mem_filter.mp hr).1,
      hRT r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hU (r : ℕ) (hr : r ∈ U) : r ∈ P ∧ Terminal P r ∧ ¬ M r :=
    ⟨hRP (Finset.mem_filter.mp hr).1,
      hRT r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  have hsplit : B ∪ U = R := by
    ext r
    simp only [B,U,Finset.mem_union,Finset.mem_filter]
    by_cases hm : M r <;> simp [hm]
  have hdisj : Disjoint B U := Finset.disjoint_left.mpr
    (fun r hrB hrU => (hU r hrU).2.2 (hB r hrB).2.2)
  have hcapB := hF B (fun r hr => (hB r hr).1) (fun r hr => (hB r hr).2)
  have hsumU := hDsum U (fun r hr => (hU r hr).1) (fun r hr => (hU r hr).2)
  have hfU (r : ℕ) (hr : r ∈ U) : 0 ≤ f r :=
    hf r (hU r hr).1 (hU r hr).2.1 (hU r hr).2.2
  have hDpos : 0 < 1-D := sub_pos.mpr hD
  have hcapU : (∏ r ∈ U, (1+f r)) * (1-D) ≤ 1 :=
    (le_div_iff₀ hDpos).mp (E1052ThickBudget.product_bound_of_sum U f D hfU hsumU hD)
  have hU0 : 0 ≤ (∏ r ∈ U, (1+f r)) * (1-D) :=
    mul_nonneg (Finset.prod_nonneg (fun r hr => by linarith [hfU r hr])) hDpos.le
  have hF0 : 0 ≤ F := by
    have hF1 : 1 ≤ F := by simpa using hF ∅ (by simp) (by simp)
    linarith
  have heB : (∏ r ∈ B, W r) = ∏ r ∈ B, b r :=
    Finset.prod_congr rfl (fun r hr => if_pos (hB r hr).2.2)
  have heU : (∏ r ∈ U, W r) = ∏ r ∈ U, (1+f r) :=
    Finset.prod_congr rfl (fun r hr => if_neg (hU r hr).2.2)
  calc
    _ ≤ (∏ r ∈ R, W r) * (1-D) := mul_le_mul_of_nonneg_right hprod hDpos.le
    _ = (∏ r ∈ B, b r) * ((∏ r ∈ U, (1+f r)) * (1-D)) := by
      rw [← hsplit,Finset.prod_union hdisj,heB,heU,mul_assoc]
    _ ≤ F * 1 := mul_le_mul hcapB hcapU hU0 hF0
    _ = F := mul_one F

end E1052ThickPaths

-- Component: lean/FiberNumeric.lean
namespace E1052ThickFiber

def wheel : ℕ := 48229106993824266975435944947725406426199731516939250986996447922255767197349850559452203374174281563698996504744426103883488064404478106877586314293629083449975694966806780884275095317554398981857907250587132310097345265242146609295955720665574546704991752701361409373809950756590840504911787169480510354977531497217907626657355297927296292039422340473122761970961357884979313261441460308082079115378179289665636751828141176632958356289763280097251173581280836191587437986010607395847678166582549830224962756720132789747211995452074928988144898357813113046425284455494124492635836903141510637763397395311985277018875214737432836508584301942909243771530703872528033772625260453087101086116437066004186480822399887696501015519596667431969366562975646050861089785878247749485660889716503106927286402109201165527735851567633812998824726128192445


def scale : ℕ := 4194304

def allowed (q : ℕ) : Bool :=
  q%3 == 1 && (q+1)%5 != 0 && (q+1)%7 != 0 && (q+1)%31 != 0 &&
  (q+1)%223 != 0 && q.gcd wheel == 1

def ceilingQuotient (n d : ℕ) : ℕ := (n+d-1)/d

def maxLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (maxLevels f n) (f (n+1))

def sumLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumLevels f n + f (n+1)

def cap : ℕ → ℕ → ℕ
  | 0, _ => 2*scale
  | d+1, p =>
    if 2^54 < p then 2*scale else
    scale + max (2*scale/512) (maxLevels (fun k =>
      let q := 2^k*p-1
      if allowed q then ceilingQuotient (cap d q) (2^k) else 0) 8)

def primeWeight (z : ℕ) : ℕ :=
  2*scale/1024 + sumLevels (fun k =>
    let q := 2^k*z-1
    if allowed q then ceilingQuotient (cap 5 q) (2^k) else 0) 10

def linearComparison (w z a d : ℕ) : Bool :=
  w*10000000000 ≤ scale*(10000000*a+d*z)

def localBounds (z : ℕ) : Bool :=
  let w := primeWeight z
  (z != 6841 || w ≤ 4778129) &&
  (z != 10321 || w ≤ 4634946) &&
  (z != 35311 || w ≤ 4678976) &&
  (z != 212851 || w ≤ 4802900) &&
  (z < 36724 || z == 212851 || linearComparison w z 1059 2000) &&
  (z == 6841 || z == 10321 || z == 35311 || z == 212851 || linearComparison w z 1098 1500) &&
  (z < 6302 || z == 6841 || linearComparison w z 1123 1800)

end E1052ThickFiber

-- Component: lean/FiberCore.body
namespace E1052ThickFiber

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem wheel_dvd_factorial : wheel ∣ (2000:ℕ).factorial := by decide

theorem allowed_of_good {q : ℕ} (hp : q.Prime) (hq : 2000 < q)
    (h3 : q%3=1) (h5 : ¬5∣q+1) (h7 : ¬7∣q+1) (h31 : ¬31∣q+1)
    (h223 : ¬223∣q+1) : allowed q = true := by
  have hc : q.Coprime wheel := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr hq) (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨h3,fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩,fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h223 (Nat.dvd_of_mod_eq_zero h)⟩,hc⟩

theorem allowed_mod_three {q : ℕ} (h : allowed q = true) : q % 3 = 1 := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.1.1.1.1.1


theorem maxLevels_le {f : ℕ → ℕ} {n m : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ m) :
    maxLevels f n ≤ m := by
  induction n with
  | zero => simp [maxLevels]
  | succ n ih =>
    exact max_le (ih (fun k hk hu => h k hk (by omega))) (h _ (by omega) le_rfl)

theorem le_maxLevels {f : ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : f k ≤ maxLevels f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem ceilingQuotient_le {n d t : ℕ} (hd : 0 < d) (h : n ≤ d*t) : ceilingQuotient n d ≤ t :=
  (ceilDiv_le_iff_le_mul hd).mpr h

theorem le_mul_ceilingQuotient {n d : ℕ} (hd : 0 < d) : n ≤ d*ceilingQuotient n d :=
  (ceilDiv_le_iff_le_mul hd).mp (le_refl (ceilingQuotient n d))

theorem cap_bounds (depth p : ℕ) : scale ≤ cap depth p ∧ cap depth p ≤ 2*scale := by
  induction depth generalizing p with
  | zero => simp only [cap]; omega
  | succ depth ih =>
    rw [cap]
    split
    · omega
    · constructor
      · omega
      · have hb : 2*scale/512 ≤ scale := by decide
        have hc : ∀ k, 1 ≤ k → k ≤ 8 →
            (if allowed (2^k*p-1) then ceilingQuotient (cap depth (2^k*p-1)) (2^k) else 0) ≤ scale := by
          intro k hk _
          split
          · apply ceilingQuotient_le (by positivity)
            exact (ih _).2.trans (Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk))
          · omega
        exact (Nat.add_le_add_left (max_le hb (maxLevels_le hc)) _).trans (by omega)

end E1052ThickFiber

-- Component: lean/FiberPath.body
namespace E1052ThickFiber

def FiberEdge (p q : ℕ) : Prop :=
  allowed q = true ∧ ∃ m : ℕ, 2 ≤ m ∧ q+1 = m*p ∧
    (512 ≤ m ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ m = 2^k)

theorem edge_of_selected_info {p q : ℕ} (hq : allowed q=true)
    (h : ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k)) : FiberEdge p q := by
  obtain ⟨m,hm,he,hmul⟩ := h
  refine ⟨hq,m,hm,he,?_⟩
  rcases hmul with large | ⟨k,hk,rfl⟩
  · exact Or.inl (by omega)
  · by_cases h8 : k≤8
    · exact Or.inr ⟨k,(Finset.mem_Icc.mp hk).1,h8,rfl⟩
    · exact Or.inl (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 9≤k))

theorem coefficient_paid {d p q m : ℕ} (hm : 2 ≤ m) (hrel : q+1=m*p)
    (hcase : 512 ≤ m ∨ ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ m=2^k) (hq : allowed q = true) :
    m*scale + cap d q ≤ m*cap (d+1) p := by
  have h2 := (cap_bounds d q).2
  rw [cap]
  split
  · have h' : cap d q ≤ m*scale := h2.trans (Nat.mul_le_mul_right scale hm)
    rw [show 2*scale = scale+scale by omega,Nat.mul_add]
    omega
  · rw [Nat.mul_add]
    apply Nat.add_le_add_left
    rcases hcase with hlarge | ⟨k,hk,hk8,rfl⟩
    · apply le_trans _ (Nat.mul_le_mul_left m (le_max_left _ _))
      have hmul := Nat.mul_le_mul_right (2*scale/512) hlarge
      exact le_trans h2 (le_trans (by decide : 2*scale ≤ 512*(2*scale/512)) hmul)
    · have hval : 2^k*p-1=q := by omega
      have hmax := @le_maxLevels (fun j =>
        if allowed (2^j*p-1) then ceilingQuotient (cap d (2^j*p-1)) (2^j) else 0) k 8 hk hk8
      simp only [hval,hq,if_true] at hmax
      exact (le_mul_ceilingQuotient (by positivity : 0 < 2^k)).trans
        (Nat.mul_le_mul_left _ (hmax.trans (le_max_right _ _)))

theorem cap_path {r : ℕ} {xs : List ℕ} (depth : ℕ) (hr : 2 ≤ r)
    (hedges : List.IsChain FiberEdge (r::xs)) :
    E1052ThickPaths.pathAbundance r xs ≤
      1+((cap depth r:ℕ):ℚ)/(scale:ℚ)/((r:ℚ)-1) := by
  have hgeo : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) := by
    apply hedges.imp
    intro p q e
    obtain ⟨m,hm,he,_⟩ := e.2
    exact he ▸ Nat.mul_le_mul_right p hm
  have fallback := E1052ThickPaths.geometry_cap hr hgeo
  have hs : 0 < (scale:ℚ) := by decide
  have hrq : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hrn : 0 < (r:ℚ)-1 := by linarith
  induction depth generalizing r xs with
  | zero =>
    norm_num [cap,scale]
    exact fallback
  | succ d ih =>
    cases xs with
    | nil =>
      have hc : (scale:ℚ) ≤ cap (d+1) r := by exact_mod_cast (cap_bounds (d+1) r).1
      simp only [E1052ThickPaths.pathAbundance,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
      apply add_le_add_right
      have hA : 1 ≤ ((cap (d+1) r:ℕ):ℚ)/scale := (one_le_div hs).mpr hc
      apply le_trans _ (div_le_div_of_nonneg_right hA hrn.le)
      exact one_div_le_one_div_of_le hrn (by linarith)
    | cons q ys =>
      have he := (List.isChain_cons_cons.mp hedges).1
      have tail := (List.isChain_cons_cons.mp hedges).2
      obtain ⟨m,hm,hrel,hcase⟩ := he.2
      have hq : 2 ≤ q := by nlinarith
      have ti := ih hq tail
      have htailgeo := (List.isChain_cons_cons.mp hgeo).2
      have hq1 : 0 < (q:ℚ)-1 := by
        have hh : (2:ℚ) ≤ q := by exact_mod_cast hq
        linarith
      specialize ti htailgeo (E1052ThickPaths.geometry_cap hq htailgeo) (by exact_mod_cast hq) hq1
      have hc : ((cap d q:ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr (by exact_mod_cast (cap_bounds d q).2)
      have st := E1052ThickPaths.coefficient_step hr hm hrel (by positivity)
        hc
      have paid := coefficient_paid (d:=d) hm hrel hcase he.1
      have hp' : (m:ℚ)*scale + cap d q ≤ (m:ℚ)*cap (d+1) r := by exact_mod_cast paid
      have hm' : 0 < (m:ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hx : 1+((cap d q:ℕ):ℚ)/scale/m ≤ ((cap (d+1) r:ℕ):ℚ)/scale := by
        field_simp [ne_of_gt hs,ne_of_gt hm']
        nlinarith only [hp']
      dsimp only [E1052ThickPaths.pathAbundance] at ti ⊢
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_mul_of_nonneg_left ti (by positivity)).trans
        (st.trans (add_le_add_right (div_le_div_of_nonneg_right hx hrn.le) _))

end E1052ThickFiber

-- Component: lean/FiberSum.body
namespace E1052ThickFiber

open scoped BigOperators

theorem sumLevels_icc (f : ℕ → ℕ) (n : ℕ) :
    sumLevels f n = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [sumLevels]
  | succ n ih => rw [sumLevels,ih,Finset.sum_Icc_succ_top (by omega)]

theorem coefficient_sum {z : ℕ} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ allowed (2^k*z-1)=true) :
    (∑ k ∈ K, ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k) ≤
      (primeWeight z:ℚ)/scale := by
  classical
  let f := fun k : ℕ =>
    if allowed (2^k*z-1) then ceilingQuotient (cap 5 (2^k*z-1)) (2^k) else 0
  let w := fun k : ℕ => ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k
  change (∑ k ∈ K, w k) ≤ ((2*scale/1024 + sumLevels f 10:ℕ):ℚ)/scale
  have hs : 0 < (scale:ℚ) := by decide
  have ht : (∑ k ∈ K.filter (fun k => 10<k),w k) ≤ (2:ℚ)/2^10 := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => 10<k), 2*(1/(2:ℚ)^k) := by
        apply Finset.sum_le_sum
        intro k _
        have hc : ((cap 5 (2^k*z-1):ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr
          (by exact_mod_cast (cap_bounds 5 (2^k*z-1)).2)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2:ℚ)^k)
      _ = 2 * ∑ k ∈ K.filter (fun k => 10<k), 1/(2:ℚ)^k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(1/2^10) :=
        mul_le_mul_of_nonneg_left (E1052ThickFibers.dyadic_tail (K:=K) 10) (by norm_num : 0≤(2:ℚ))
      _ = 2/2^10 := by norm_num
  have hm : (K.filter fun k => ¬10<k) ⊆ Finset.Icc 1 10 := by
    intro k hk
    obtain ⟨h'k,hnot⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_Icc.mpr ⟨(hK k h'k).1,by omega⟩
  have hhead : (∑ k ∈ K.filter (fun k => ¬10<k),w k) ≤ (sumLevels f 10 : ℕ)/ (scale:ℚ) := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => ¬10<k),(f k:ℚ)/scale := by
        apply Finset.sum_le_sum
        intro k hk
        have ha := (hK k (Finset.mem_filter.mp hk).1).2
        simp only [w,f,ha,if_true]
        rw [div_right_comm]
        apply div_le_div_of_nonneg_right _ hs.le
        apply (div_le_iff₀ (by positivity)).mpr
        have hx : ((cap 5 (2^k*z-1):ℕ):ℚ) ≤ (2:ℚ)^k*(ceilingQuotient (cap 5 (2^k*z-1)) (2^k):ℚ) := by
          exact_mod_cast @le_mul_ceilingQuotient (cap 5 (2^k*z-1)) (2^k) (by positivity)
        exact hx.trans_eq (mul_comm _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 10,(f k:ℚ)/scale :=
        Finset.sum_le_sum_of_subset_of_nonneg hm fun k _ _ => by positivity
      _ = (sumLevels f 10 : ℕ)/(scale:ℚ) := by
        rw [sumLevels_icc, Nat.cast_sum]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 10<k) w]
  apply (add_le_add ht hhead).trans
  rw [Nat.cast_add,add_div]
  norm_num [scale]

end E1052ThickFiber

-- Component: lean/FiberTriple.body
namespace E1052ThickFiber

theorem ceilingQuotient_mono {a b d : ℕ} (h : a ≤ b) :
    ceilingQuotient a d ≤ ceilingQuotient b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem sumLevels_le {f g : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) : sumLevels f n ≤ sumLevels g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add (ih fun k hk hku => h k hk (by omega)) (h _ (by omega) le_rfl)

theorem shift_mod (z k : ℕ) (hz : 0 < z) :
    (2^k*z-1)%3 = (2^k*(z%3)+2)%3 := by
  have hp : 0 < 2^k*z := by positivity
  have he : 2^k*z-1+3 = 2^k*z+2 := by omega
  calc
    _ = (2^k*z+2)%3 := by omega
    _ = _ := by simp [Nat.add_mod,Nat.mul_mod]

theorem cap_no_double {p d : ℕ} (hp : p ≤ 2^54) (h2 : allowed (2*p-1) = false)
    (h4 : allowed (4*p-1) = false) : cap (d+1) p ≤ scale+(scale/4) := by
  rw [cap,if_neg (by omega)]
  apply Nat.add_le_add_left
  apply max_le (by decide)
  apply maxLevels_le
  intro k hk _
  by_cases h1 : k=1
  · subst k
    simp [h2]
  by_cases hk2 : k=2
  · subst k
    simp [show (2:ℕ)^2=4 by decide,h4]
  dsimp only
  split
  · apply ceilingQuotient_le (by positivity)
    have hge : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3≤k)
    exact (cap_bounds _ _).2.trans ((by decide : 2*scale ≤ 8*(scale/4)).trans (Nat.mul_le_mul_right _ hge))
  · omega

def residueTerm (r first k : ℕ) : ℕ :=
  if (2^k*r+2)%3=1 then
    if k=1 then first else ceilingQuotient (2*scale) (2^k)
  else 0

theorem weight_template {z r first : ℕ}
    (hz : 0 < z) (hr : z%3=r)
    (h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ first) :
    primeWeight z ≤ 2*scale/1024 + sumLevels (residueTerm r first) 10 := by
  apply Nat.add_le_add_left
  apply sumLevels_le
  intro k hk hku
  unfold residueTerm
  split
  · split
    · rename_i e
      subst k
      simpa using h1
    · dsimp only
      split
      · exact ceilingQuotient_mono (cap_bounds _ _).2
      · omega
  · rename_i e
    have hx : allowed (2^k*z-1)=false := by
      cases hh : allowed (2^k*z-1) with
      | false => rfl
      | true =>
        have hm := allowed_mod_three hh
        rw [shift_mod z k hz,hr] at hm
        exact (e hm).elim
    simp [hx]

theorem triple_from_large {z : ℕ} (hzlo : 5777 ≤ z) (hzhi : z ≤ 2000000)
    (hw : scale < primeWeight z) :
    z%3=1 ∧ allowed (2*z-1)=true ∧ allowed (4*z-3)=true := by
  have hz : 0 < z := by omega
  have hbase : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ scale := by
    split
    · exact ceilingQuotient_le (by decide) (cap_bounds _ _).2
    · omega
  have hrem : z%3=1 := by
    have hr := Nat.mod_lt z (by decide : 0 < 3)
    by_contra hh
    rcases (show z%3=0 ∨ z%3=2 by omega) with h | h
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
  have hfirst : allowed (2*z-1)=true := by
    cases h : allowed (2*z-1) with
    | true => rfl
    | false =>
      have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 0 := by simp [h]
      exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim
  refine ⟨hrem,hfirst,?_⟩
  cases hd : allowed (4*z-3) with
  | true => rfl
  | false =>
    let p:=2*z-1
    have hp : p≤2^54 := by dsimp [p]; omega
    have he : 2*p-1 = 4*z-3 := by dsimp [p]; omega
    have hforbid : allowed (4*p-1)=false := by
      cases h : allowed (4*p-1) with
      | false => rfl
      | true =>
        have hbad := allowed_mod_three h
        dsimp [p] at hbad
        omega
    have hb := cap_no_double (d:=4) hp (he ▸ hd) hforbid
    have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 5*scale/8 := by
      rw [if_pos hfirst]
      exact ceilingQuotient_le (by decide) (hb.trans (by decide))
    exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim

end E1052ThickFiber

-- Component: lean/FiberRangeDefinitions.body
namespace E1052ThickFiber

def gateSlot (x : ℕ) : Bool :=
  !allowed (12*x+1) || !allowed (24*x+1) || (6*x+1).gcd wheel != 1 || localBounds (6*x+1)

def rangeCheck (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && rangeCheck f start n

end E1052ThickFiber

-- Component: lean/FiberRangeGate.body
namespace E1052ThickFiber

theorem localBounds_of_small {z : ℕ} (h : primeWeight z ≤ scale) : localBounds z = true := by
  have lin (a d : ℕ) (ha : 1000≤a) : linearComparison (primeWeight z) z a d = true := by
    apply decide_eq_true
    unfold scale at *
    omega
  have h1 : primeWeight z ≤ 4778129 := h.trans (by decide)
  have h2 : primeWeight z ≤ 4634946 := h.trans (by decide)
  have h3 : primeWeight z ≤ 4678976 := h.trans (by decide)
  have h4 : primeWeight z ≤ 4802900 := h.trans (by decide)
  simp [localBounds,h1,h2,h3,h4,lin 1059 2000 (by decide),lin 1098 1500 (by decide),
    lin 1123 1800 (by decide)]

theorem linearComparison_rat {w z a d : ℕ} (h : linearComparison w z a d = true) :
    (w:ℚ)/scale ≤ (a:ℚ)/1000 + ((d:ℚ)/10000000000)*z := by
  have hn : w*10000000000 ≤ scale*(10000000*a+d*z) := of_decide_eq_true h
  have hh : (w:ℚ)*10000000000 ≤ scale*(10000000*(a:ℚ)+d*z) := by exact_mod_cast hn
  norm_num [scale] at hh ⊢
  linarith only [hh]

end E1052ThickFiber

-- Component: lean/FiberRangeSound.body
namespace E1052ThickFiber

theorem rangeCheck_pointwise {f : ℕ → Bool} {start len : ℕ}
    (h : rangeCheck f start len = true) :
    ∀ x, start ≤ x → x < start + len → f x = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [rangeCheck, Bool.and_eq_true] at h
    intro x hlo hhi
    by_cases he : x=start+len
    · simpa only [he] using h.1
    · exact ih h.2 x hlo (by omega)

theorem adjacent_ranges {f : ℕ → Bool} {a b c : ℕ}
    (h₁ : ∀ x, a ≤ x → x < b → f x=true)
    (h₂ : ∀ x, b ≤ x → x < c → f x=true) :
    ∀ x, a ≤ x → x < c → f x=true := by
  intro x hlo hhi
  by_cases h : x<b
  · exact h₁ x hlo h
  · exact h₂ x (by omega) hhi

theorem localBounds_by_ranges {z : ℕ} (hp : z.Prime) (hlo : 5777 ≤ z)
    (hhi : z ≤ 2000000)
    (hrange : ∀ x, 962 ≤ x → x < 333334 → gateSlot x=true) : localBounds z=true := by
  by_cases small : primeWeight z ≤ scale
  · exact localBounds_of_small small
  obtain ⟨hz3,hd1,hd2⟩ := triple_from_large hlo hhi (by omega)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨x,hx⟩ : ∃ x, z=6*x+1 := ⟨z/6,by omega⟩
  have hc : z.Coprime wheel := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr (by omega : 2000 < z)) (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))
  have hcoprime : z.gcd wheel = 1 := hc
  have he₁ : 12*x+1 = 2*z-1 := by omega
  have he₂ : 24*x+1 = 4*z-3 := by omega
  have h := hrange x (by omega) (by omega)
  simpa only [gateSlot, he₁, he₂, ← hx, hd1, hd2, Bool.not_true, hcoprime,
    bne_self_eq_false, Bool.false_or] using h

end E1052ThickFiber

-- Component: lean/FiberRangeChecks.body, indexed-page packaging
-- Same 332372 numerical rows as AlfredMelson's original 325 certificates.
-- Each branch checks at most 1024 rows; only their assembly is changed.
namespace E1052ThickFiber

set_option maxRecDepth 25000 in
set_option maxHeartbeats 35000000 in
theorem indexed_slot_pages : ∀ i : Fin 325,
    rangeCheck gateSlot (962+1024*i.val)
      (min 1024 (333334-(962+1024*i.val))) = true := by
  intro i
  fin_cases i <;> decide +kernel

theorem all_slot_ranges : ∀ x, 962 ≤ x → x < 333334 → gateSlot x=true := by
  intro x lo hi
  let j : Fin 325 := ⟨(x-962)/1024,by omega⟩
  apply rangeCheck_pointwise (indexed_slot_pages j) x
  · dsimp [j]
    omega
  · dsimp [j]
    omega

end E1052ThickFiber

-- Component: lean/FiberRangeWeights.body
namespace E1052ThickFiber
theorem weight_at_prime {z : ℕ} (hp : z.Prime) (hlo : 5777≤z) (hhi : z≤2000000) :
    localBounds z=true :=
  localBounds_by_ranges hp hlo hhi all_slot_ranges

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_6841 : primeWeight 6841 ≤ 4778129 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_10321 : primeWeight 10321 ≤ 4634946 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_35311 : primeWeight 35311 ≤ 4678976 := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1200000 in
theorem weight_212851 : primeWeight 212851 ≤ 4802900 := by decide

theorem weight_reserved {z : ℕ} (hp : z.Prime) (hlo : 36724≤z) (hhi : z≤2000000) (hn0 : z≠212851) :
    (primeWeight z:ℚ)/scale ≤ 1059/1000 + (2000/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.1.1.2
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hnot : ¬z<36724 := by omega
  have comp : linearComparison (primeWeight z) z 1059 2000 = true := by tauto
  exact linearComparison_rat comp

theorem weight_unreserved {z : ℕ} (hp : z.Prime) (hlo : 5777≤z) (hhi : z≤2000000) (hn0 : z≠6841) (hn1 : z≠10321) (hn2 : z≠35311) (hn3 : z≠212851) :
    (primeWeight z:ℚ)/scale ≤ 1098/1000 + (1500/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.1.2
  simp only [Bool.or_eq_true,beq_iff_eq] at hc
  have comp : linearComparison (primeWeight z) z 1098 1500 = true := by tauto
  exact linearComparison_rat comp

theorem weight_many {z : ℕ} (hp : z.Prime) (hlo : 6302≤z) (hhi : z≤2000000) (hn0 : z≠6841) :
    (primeWeight z:ℚ)/scale ≤ 1123/1000 + (1800/10^10:ℚ)*z := by
  have h := weight_at_prime hp (by omega) hhi
  simp only [localBounds,Bool.and_eq_true] at h
  have hc := h.2
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hnot : ¬z<6302 := by omega
  have comp : linearComparison (primeWeight z) z 1123 1800 = true := by tauto
  exact linearComparison_rat comp

end E1052ThickFiber

-- Component: lean/NonMersenne.lean
namespace E1052ThickNonMersenne

open scoped BigOperators
open E1052ThickPaths E1052ThickFiber

def oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)

def exponent (q : ℕ) : ℕ := (q+1).factorization 2

def coefficient (q : ℕ) : ℚ :=
  if (oddPart q).Prime ∧ oddPart q ≤ 2000000 then (cap 5 q : ℚ)/scale else 2

def increment (q : ℕ) : ℚ := coefficient q/((q:ℚ)-1)

def weight (z : ℕ) : ℚ := if z ≤ 2000000 then (primeWeight z:ℚ)/scale else 4/3

private theorem coefficient_nonneg (q : ℕ) : 0 ≤ coefficient q := by
  unfold coefficient
  split <;> positivity

theorem increment_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ increment q := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (coefficient_nonneg q) (by linarith)

private theorem allowed_large {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    {q : ℕ} (hq : q ∈ P) (hlarge : 2000 < q) : allowed q = true := by
  have hn := E1052ThickSetup.consumed_unavailable hKnown hUnique hq (by omega)
  have hmod := E1052ThickSetup.simple_mod_three (fun q hq => (hP q hq).1)
    (hKnown (by decide : 3 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    (hKnown (by decide : 5 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    hUnique hq (by omega) (by omega)
  exact allowed_of_good (hP q hq).1 hlarge hmod
    (hn 5 (by decide)) (hn 7 (by decide)) (hn 31 (by decide)) (hn 223 (by decide))

private theorem terminal_data {P S : Finset ℕ} {q L : ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, L ≤ z)
    (hq : q ∈ P) (hT : Terminal P q) (hN : oddPart q ≠ 1) :
    (1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q) ∧
      (1 < oddPart q ∧ (oddPart q).primeFactors ⊆ S) ∧ 2*L ≤ q+1 := by
  obtain ⟨hk,ho,he,hsub⟩ :=
    terminal_shift_canonical ((hP q hq).1.odd_of_ne_two (hP q hq).2) hT hCover
  change 1 ≤ exponent q at hk
  change Odd (oddPart q) at ho
  change q+1=2^(exponent q)*oddPart q at he
  change (oddPart q).primeFactors ⊆ S at hsub
  have hu0 := ho.pos
  have hu1 : 1 < oddPart q := by omega
  have hp := Nat.minFac_prime hN
  have hd := Nat.minFac_dvd (oddPart q)
  have huf := (hFloor _ (hsub (Nat.mem_primeFactors.mpr ⟨hp,hd,hu0.ne'⟩))).trans
    (Nat.le_of_dvd hu0 hd)
  refine ⟨⟨hk,he⟩,⟨hu1,hsub⟩,?_⟩
  rw [he]
  exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk) huf

private theorem path_edges {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, 2048 ≤ z) {r : ℕ} {xs : List ℕ}
    (hr : 2048 ≤ r) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) : List.IsChain FiberEdge (r::xs) := by
  induction xs generalizing r with
  | nil => exact .singleton _
  | cons q ys ih =>
    obtain ⟨he,hT⟩ := List.isChain_cons_cons.mp hC
    have hrP := hmem r (by simp)
    have hqP := hmem q (by simp)
    have hg := child_growth hP hrP hqP he.1
    have ha := allowed_large hP hKnown hUnique hqP (by omega)
    refine .cons_cons (edge_of_selected_info ha
      (selected_multiplier hP hFloor hrP hqP hr he (hCover q hqP))) ?_
    exact ih (by omega) hT (fun p hp => hmem p (List.mem_cons_of_mem _ hp))

theorem path_le {P S : Finset ℕ} {L : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 5777 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (r : ℕ) (hr : r ∈ P) (hT : Terminal P r) (hN : oddPart r ≠ 1)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) :
    pathAbundance r xs ≤ 1+increment r := by
  have hr2 := (hP r hr).1.two_le
  by_cases hfit : (oddPart r).Prime ∧ oddPart r ≤ 2000000
  · have hbig := (terminal_data hP (hCover r hr) hFloor hr hT hN).2.2
    have he := path_edges hP hKnown hUnique hCover
      (fun z hz => (by omega : 2048 ≤ L).trans (hFloor z hz))
      (by omega : 2048 ≤ r) hC hmem
    simpa only [increment,coefficient,if_pos hfit] using cap_path 5 hr2 he
  · have hx : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) :=
      hC.imp_of_mem_imp fun p q hp hq he => child_growth hP (hmem p hp) (hmem q hq) he.1
    simpa only [increment,coefficient,if_neg hfit] using geometry_cap hr2 hx

private theorem prime_increment_sum {S T : Finset ℕ} {L : ℕ}
    (hL : 2 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hmap : ∀ q ∈ T, oddPart q ∈ S)
    (hrep : ∀ q ∈ T, 1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q)
    (hpr : ∀ q ∈ T, (oddPart q).Prime)
    (hallow : ∀ q ∈ T, allowed q = true) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1))*∑ z ∈ S,weight z/(z:ℚ) := by
  refine E1052ThickFibers.sum_terminal_fibers_le (u := oddPart) (e := exponent)
    (a := coefficient) (C := weight) hL hFloor hmap hrep
    (fun q _ => coefficient_nonneg q) ?_
  intro z _
  let K := (T.filter fun q => oddPart q=z).image exponent
  have hK (k : ℕ) (hk : k ∈ K) :
      ∃ q ∈ T, k=exponent q ∧ oddPart q=z ∧ 1≤k ∧ 2^k*z-1=q := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
    refine ⟨q,hqT,rfl,hqz,(hrep q hqT).1,?_⟩
    have he := (hrep q hqT).2
    rw [hqz] at he
    omega
  change (∑ k ∈ K, coefficient (2^k*z-1)/2^k) ≤ weight z
  by_cases hsmall : z ≤ 2000000
  · rw [weight,if_pos hsmall]
    calc
      _ = ∑ k ∈ K, (cap 5 (2^k*z-1):ℚ)/scale/(2:ℚ)^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,hq,_,hqz,_,he⟩ := hK k hk
        have hfit : (oddPart q).Prime ∧ oddPart q ≤ 2000000 :=
          ⟨hpr q hq,by rw [hqz]; exact hsmall⟩
        rw [he,coefficient,if_pos hfit]
      _ ≤ _ := coefficient_sum fun k hk => by
        obtain ⟨q,hq,_,_,hk1,he⟩ := hK k hk
        exact ⟨hk1,he.symm ▸ hallow q hq⟩
  · rw [weight,if_neg hsmall]
    calc
      _ = ∑ k ∈ K, (2:ℚ)/2^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,_,_,hqz,_,he⟩ := hK k hk
        rw [he,coefficient,if_neg (fun h => hsmall (by simpa only [hqz] using h.2))]
      _ ≤ _ := E1052ThickFibers.dyadic_fiber (u := z) fun k hk => by
        obtain ⟨q,hq,heq,hqz,hk1,_⟩ := hK k hk
        have hm := allowed_mod_three (hallow q hq)
        refine ⟨hk1,?_⟩
        rw [heq,← hqz,← (hrep q hq).2]
        omega

theorem terminal_sum_le {P S T : Finset ℕ} {L : ℕ} {B : ℚ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 5777 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B < 1)
    (hTP : T ⊆ P) (hT : ∀ q ∈ T, Terminal P q ∧ oddPart q ≠ 1) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1)) *
      ((∑ z ∈ S,weight z/(z:ℚ))+(4/3)*(B^2/(1-B))) := by
  classical
  have hinfo (q : ℕ) (hq : q ∈ T) :=
    terminal_data hP (hCover q (hTP hq)) hFloor (hTP hq) (hT q hq).1 (hT q hq).2
  have hallow (q : ℕ) (hq : q ∈ T) : allowed q = true := by
    have hg := (hinfo q hq).2.2
    exact allowed_large hP hKnown hUnique (hTP hq) (by omega)
  let Tp := T.filter fun q => (oddPart q).Prime
  let Tc := T.filter fun q => ¬(oddPart q).Prime
  have hTp (q : ℕ) (hq : q ∈ Tp) : q ∈ T ∧ (oddPart q).Prime := Finset.mem_filter.mp hq
  have hTc (q : ℕ) (hq : q ∈ Tc) : q ∈ T ∧ ¬(oddPart q).Prime := Finset.mem_filter.mp hq
  have hL2 : 2 ≤ L := by omega
  have hp := prime_increment_sum (T := Tp) hL2 hFloor
    (fun q hq => (hinfo q (hTp q hq).1).2.1.2
      (Nat.mem_primeFactors.mpr ⟨(hTp q hq).2,dvd_refl _,(hTp q hq).2.ne_zero⟩))
    (fun q hq => (hinfo q (hTp q hq).1).1)
    (fun q hq => (hTp q hq).2) (fun q hq => hallow q (hTp q hq).1)
  have hc := E1052ThickFibers.sum_composite_terminal_increments (T := Tc)
    (u := oddPart) (e := exponent) hL2 hFloor hB hB1
    (fun q hq => (hinfo q (hTc q hq).1).1)
    (fun q hq => ⟨(hinfo q (hTc q hq).1).2.1.1,(hTc q hq).2,(hinfo q (hTc q hq).1).2.1.2⟩)
    (fun q hq => allowed_mod_three (hallow q (hTc q hq).1))
  have hcEq : (∑ q ∈ Tc, increment q) = ∑ q ∈ Tc,2/((q:ℚ)-1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [increment,coefficient,if_neg (fun h => (hTc q hq).2 h.1)]
  calc
    _ = (∑ q ∈ Tp,increment q)+(∑ q ∈ Tc,increment q) :=
      (Finset.sum_filter_add_sum_filter_not T (fun q => (oddPart q).Prime) increment).symm
    _ ≤ ((L:ℚ)/((L:ℚ)-1))*(∑ z ∈ S,weight z/(z:ℚ)) +
        ((L:ℚ)/((L:ℚ)-1))*(4/3)*(B^2/(1-B)) :=
      add_le_add hp (hcEq.trans_le hc)
    _ = _ := by rw [mul_add,mul_assoc]

end E1052ThickNonMersenne

-- Component: SmallSupport.lean
namespace E1052ThickMersenne

def known : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783}

def consumed : Finset ℕ := {3, 5, 7, 31, 223}

def support : Finset ℕ := insert 7927 (insert 8191 (insert 16381 known))

private theorem known_subset_support : known ⊆ support := by
  intro p hp
  simp [support, hp]

private theorem closed_check {u : ℕ} (hu : u = 1 ∨ u ∈ support) :
    u ∉ consumed → ∀ k : Fin 15, let q := 2 ^ k.val * u - 1
      1899 ≤ q → q < 24159 → q.Prime → q ∈ support := by
  intro hUsed k
  simp only [support, known, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try norm_num [consumed] at hUsed
  all_goals
    fin_cases k <;> norm_num [support, known]

theorem small_support (P S : Finset ℕ) (L : ℕ)
    (hL : L ≤ 12080)
    (hPrime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ p ∈ S, L ≤ p)
    (hGap : ∀ p ∈ P, p < 1899 → p ∈ known)
    (hSource : ∀ p ∈ P, ∀ r, r.Prime → r ∣ p + 1 → r = 2 ∨ r ∈ P ∨ r ∈ S)
    (hSquare : ∀ p ∈ P, ∀ r ∈ P, ¬r ^ 2 ∣ p + 1)
    (hConsumed : ∀ p ∈ P, 1899 ≤ p → ∀ r ∈ consumed, ¬r ∣ p + 1) :
    ∀ p ∈ P, p < 2 * L - 1 → p ∈ support := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hsmall
    by_cases hlow : p < 1899
    · exact known_subset_support (hGap p hp hlow)
    let k := (p + 1).factorization 2
    let u := ordCompl[2] (p + 1)
    have hdecomp : 2 ^ k * u = p + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
    have huPos : 0 < u := Nat.ordCompl_pos _ (by omega)
    have huDvd : u ∣ p + 1 := Nat.ordCompl_dvd _ _
    have huOdd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hpOdd := (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2
    have hTwo : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp hpOdd
      omega
    have hkPos : 0 < k := Nat.prime_two.factorization_pos_of_dvd (by omega) hTwo
    have huSmall : 2 * u ≤ p + 1 := by
      have hpw : 2 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
      calc
        2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ hpw
        _ = p + 1 := hdecomp
    have hPowBound : k < 15 := by
      by_contra! hk
      have hpw := Nat.pow_le_pow_right (n := 2) (by decide) hk
      have hle : 2 ^ k ≤ 2 ^ k * u := by
        simpa using Nat.mul_le_mul_left (2 ^ k) (show 1 ≤ u by omega)
      norm_num at hpw
      omega
    have hDivisor (r : ℕ) (hr : r.Prime) (hrDvd : r ∣ u) :
        r ∈ P ∧ (r = 19 ∨ 991 ≤ r) := by
      have hrLe := Nat.le_of_dvd huPos hrDvd
      have hrDvdP := hrDvd.trans huDvd
      rcases hSource p hp r hr hrDvdP with he | hrP | hrS
      · exact (huOdd (he ▸ hrDvd)).elim
      · refine ⟨hrP, ?_⟩
        by_cases h : r < 1899
        · have hKnown := hGap r hrP h
          have hNot : r ∉ consumed := fun hrC => (hConsumed p hp (by omega) r hrC) hrDvdP
          simp [known] at hKnown
          simp [consumed] at hNot
          omega
        · omega
      · have := hK r hrS
        omega
    have huSupport : u = 1 ∨ u ∈ support := by
      by_cases hu1 : u = 1
      · exact Or.inl hu1
      obtain ⟨r, hr, hrDvd⟩ := Nat.exists_prime_and_dvd hu1
      have hrFacts := hDivisor r hr hrDvd
      have hrLe := Nat.le_of_dvd huPos hrDvd
      have hrEq : u = r := by
        obtain ⟨v, hv⟩ := hrDvd
        by_cases hv1 : v = 1
        · simpa [hv1] using hv
        obtain ⟨s, hs, hsDvd⟩ := Nat.exists_prime_and_dvd hv1
        have hrsDvd : r * s ∣ u := by
          obtain ⟨w, hw⟩ := hsDvd
          exact ⟨w, by rw [hv, hw, Nat.mul_assoc]⟩
        have hsFacts := hDivisor s hs ((dvd_mul_left s r).trans hrsDvd)
        have hrsNe : r ≠ s := by
          intro he
          apply hSquare p hp r hrFacts.1
          simpa [← he, pow_two] using hrsDvd.trans huDvd
        have hrsLower : 18829 ≤ r * s := by
          rcases hrFacts.2 with he | hrBig
          · rcases hsFacts.2 with he' | hsBig
            · omega
            · rw [he]
              exact Nat.mul_le_mul_left 19 hsBig
          · have hsSmall : 19 ≤ s := by omega
            exact Nat.mul_le_mul hrBig hsSmall
        have hrsLe := Nat.le_of_dvd huPos hrsDvd
        omega
      right
      rw [hrEq]
      exact ih r (by omega) hrFacts.1 (by omega)
    have huNot : u ∉ consumed := fun hu => hConsumed p hp (by omega) u hu huDvd
    have hcert := closed_check huSupport huNot ⟨k, hPowBound⟩
    dsimp at hcert
    rw [hdecomp, Nat.add_sub_cancel] at hcert
    exact hcert (by omega) (by omega) (hPrime p hp).1

end E1052ThickMersenne

-- Component: FermatArithmetic.lean
namespace E1052ThickMersenne

/-
The repeated-squaring routine and its specification are taken from
`proofs/oeis-a122045.lean` in the merged Open Math Agents repository.
This copy avoids an extra project import in the final registered proof.
-/

/-- `acc * b ^ e % m` by repeated squaring; `fuel` bounds the number of bits of `e`. -/
def powMod (m fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => Nat.mod acc m)
    (fun _ ih b e acc => cond (Nat.beq e 0) (Nat.mod acc m)
      (ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc))) fuel

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h
  exact Nat.beq_refl a

theorem powMod_zero (m b e acc : ℕ) : powMod m 0 b e acc = acc % m := rfl

theorem powMod_succ (m fuel b e acc : ℕ) : powMod m (fuel + 1) b e acc =
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc) := by
  show cond (Nat.beq e 0) _ _ = _
  by_cases h0 : e = 0
  · subst h0; rfl
  · rw [beq_false h0, if_neg h0]
    show powMod m fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
      (cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc) = _
    by_cases h2 : e % 2 = 1
    · have h2' : Nat.mod e 2 = 1 := h2
      rw [beq_true h2', if_pos h2]; rfl
    · have h2' : Nat.mod e 2 ≠ 1 := h2
      rw [beq_false h2', if_neg h2]; rfl

theorem powMod_spec (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod_zero]
  | succ fuel ih =>
    intro b e acc he
    rw [powMod_succ]
    by_cases h0 : e = 0
    · subst h0
      simp
    · have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      rw [if_neg h0, ih _ _ _ he2]
      have hb : (b * b % m) ^ (e / 2) ≡ b ^ (2 * (e / 2)) [MOD m] := by
        rw [pow_mul, sq]
        exact (Nat.mod_modEq _ _).pow _
      rcases Nat.mod_two_eq_zero_or_one e with hr | hr
      · rw [if_neg (by omega)]
        have he' : e = 2 * (e / 2) := by omega
        have := hb.mul_left acc
        rw [← he'] at this
        exact this
      · rw [if_pos hr]
        have he' : b ^ e = b * b ^ (2 * (e / 2)) := by
          rw [← pow_succ']
          congr 1
          omega
        have := (Nat.mod_modEq (acc * b) m).mul hb
        rw [he', ← mul_assoc]
        exact this

def possible (q : ℕ) : Bool :=
  (q % 3 == 1) && [2, 3, 5, 7].all
    (fun b => powMod q ((q - 1).log2 + 1) b (q - 1) 1 == 1)

theorem possible_of_prime {q : ℕ} (hq : q.Prime) (hq7 : 7 < q)
    (hq3 : q % 3 = 1) : possible q = true := by
  simp only [possible, Bool.and_eq_true, beq_iff_eq, hq3, true_and, List.all_eq_true]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hb0 : 0 < b := by omega
  have hbq : b < q := by omega
  have hn : ¬ q ∣ b := fun hd => (not_le_of_gt hbq) (Nat.le_of_dvd hb0 hd)
  have hm := Nat.ModEq.pow_card_sub_one_eq_one hq ((hq.coprime_iff_not_dvd.mpr hn).symm)
  rw [powMod_spec _ _ _ _ _ Nat.lt_log2_self, one_mul]
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hm

end E1052ThickMersenne

-- Component: BetaCore.body
namespace E1052ThickMersenne

open E1052ThickPaths

inductive Mode
  | low
  | reserved
  | high
  deriving DecidableEq

structure Flags where
  at7927 : Bool
  at37657 : Bool
  at8191 : Bool
  at16381 : Bool

def lower : Mode → ℕ
  | .low => 5777
  | .reserved => 5777
  | .high => 6302

def otherLower : Mode → ℕ
  | .low => 5777
  | .reserved => 36724
  | .high => 6302

def floor (mode : Mode) (p : ℕ) : ℕ :=
  min (max (p+1) (2*lower mode-1)) (otherLower mode)

def absent (f : Flags) (q : ℕ) : Bool :=
  (q == 7927 && !f.at7927) || (q == 37657 && !f.at37657) ||
    (q == 8191 && !f.at8191) || (q == 16381 && !f.at16381)

def forced (f : Flags) (p : ℕ) : Option ℕ :=
  if p == 991 && f.at7927 then some 7927
  else if p == 19 && f.at37657 then some 37657
  else if p == 8191 && f.at8191 && f.at16381 then some 16381
  else none

def used (f : Flags) (p : ℕ) : Bool :=
  decide (p ∈ consumed) || (forced f p).isSome || (p == 991 && f.at37657)

def allowed (f : Flags) (q : ℕ) : Bool :=
  !absent f q && (if q < 1899 then decide (q ∈ known) else possible q)

def cofactorOK (mode : Mode) (f : Flags) (p u : ℕ) : Bool :=
  (u == 1) || (decide (mode = .reserved) && u == 6841) ||
  (decide (p < u ∧ u < 2*lower mode-1) && !used f u && !absent f u)

def cofactors : List ℕ := [1,991,1783,7927,8191,6841]

def candidates (mode : Mode) (f : Flags) (p : ℕ) : List ℕ :=
  cofactors.flatMap fun u =>
    (List.range 17).filterMap fun k =>
      let m := 2^k*u
      let q := m*p-1
      if cofactorOK mode f p u && decide (1 ≤ k ∧ m < 2*floor mode p) &&
          allowed f q then some q else none

def genericCap (p : ℕ) : ℚ := 1+2/((p:ℚ)-1)

def fallback (mode : Mode) (p : ℕ) : ℚ := 1+2/(2*(p:ℚ)*(floor mode p:ℚ)-2)

def beta (mode : Mode) (f : Flags) (p : ℕ) : ℕ → ℚ
  | 0 => genericCap p
  | depth+1 => (1+1/(p:ℚ)) *
      match forced f p with
      | some q => beta mode f q depth
      | none => if used f p then 1 else
        ((candidates mode f p).map
          (fun q => min (genericCap q) (beta mode f q depth))).foldr max (fallback mode p)

def routed (mode : Mode) (f : Flags) (p q : ℕ) : Prop :=
  match forced f p with
  | some r => q = r
  | none => used f p = false ∧
      (2*p*floor mode p ≤ q+1 ∨ q ∈ candidates mode f p)

private theorem base_le_fold (b : ℚ) (xs : List ℚ) : b ≤ xs.foldr max b := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right x _)

private theorem mem_le_fold (b : ℚ) {x : ℚ} {xs : List ℚ} :
    x ∈ xs → x ≤ xs.foldr max b := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, List.foldr_cons]
    rintro (rfl | h)
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem floor_pos (mode : Mode) (p : ℕ) : 0 < floor mode p := by
  cases mode <;> simp only [floor, lower, otherLower] <;> omega

theorem floor_upper (mode : Mode) (p : ℕ) : floor mode p ≤ 36724 := by
  have hUpper : otherLower mode ≤ 36724 := by cases mode <;> decide
  exact (min_le_right _ _).trans hUpper

private theorem fallback_ge_one (mode : Mode) {p : ℕ} (hp : 19 ≤ p) :
    1 ≤ fallback mode p := by
  have hf : (1:ℚ) ≤ floor mode p := by exact_mod_cast floor_pos mode p
  have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
  have hprod : (19:ℚ)*1 ≤ (p:ℚ)*floor mode p :=
    mul_le_mul hp' hf (by norm_num) (by linarith)
  apply le_add_of_nonneg_right
  exact div_nonneg (by norm_num) (by linarith)

private theorem forced_large {f : Flags} {p q : ℕ} (h : forced f p = some q) :
    19 ≤ q := by
  unfold forced at h
  split at h
  · cases h
    decide
  · split at h
    · cases h
      decide
    · split at h <;> cases h
      decide

theorem beta_ge_one (mode : Mode) (f : Flags) (depth p : ℕ) (hp : 19 ≤ p) :
    1 ≤ beta mode f p depth := by
  induction depth generalizing p with
  | zero =>
    have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  | succ depth ih =>
    rw [beta]
    have hown : (1:ℚ) ≤ 1+1/(p:ℚ) := le_add_of_nonneg_right (by positivity)
    refine one_le_mul_of_one_le_of_one_le hown ?_
    split
    next q h => exact ih q (forced_large h)
    next =>
      split_ifs
      · exact le_rfl
      · exact (fallback_ge_one mode hp).trans (base_le_fold _ _)

theorem path_geometry {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {p : ℕ} {xs : List ℕ}
    (hC : List.IsChain (LeastChild P) (p::xs))
    (hMem : ∀ q ∈ p::xs, q ∈ P) :
    List.IsChain (fun c q : ℕ => 2*c ≤ q+1) (p::xs) := by
  induction xs generalizing p with
  | nil => simp
  | cons q xs ih =>
    obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
    have hp := hP p (hMem p (by simp))
    have hq := hP q (hMem q (by simp))
    obtain ⟨m,hm,_,he⟩ := even_multiplier hp.1 hp.2 hq.1 hq.2 hc.1
    apply List.isChain_cons_cons.mpr
    refine ⟨?_, ih ht (fun z hz => hMem z (List.mem_cons_of_mem _ hz))⟩
    rw [he]
    exact Nat.mul_le_mul_right _ hm

private theorem geometry_le_fallback {mode : Mode} {p q : ℕ} (hp : 19 ≤ p)
    (hlarge : 2*p*floor mode p ≤ q+1) :
    genericCap q ≤ fallback mode p := by
  have hq : (2:ℚ)*p*floor mode p ≤ (q:ℚ)+1 := by exact_mod_cast hlarge
  have hp' : (19:ℚ) ≤ p := by exact_mod_cast hp
  have hf : (1:ℚ) ≤ floor mode p := by exact_mod_cast floor_pos mode p
  have hbase : 0 < 2*(p:ℚ)*floor mode p-2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hf)]
  have hi : 2/((q:ℚ)-1) ≤ 2/(2*(p:ℚ)*floor mode p-2) :=
    div_le_div_of_nonneg_left (by norm_num) hbase (by linarith)
  unfold genericCap fallback
  linarith only [hi]

private theorem next_unconsumed {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp19 : 19 ≤ p) (hDvd : p ∣ q+1) (hq19 : 19 ≤ q) : q ∉ consumed := by
  intro hq
  simp [consumed] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · change p ∣ 2^5 at hDvd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hDvd)).resolve_left
      hp.ne_one)
  · change p ∣ 2^5*7 at hDvd
    rcases hp.dvd_mul.mp hDvd with h2 | h7
    · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)).resolve_left
        hp.ne_one)
    · have := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h7).resolve_left hp.ne_one
      omega

theorem beta_sound (mode : Mode) (f : Flags) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hroute : ∀ p ∈ P, ∀ q ∈ P, 19 ≤ p → p ∉ consumed →
      LeastChild P p q → routed mode f p q)
    (depth p : ℕ) (xs : List ℕ) (hp : 19 ≤ p) (hNo : p ∉ consumed)
    (hC : List.IsChain (LeastChild P) (p::xs))
    (hMem : ∀ q ∈ p::xs, q ∈ P) :
    pathAbundance p xs ≤ beta mode f p depth := by
  induction depth generalizing p xs with
  | zero => exact geometry_cap (by omega) (path_geometry hP hC hMem)
  | succ depth ih =>
    cases xs with
    | nil =>
      change (1+1/(p:ℚ))*1 ≤ _
      rw [beta]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      split
      next q h => exact beta_ge_one mode f _ _ (forced_large h)
      next =>
        split_ifs
        · exact le_rfl
        · exact (fallback_ge_one mode hp).trans (base_le_fold _ _)
    | cons q xs =>
      obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
      obtain ⟨hg,htg⟩ := List.isChain_cons_cons.mp (path_geometry hP hC hMem)
      have hpP := hMem p (by simp)
      have hqP := hMem q (by simp)
      have hqm : 19 ≤ q := by omega
      have hqn := next_unconsumed (hP p hpP).1 (hP p hpP).2 hp hc.1 hqm
      have hrec := ih q xs hqm hqn ht (fun z hz => hMem z (List.mem_cons_of_mem _ hz))
      have hgeom := geometry_cap (by omega : 2 ≤ q) htg
      have hstep := hroute p hpP q hqP hp hNo hc
      unfold routed at hstep
      change (1+1/(p:ℚ))*pathAbundance q xs ≤ _
      rw [beta]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases hh : forced f p with
      | some r =>
        simp only [hh] at hstep ⊢
        exact hstep ▸ hrec
      | none =>
        simp only [hh] at hstep ⊢
        rw [hstep.1]
        simp only [Bool.false_eq_true, if_false]
        rcases hstep.2 with hlarge | hlist
        · exact hgeom.trans ((geometry_le_fallback hp hlarge).trans (base_le_fold _ _))
        · exact (le_min hgeom hrec).trans
            (mem_le_fold _ (List.mem_map.mpr ⟨q,hlist,rfl⟩))

end E1052ThickMersenne

-- Component: BetaRoutes.body
namespace E1052ThickMersenne

open E1052ThickPaths

structure BranchFacts (mode : Mode) (f : Flags) (P S : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ∣ q+1 → p ∣ r+1 → q = r
  gap : ∀ p ∈ P, p < 1899 → p ∈ known
  known_mem : known ⊆ P
  cover : ∀ q ∈ P, ∀ r, r.Prime → r ∣ q+1 → r = 2 ∨ r ∈ P ∨ r ∈ S
  square : ∀ q ∈ P, ∀ r ∈ P, ¬r ^ 2 ∣ q+1
  lower_le : ∀ r ∈ S, lower mode ≤ r
  other_le : ∀ r ∈ S, (mode ≠ .reserved ∨ r ≠ 6841) → otherLower mode ≤ r
  bit7927 : f.at7927 = true ↔ 7927 ∈ P
  bit37657 : f.at37657 = true ↔ 37657 ∈ P
  bit8191 : f.at8191 = true ↔ 8191 ∈ P
  bit16381 : f.at16381 = true ↔ 16381 ∈ P

private theorem forced_cases {f : Flags} {p q : ℕ} (h : forced f p = some q) :
    (p = 991 ∧ q = 7927 ∧ f.at7927 = true) ∨
    (p = 19 ∧ q = 37657 ∧ f.at37657 = true) ∨
    (p = 8191 ∧ q = 16381 ∧ f.at8191 = true ∧ f.at16381 = true) := by
  unfold forced at h
  split at h
  next h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact Or.inl ⟨h1.1, (Option.some.inj h).symm, h1.2⟩
  next =>
    split at h
    next h2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact Or.inr (Or.inl ⟨h2.1, (Option.some.inj h).symm, h2.2⟩)
    next =>
      split at h
      next h3 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        exact Or.inr (Or.inr ⟨h3.1.1, (Option.some.inj h).symm, h3.1.2, h3.2⟩)
      next => cases h

private theorem forced_realized {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {p q : ℕ} (h : forced f p = some q) :
    q ∈ P ∧ p ∣ q+1 := by
  rcases forced_cases h with ⟨rfl,rfl,hbit⟩ | ⟨rfl,rfl,hbit⟩ | ⟨rfl,rfl,_,hbit⟩
  · exact ⟨B.bit7927.mp hbit, by decide⟩
  · exact ⟨B.bit37657.mp hbit, by decide⟩
  · exact ⟨B.bit16381.mp hbit, by decide⟩

private theorem least_binary {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {r q k : ℕ} (hr : r ∈ P) (he : q+1 = 2^k*r) : LeastChild P r q := by
  constructor
  · rw [he]
    exact dvd_mul_left _ _
  · intro t ht hd
    rw [he] at hd
    rcases (hP t ht).1.dvd_mul.mp hd with h2 | h
    · have ht2 := (Nat.dvd_prime Nat.prime_two).mp ((hP t ht).1.dvd_of_dvd_pow h2)
      exact False.elim (ht2.elim (hP t ht).1.ne_one (hP t ht).2)
    · exact le_of_eq (((Nat.dvd_prime (hP r hr).1).mp h).resolve_left
        (hP t ht).1.ne_one).symm

private theorem least37657 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    LeastChild P 19 37657 := by
  refine ⟨by decide, ?_⟩
  intro t ht hd
  change t ∣ 2*(19*991) at hd
  rcases (hP t ht).1.dvd_mul.mp hd with h2 | h
  · exact False.elim (((Nat.dvd_prime Nat.prime_two).mp h2).elim
      (hP t ht).1.ne_one (hP t ht).2)
  rcases (hP t ht).1.dvd_mul.mp h with hl | hr
  · have e := ((Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp hl).resolve_left
      (hP t ht).1.ne_one
    omega
  · have e := ((Nat.dvd_prime (by norm_num : Nat.Prime 991)).mp hr).resolve_left
      (hP t ht).1.ne_one
    omega

private theorem occupied_parent {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {r : ℕ} (h : used f r = true) :
    ∃ q t, q ∈ P ∧ r ∣ q+1 ∧ t ∈ P ∧ LeastChild P t q ∧
      (t = r ∨ forced f t = some q) := by
  simp only [used, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hc | hf) | ⟨rfl,hb⟩
  · simp [consumed] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨5,3,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 1) (by decide),Or.inl rfl⟩
    · exact ⟨19,5,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 2) (by decide),Or.inl rfl⟩
    · exact ⟨223,7,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 5) (by decide),Or.inl rfl⟩
    · exact ⟨991,31,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 5) (by decide),Or.inl rfl⟩
    · exact ⟨1783,223,B.known_mem (by decide),by decide,B.known_mem (by decide),
        least_binary B.prime (B.known_mem (by decide)) (k := 3) (by decide),Or.inl rfl⟩
  · cases hh : forced f r with
    | none => simp [hh] at hf
    | some q =>
      obtain ⟨hq,hd⟩ := forced_realized B hh
      rcases forced_cases hh with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,h8191,_⟩
      · exact ⟨7927,991,hq,hd,B.known_mem (by decide),
          least_binary B.prime (B.known_mem (by decide)) (k := 3) (by decide),Or.inl rfl⟩
      · exact ⟨37657,19,hq,hd,B.known_mem (by decide),least37657 B.prime,Or.inl rfl⟩
      · exact ⟨16381,8191,hq,hd,B.bit8191.mp h8191,
          least_binary B.prime (B.bit8191.mp h8191) (k := 1) (by decide),Or.inl rfl⟩
  · exact ⟨37657,19,B.bit37657.mp hb,by decide,B.known_mem (by decide),
      least37657 B.prime,Or.inr (by simp [forced,hb])⟩

theorem consumed_excluded {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) : ∀ q ∈ P, 1899 ≤ q → ∀ r ∈ consumed, ¬r ∣ q+1 := by
  intro q hq hbig r hused hd
  simp [consumed] at hused
  rcases hused with rfl | rfl | rfl | rfl | rfl
  · have := B.unique 3 (B.known_mem (by decide)) q hq 5 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 5 (B.known_mem (by decide)) q hq 19 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 7 (B.known_mem (by decide)) q hq 223 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 31 (B.known_mem (by decide)) q hq 991 (B.known_mem (by decide)) hd (by decide)
    omega
  · have := B.unique 223 (B.known_mem (by decide)) q hq 1783 (B.known_mem (by decide)) hd (by decide)
    omega

theorem absent_false {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {q : ℕ} (hq : q ∈ P) : absent f q = false := by
  cases h : absent f q
  · rfl
  simp only [absent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h with ((⟨rfl,he⟩ | ⟨rfl,he⟩) | ⟨rfl,he⟩) | ⟨rfl,he⟩
  · simp [B.bit7927.mpr hq] at he
  · simp [B.bit37657.mpr hq] at he
  · simp [B.bit8191.mpr hq] at he
  · simp [B.bit16381.mpr hq] at he

theorem allowed_of_mem {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {q : ℕ} (hq : q ∈ P) : allowed f q = true := by
  simp only [allowed,absent_false B hq,Bool.not_false,Bool.true_and]
  split_ifs with h
  · simpa using B.gap q hq h
  · have h3n : ¬3 ∣ q + 1 := consumed_excluded B q hq (by omega) 3 (by decide)
    have h3q : ¬3 ∣ q := by
      intro hd
      have := (Nat.dvd_prime (B.prime q hq).1).mp hd
      omega
    exact possible_of_prime (B.prime q hq).1 (by omega) (by omega)

private theorem cofactors_complete {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hp19 : 19 ≤ p) (hc : LeastChild P p q) (hnone : forced f p = none)
    {m : ℕ} (hm : 2 ≤ m) (hmEven : Even m) (he : q+1 = m*p)
    (hmSmall : m < 2*floor mode p) : q ∈ candidates mode f p := by
  let k := m.factorization 2
  let u := ordCompl[2] m
  have hmk : 2^k*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have huPos : 0 < u := Nat.ordCompl_pos _ (by omega)
  have huDvd : u ∣ m := Nat.ordCompl_dvd _ _
  have huOdd : ¬2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hk : 1 ≤ k := Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp hmEven)
  have hPow : 2 ≤ 2^k := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hk
  have hdouble := Nat.mul_le_mul_right u hPow
  rw [hmk] at hdouble
  have huSmall : u < floor mode p := by omega
  have hFloor := floor_upper mode p
  have hkSmall : k < 17 := by
    by_contra! hkLarge
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hkLarge
    have hmult : 2^k ≤ 2^k*u := by
      simpa using Nat.mul_le_mul_left (2^k) (show 1 ≤ u by omega)
    rw [hmk] at hmult
    norm_num at h
    omega
  have hDivisors (r : ℕ) (hrP : r.Prime) (hrD : r ∣ u) :
      991 ≤ r ∧ r ∈ cofactors ∧ cofactorOK mode f p r = true := by
    have hrLe := Nat.le_of_dvd huPos hrD
    have hrM := hrD.trans huDvd
    have hrShift : r ∣ q+1 := by
      rw [he]
      exact hrM.trans (dvd_mul_right _ _)
    rcases B.cover q hq r hrP hrShift with h2 | hr | hr
    · exact False.elim (huOdd (h2 ▸ hrD))
    · have hpr : p < r := by
        have hle := hc.2 r hr hrShift
        by_contra! h
        have e : r = p := by omega
        subst r
        apply B.square q hq p hp
        rw [he,pow_two,mul_comm m p]
        exact mul_dvd_mul_left p hrM
      have hUse : used f r = false := by
        cases hu : used f r
        · rfl
        obtain ⟨v,t,hv,hvd,ht,htc,htr⟩ := occupied_parent B hu
        have heq := B.unique r hr q hq v hv hrShift hvd
        subst v
        have htp : t = p := le_antisymm (htc.2 p hp hc.1) (hc.2 t ht htc.1)
        subst t
        rcases htr with h | h
        · omega
        · simp [hnone] at h
      have hsmall : r < 2*lower mode-1 := by
        unfold floor at huSmall
        omega
      have hL : lower mode ≤ 12080 := by cases mode <;> decide
      have hrSupp := small_support P S _ hL B.prime B.lower_le B.gap
        B.cover B.square (consumed_excluded B) r hr hsmall
      have huNot : r ∉ consumed := by
        intro hcon
        simp [used,hcon] at hUse
      have hcut : 2*lower mode-1 ≤ 12603 := by cases mode <;> decide
      have hfind : r = 991 ∨ r = 1783 ∨ r = 7927 ∨ r = 8191 := by
        simp [support,known] at hrSupp
        simp [consumed] at huNot
        omega
      refine ⟨by omega, ?_, ?_⟩
      · rcases hfind with rfl | rfl | rfl | rfl <;> simp [cofactors]
      · simp [cofactorOK,hpr,hsmall,hUse,absent_false B hr]
    · have hres : mode = .reserved ∧ r = 6841 := by
        by_contra! h
        have hh : mode ≠ .reserved ∨ r ≠ 6841 := by tauto
        have hlo := B.other_le r hr hh
        unfold floor at huSmall
        omega
      rcases hres with ⟨hm,rfl⟩
      subst mode
      exact ⟨by decide,by decide,by simp [cofactorOK]⟩
  have huCase : u ∈ cofactors ∧ cofactorOK mode f p u = true := by
    by_cases hu1 : u = 1
    · rw [hu1]
      exact ⟨by decide,by simp [cofactorOK]⟩
    obtain ⟨r,hr,hrD⟩ := Nat.exists_prime_and_dvd hu1
    have hrData := hDivisors r hr hrD
    obtain ⟨v,hv⟩ := hrD
    by_cases hv1 : v = 1
    · simpa [hv,hv1] using hrData.2
    obtain ⟨s,hs,hsD⟩ := Nat.exists_prime_and_dvd hv1
    have hrsD : r*s ∣ u := by
      obtain ⟨w,hw⟩ := hsD
      exact ⟨w,by rw [hv,hw,Nat.mul_assoc]⟩
    have hsD' := (dvd_mul_left s r).trans hrsD
    have hsData := hDivisors s hs hsD'
    have hlower : 982081 ≤ r*s := Nat.mul_le_mul hrData.1 hsData.1
    have hupper := Nat.le_of_dvd huPos hrsD
    omega
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨u,huCase.1,List.mem_filterMap.mpr ?_⟩
  refine ⟨k,List.mem_range.mpr hkSmall,?_⟩
  have hqEq : m*p-1 = q := by rw [← he]; omega
  change (if cofactorOK mode f p u && decide (1 ≤ k ∧ 2^k*u < 2*floor mode p) &&
    allowed f (2^k*u*p-1) then some (2^k*u*p-1) else none) = some q
  rw [hmk,hqEq]
  simp [hk,hmSmall,allowed_of_mem B hq,huCase.2]

theorem routes {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) :
    ∀ p ∈ P, ∀ q ∈ P, 19 ≤ p → p ∉ consumed → LeastChild P p q → routed mode f p q := by
  intro p hp q hq hp19 hncon hc
  unfold routed
  cases hforce : forced f p with
  | some r =>
    obtain ⟨hr,hd⟩ := forced_realized B hforce
    exact B.unique p hp q hq r hr hc.1 hd
  | none =>
    have hused : used f p = false := by
      cases h : used f p
      · rfl
      simp [used,hforce,hncon] at h
      rcases h with ⟨rfl,hb⟩
      have e := B.unique 991 hp q hq 37657 (B.bit37657.mp hb) hc.1 (by decide)
      subst q
      have hle := hc.2 19 (B.known_mem (by decide)) (by decide)
      omega
    refine ⟨hused,?_⟩
    by_cases hlarge : 2*p*floor mode p ≤ q+1
    · exact Or.inl hlarge
    obtain ⟨m,hm,hme,he⟩ := even_multiplier (B.prime p hp).1 (B.prime p hp).2
      (B.prime q hq).1 (B.prime q hq).2 hc.1
    have hmSmall : m < 2*floor mode p := by
      by_contra! h
      apply hlarge
      rw [he]
      simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right p h
    exact Or.inr (cofactors_complete B hp hq hp19 hc hforce hm hme he hmSmall)

end E1052ThickMersenne

-- Component: EnvelopeValues.body
namespace E1052ThickMersenne

def mersenneTerminals : Finset ℕ := {3,7,31,8191,131071,524287}

def terminalWeight (mode : Mode) (f : Flags) (p : ℕ) : ℚ :=
  if p = 3 then (1+1/3)*(1+1/5)*beta mode f 19 4
  else if p = 7 then (1+1/7)*(1+1/223)*beta mode f 1783 4
  else if p = 31 then (1+1/31)*beta mode f 991 4
  else if p = 8191 then if f.at8191 then beta mode f 8191 4 else 1
  else if p = 131071 ∨ p = 524287 then beta mode f p 4
  else genericCap p

def mersenneWeight (mode : Mode) (f : Flags) : ℚ :=
  (([3,7,31,8191,131071,524287] : List ℕ).map (terminalWeight mode f)).prod *
    (536870912/536870911)

def budgetReciprocal : Mode → ℚ
  | .low => 4/(2097*11)
  | .reserved => 4/(2097*11)
  | .high => 4/(2097*12)

def weight (mode : Mode) (f : Flags) : ℚ :=
  (1+1/(2^48:ℚ)) * (1/(1-budgetReciprocal mode/lower mode)) * mersenneWeight mode f

def threshold : Mode → ℚ
  | .low => 1929/10000000
  | .reserved => 1975/10000000
  | .high => 1937/10000000

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem weights_certified (mode : Mode) (f : Flags)
    (h : ¬ (f.at7927 = true ∧ f.at37657 = true)) :
    weight mode f ≤ 2*(1-threshold mode) := by
  rcases f with ⟨b₁,b₂,b₃,b₄⟩
  cases mode <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄
  all_goals first | (exfalso; exact h ⟨rfl,rfl⟩) | decide +kernel

end E1052ThickMersenne

-- Component: MersenneEnvelope.body
namespace E1052ThickMersenne

open E1052ThickPaths
open scoped BigOperators

private theorem abundance_cons (p q : ℕ) (xs : List ℕ) :
    pathAbundance p (q::xs) = (1+1/(p:ℚ))*pathAbundance q xs := by
  simp only [pathAbundance,List.map_cons,List.prod_cons]

private theorem abundance_nil (p : ℕ) : pathAbundance p [] = 1+1/(p:ℚ) := by
  simp [pathAbundance]

private theorem one_step_head {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {a b : ℕ} (ha : a ∈ P) (hb : b ∈ P)
    (hab : a ∣ b+1) (hb19 : 19 ≤ b) (hbNo : b ∉ consumed)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (a::xs))
    (hMem : ∀ q ∈ a::xs, q ∈ P) :
    pathAbundance a xs ≤ (1+1/(a:ℚ))*beta mode f b 4 := by
  cases xs with
  | nil =>
    rw [abundance_nil]
    calc
      (1+1/(a:ℚ)) = (1+1/(a:ℚ))*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (beta_ge_one mode f 4 b hb19) (by positivity)
  | cons q xs =>
    obtain ⟨hc,ht⟩ := List.isChain_cons_cons.mp hC
    have hq := hMem q (by simp)
    have he := B.unique a ha q hq b hb hc.1 hab
    subst q
    rw [abundance_cons]
    exact mul_le_mul_of_nonneg_left
      (beta_sound mode f B.prime (routes B) 4 b xs hb19 hbNo ht
        (fun q hq => hMem q (List.mem_cons_of_mem _ hq))) (by positivity)

private theorem two_step_head {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) {a b c : ℕ} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ∣ b+1) (hbc : b ∣ c+1) (hc19 : 19 ≤ c) (hcNo : c ∉ consumed)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (a::xs))
    (hMem : ∀ q ∈ a::xs, q ∈ P) :
    pathAbundance a xs ≤ (1+1/(a:ℚ))*(1+1/(b:ℚ))*beta mode f c 4 := by
  rw [mul_assoc]
  cases xs with
  | nil =>
    rw [abundance_nil]
    have hb1 : (1:ℚ) ≤ 1+1/(b:ℚ) := le_add_of_nonneg_right (by positivity)
    calc
      (1+1/(a:ℚ)) = (1+1/(a:ℚ))*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le hb1 (beta_ge_one mode f 4 c hc19)) (by positivity)
  | cons q xs =>
    obtain ⟨hcq,ht⟩ := List.isChain_cons_cons.mp hC
    have hq := hMem q (by simp)
    have he := B.unique a ha q hq b hb hcq.1 hab
    subst q
    rw [abundance_cons]
    exact mul_le_mul_of_nonneg_left
      (one_step_head B hb hc hbc hc19 hcNo xs ht
        (fun q hq => hMem q (List.mem_cons_of_mem _ hq))) (by positivity)

theorem mersenne_path_le {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S) :
    ∀ r ∈ P, Terminal P r → ordCompl[2](r+1)=1 → ∀ xs,
      List.IsChain (LeastChild P) (r::xs) → (∀ q ∈ r::xs, q ∈ P) →
      pathAbundance r xs ≤ terminalWeight mode f r := by
  intro r hr _ _ xs hC hMem
  unfold terminalWeight
  split_ifs with h3 h7 h31 h8191 hbit hlarge
  · subst r
    exact two_step_head B hr (B.known_mem (by decide)) (B.known_mem (by decide))
      (b := 5) (c := 19) (by decide) (by decide) (by decide) (by decide) xs hC hMem
  · subst r
    exact two_step_head B hr (B.known_mem (by decide)) (B.known_mem (by decide))
      (b := 223) (c := 1783) (by decide) (by decide) (by decide) (by decide) xs hC hMem
  · subst r
    exact one_step_head B hr (B.known_mem (by decide)) (b := 991) (by decide)
      (by decide) (by decide) xs hC hMem
  · subst r
    exact beta_sound mode f B.prime (routes B) 4 8191 xs (by decide) (by decide) hC hMem
  · subst r
    exact (hbit (B.bit8191.mpr hr)).elim
  · have h19 : 19 ≤ r := by omega
    have hNo : r ∉ consumed := by simp [consumed]; omega
    exact beta_sound mode f B.prime (routes B) 4 r xs h19 hNo hC hMem
  · exact geometry_cap (B.prime r hr).1.two_le (path_geometry B.prime hC hMem)

private theorem not_prime_of_factor {p r : ℕ} (h1 : 1 < r) (h2 : r < p)
    (hd : r ∣ p) : ¬p.Prime :=
  fun hp => ((Nat.dvd_prime hp).mp hd).elim (by omega) (by omega)

private theorem small_mersenne {q : ℕ} (hprime : q.Prime)
    (hq : ∃ k : ℕ, q+1=2^k) (hlt : q < 2147483647) :
    q ∈ insert 127 mersenneTerminals := by
  obtain ⟨k,hk⟩ := hq
  have hk31 : k < 31 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) h
    norm_num at hp
    omega
  have hM : q = mersenne k := by
    unfold mersenne
    omega
  have hkP : k.Prime := Nat.Prime.of_mersenne (by simpa only [hM] using hprime)
  subst q
  interval_cases k
  all_goals norm_num at hkP
  all_goals norm_num [mersenne,mersenneTerminals]
  · exact (not_prime_of_factor (r := 23) (by decide) (by decide) (by decide) hprime).elim
  · exact (not_prime_of_factor (r := 47) (by decide) (by decide) (by decide) hprime).elim
  · exact (not_prime_of_factor (r := 233) (by decide) (by decide) (by decide) hprime).elim

private theorem terminal_ge_one {mode : Mode} {f : Flags} {p : ℕ}
    (hp : p ∈ mersenneTerminals) : 1 ≤ terminalWeight mode f p := by
  simp [mersenneTerminals] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 19 (by decide))
  · norm_num [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 1783 (by decide))
  · norm_num [terminalWeight]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (beta_ge_one mode f 4 991 (by decide))
  · norm_num [terminalWeight]
    split_ifs
    · exact beta_ge_one mode f 4 8191 (by decide)
    · exact le_rfl
  · simpa [terminalWeight] using beta_ge_one mode f 4 131071 (by decide)
  · simpa [terminalWeight] using beta_ge_one mode f 4 524287 (by decide)

private theorem list_matches_product (mode : Mode) (f : Flags) :
    ((([3,7,31,8191,131071,524287] : List ℕ).map (terminalWeight mode f)).prod) =
      ∏ r ∈ mersenneTerminals, terminalWeight mode f r := by
  unfold mersenneTerminals
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_singleton]
  simp

theorem mersenne_product_le {mode : Mode} {f : Flags} {P S : Finset ℕ}
    (B : BranchFacts mode f P S)
    (tailBound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
      (∀ q ∈ Q, a ≤ q) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3)) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ r ∈ T, Terminal P r ∧ ordCompl[2](r+1)=1) →
      (∏ r ∈ T, terminalWeight mode f r) ≤ mersenneWeight mode f := by
  intro T hT hm
  classical
  let A := T.filter (fun q => q < 2147483647)
  let C := T.filter (fun q => ¬q < 2147483647)
  have hPower (q) (hq : q ∈ T) : ∃ k : ℕ, q+1=2^k := by
    refine ⟨(q+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    rw [(hm q hq).2,mul_one] at h
    exact h.symm
  have hA : A ⊆ mersenneTerminals := by
    intro q hq
    obtain ⟨hqT,hqSmall⟩ := Finset.mem_filter.mp hq
    have hcases := small_mersenne (B.prime q (hT hqT)).1 (hPower q hqT) hqSmall
    rcases Finset.mem_insert.mp hcases with rfl | h
    · have := B.gap 127 (hT hqT) (by decide)
      exact False.elim ((by decide : 127 ∉ known) this)
    · exact h
  have hS : ∏ r ∈ A, terminalWeight mode f r ≤
      ∏ r ∈ mersenneTerminals, terminalWeight mode f r :=
    Finset.prod_le_prod_of_subset_of_one_le hA
      (fun i hi => (terminal_ge_one (hA hi)).trans' (by norm_num))
      (fun i hi _ => terminal_ge_one hi)
  have hBig (q) (hq : q ∈ C) : 2147483647 ≤ q := by
    have := (Finset.mem_filter.mp hq).2
    omega
  have hDouble : ∀ q ∈ C, ∀ q' ∈ C, q < q' → 2*q+1 ≤ q' := by
    intro q hq r hr hqr
    obtain ⟨k,hk⟩ := hPower q (Finset.mem_filter.mp hq).1
    obtain ⟨j,hj⟩ := hPower r (Finset.mem_filter.mp hr).1
    have hkj : k < j := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (n := 2) (by decide) h
      omega
    have hx := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ j by omega)
    rw [pow_succ,← hk,← hj] at hx
    omega
  have hTail : ∏ q ∈ C, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 536870912/536870911 := by
    calc
      _ ≤ ((2147483647:ℚ)+1)/((2147483647:ℚ)-3) :=
        tailBound C.card C 2147483647 rfl (by decide) hBig hDouble
      _ = _ := by norm_num
  have hC : ∏ r ∈ C, terminalWeight mode f r ≤ 536870912/536870911 := by
    have he : ∏ r ∈ C, terminalWeight mode f r =
        ∏ q ∈ C, (((q:ℚ)+1)/((q:ℚ)-1)) := by
      apply Finset.prod_congr rfl
      intro r hr
      have h := hBig r hr
      have r3 : r ≠ 3 := by omega
      have r7 : r ≠ 7 := by omega
      have r31 : r ≠ 31 := by omega
      have r8191 : r ≠ 8191 := by omega
      have rbig : ¬ (r = 131071 ∨ r = 524287) := by omega
      simp only [terminalWeight,r3,r7,r31,r8191,rbig,if_false,genericCap]
      have hrR : (2147483647:ℚ) ≤ r := by exact_mod_cast h
      field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
      ring
    rw [he]
    exact hTail
  have hBoth : ∏ r ∈ T, terminalWeight mode f r =
      (∏ r ∈ A, terminalWeight mode f r)*(∏ r ∈ C, terminalWeight mode f r) :=
    (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  rw [hBoth,mersenneWeight,list_matches_product]
  apply mul_le_mul hS hC
  · apply Finset.prod_nonneg
    intro r hr
    have h := hBig r hr
    have r3 : r ≠ 3 := by omega
    have r7 : r ≠ 7 := by omega
    have r31 : r ≠ 31 := by omega
    have r8191 : r ≠ 8191 := by omega
    have rbig : ¬ (r = 131071 ∨ r = 524287) := by omega
    simp only [terminalWeight,r3,r7,r31,r8191,rbig,if_false,genericCap]
    have hrR : (2147483647:ℚ) ≤ r := by exact_mod_cast h
    apply le_trans (by norm_num : (0:ℚ)≤1)
    exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))
  · exact Finset.prod_nonneg (fun q hq => (terminal_ge_one hq).trans' (by norm_num))

end E1052ThickMersenne

-- Component: root/Aggregation.lean
open scoped BigOperators

namespace E1052ThickAggregation

/-- An affine reciprocal estimate with a finite list of explicit exceptions.
The correction list is charged once, without sorting the kernel primes. -/
theorem affine_exception_sum (S E : Finset ℕ) (f R : ℕ → ℚ) (α δ B : ℚ)
    (hα : 0 ≤ α) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B)
    (hR : ∀ z ∈ E, 0 ≤ R z)
    (hgen : ∀ z ∈ S, z ∉ E → f z ≤ α * (1 / (z : ℚ)) + δ)
    (hexc : ∀ z ∈ S, z ∈ E → f z ≤ α * (1 / (z : ℚ)) + δ + R z) :
    (∑ z ∈ S, f z) ≤ α * B + (S.card : ℚ) * δ + ∑ z ∈ E, R z := by
  classical
  have hpoint (z : ℕ) (hz : z ∈ S) :
      f z ≤ α * (1 / (z : ℚ)) + δ + if z ∈ E then R z else 0 := by
    by_cases he : z ∈ E
    · simpa only [if_pos he] using hexc z hz he
    · simpa only [if_neg he, add_zero] using hgen z hz he
  have hcorr : (∑ z ∈ S, if z ∈ E then R z else 0) ≤ ∑ z ∈ E, R z := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => (Finset.mem_filter.mp hz).2) (fun z hz _ => hR z hz)
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hs
  have hαB := mul_le_mul_of_nonneg_left hB hα
  linarith only [hs, hαB, hcorr]

theorem erase_reciprocal_budget (S : Finset ℕ) (B : ℚ) {p : ℕ}
    (hp : p ∈ S) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B) :
    (∑ z ∈ S.erase p, 1 / (z : ℚ)) ≤ B - 1 / (p : ℚ) := by
  have he := Finset.sum_erase_add S (fun z => 1 / (z : ℚ)) hp
  linarith

set_option maxHeartbeats 1000000 in
theorem reserved_floor {S : Finset ℕ} (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067)
    {z : ℕ} (hz : z ∈ S) (hne : z ≠ 6841) (hz0 : 0 < z) : 36724 ≤ z := by
  have hrem := erase_reciprocal_budget S (4 / 23067) h6841 hB
  have hzE : z ∈ S.erase 6841 := Finset.mem_erase.mpr ⟨hne, hz⟩
  have hnonneg (q : ℕ) : (0 : ℚ) ≤ 1 / (q : ℚ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg q)
  have hsingle : 1 / (z : ℚ) ≤ ∑ q ∈ S.erase 6841, 1 / (q : ℚ) :=
    Finset.single_le_sum (f := fun (q : ℕ) => 1 / (q : ℚ)) (fun q _ => hnonneg q) hzE
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
  have hbound := (div_le_iff₀ hzq).mp (hsingle.trans hrem)
  by_contra hlt
  have hzle : z ≤ 36723 := by omega
  have hzleq : (z : ℚ) ≤ 36723 := by exact_mod_cast hzle
  norm_num at hbound
  linarith only [hbound, hzleq]

def reservedPrimeBound : ℚ :=
  4778129 / (4194304 * 6841) +
  (1059 / 1000) * (4 / 23067 - 1 / 6841) + 7 * (2000 / 10^10) +
  ((4802900 / 4194304 - 1059 / 1000) / 212851 - 2000 / 10^10)

def unreservedPrimeBound : ℚ :=
  (1098 / 1000) * (4 / 23067) + 8 * (1500 / 10^10) +
  ((4634946 / 4194304 - 1098 / 1000) / 10321 - 1500 / 10^10) +
  ((4678976 / 4194304 - 1098 / 1000) / 35311 - 1500 / 10^10) +
  ((4802900 / 4194304 - 1098 / 1000) / 212851 - 1500 / 10^10)

/-- Use the largest reciprocal budget (h=9) and largest cardinality (h=20).
The slack is wide enough to avoid thirteen separate rational comparisons. -/
def manyPrimeBound : ℚ :=
  (1123 / 1000) * (4 / 25164) + 20 * (1800 / 10^10) +
  ((4778129 / 4194304 - 1123 / 1000) / 6841 - 1800 / 10^10)

def terminalBound (L : ℕ) (B prime : ℚ) : ℚ :=
  (L : ℚ) / (L - 1) * (prime + (4 / 3) * B^2 / (1 - B))

theorem reserved_numeric :
    terminalBound 5777 (4 / 23067) reservedPrimeBound < 1975 / 10^7 := by
  norm_num [terminalBound, reservedPrimeBound]

theorem unreserved_numeric :
    terminalBound 5777 (4 / 23067) unreservedPrimeBound < 1929 / 10^7 := by
  norm_num [terminalBound, unreservedPrimeBound]

theorem many_numeric :
    terminalBound 6302 (4 / 25164) manyPrimeBound < 1937 / 10^7 := by
  norm_num [terminalBound, manyPrimeBound]

/-- Final abundance contradiction once the independent terminal estimates
and the small Mersenne branch product have been established. -/
theorem abundance_contradiction {A W D t : ℚ}
    (hA : 2 ≤ A) (hAD : A * (1 - D) ≤ W)
    (hW : W ≤ 2 * (1 - t)) (hD : D < t) (ht : t < 1) : False := by
  have hpos : 0 < 1 - D := by linarith
  have hmul := mul_le_mul_of_nonneg_right hA hpos.le
  nlinarith

end E1052ThickAggregation

-- Component: root/CoefficientSums.body
namespace E1052ThickAggregation

theorem weighted_coefficient_sum (S E : Finset ℕ) (w C : ℕ → ℚ) (α δ B : ℚ)
    (hpos : ∀ z ∈ S, 0 < z)
    (hα : 0 ≤ α) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B)
    (hR : ∀ z ∈ E, 0 ≤ (C z - α) / (z : ℚ) - δ)
    (hgen : ∀ z ∈ S, z ∉ E → w z ≤ α + δ * z)
    (hexc : ∀ z ∈ S, z ∈ E → w z ≤ C z) :
    (∑ z ∈ S, w z / (z : ℚ)) ≤ α * B + (S.card : ℚ) * δ +
      ∑ z ∈ E, ((C z - α) / (z : ℚ) - δ) := by
  apply affine_exception_sum S E (fun z => w z / z)
    (fun z => (C z - α) / z - δ) α δ B hα hB hR
  · intro z hz hne
    have hzq : (0:ℚ) < z := by exact_mod_cast hpos z hz
    calc
      w z / z ≤ (α + δ * z) / z :=
        div_le_div_of_nonneg_right (hgen z hz hne) hzq.le
      _ = α * (1 / (z:ℚ)) + δ := by field_simp
  · intro z hz he
    have hzq : (0:ℚ) < z := by exact_mod_cast hpos z hz
    calc
      w z / z ≤ C z / z := div_le_div_of_nonneg_right (hexc z hz he) hzq.le
      _ = α * (1 / (z:ℚ)) + δ + ((C z - α) / z - δ) := by ring

def exceptionCap (z : ℕ) : ℚ :=
  if z = 6841 then 4778129 / 4194304 else
  if z = 10321 then 4634946 / 4194304 else
  if z = 35311 then 4678976 / 4194304 else
  4802900 / 4194304

theorem sum_reserved {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card = 8) (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 23067)
    (h6841cap : w 6841 ≤ 4778129 / 4194304)
    (hgen : ∀ z ∈ S.erase 6841, z ≠ 212851 →
      w z ≤ 1059 / 1000 + (2000 / 10^10:ℚ) * z)
    (hexc : w 212851 ≤ 4802900 / 4194304) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ reservedPrimeBound := by
  have hcount : (S.erase 6841).card = 7 := by
    rw [Finset.card_erase_of_mem h6841, hcard]
  have hs := weighted_coefficient_sum (S.erase 6841) {212851} w exceptionCap
    (1059 / 1000) (2000 / 10^10) (4 / 23067 - 1 / 6841)
    (fun z hz => hpos z (Finset.mem_of_mem_erase hz)) (by norm_num)
    (erase_reciprocal_budget S _ h6841 hB)
    (by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [exceptionCap])
    (by intro z hz hn; exact hgen z hz (by simpa using hn))
    (by intro z hz he; simp only [Finset.mem_singleton] at he; subst z
        simpa [exceptionCap] using hexc)
  have hsplit := Finset.sum_erase_add S (fun z => w z / (z:ℚ)) h6841
  have hterm := div_le_div_of_nonneg_right h6841cap (by norm_num : (0:ℚ) ≤ 6841)
  simp only [Finset.sum_singleton, hcount, Nat.cast_ofNat] at hs
  norm_num [exceptionCap, reservedPrimeBound] at hs ⊢
  linarith

theorem sum_unreserved {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card = 8)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 23067)
    (hgen : ∀ z ∈ S, z ∉ ({10321,35311,212851}:Finset ℕ) →
      w z ≤ 1098 / 1000 + (1500 / 10^10:ℚ) * z)
    (hexc : ∀ z ∈ S, z ∈ ({10321,35311,212851}:Finset ℕ) → w z ≤ exceptionCap z) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ unreservedPrimeBound := by
  have hs := weighted_coefficient_sum S {10321,35311,212851} w exceptionCap
    (1098 / 1000) (1500 / 10^10) (4 / 23067) hpos (by norm_num) hB
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> norm_num [exceptionCap]) hgen hexc
  norm_num [hcard, exceptionCap, unreservedPrimeBound] at hs ⊢
  exact hs

theorem sum_many {S : Finset ℕ} {w : ℕ → ℚ}
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card ≤ 20)
    (hB : (∑ z ∈ S, 1 / (z:ℚ)) ≤ 4 / 25164)
    (hgen : ∀ z ∈ S, z ≠ 6841 → w z ≤ 1123 / 1000 + (1800 / 10^10:ℚ) * z)
    (hexc : w 6841 ≤ 4778129 / 4194304) :
    (∑ z ∈ S, w z / (z:ℚ)) ≤ manyPrimeBound := by
  have hs := weighted_coefficient_sum S {6841} w exceptionCap
    (1123 / 1000) (1800 / 10^10) (4 / 25164) hpos (by norm_num) hB
    (by intro z hz; simp only [Finset.mem_singleton] at hz; subst z; norm_num [exceptionCap])
    (by intro z hz hn; exact hgen z hz (by simpa using hn))
    (by intro z hz he; simp only [Finset.mem_singleton] at he; subst z
        simpa [exceptionCap] using hexc)
  have hcount : (S.card:ℚ) ≤ 20 := by exact_mod_cast hcard
  norm_num [exceptionCap, manyPrimeBound] at hs ⊢
  linarith

end E1052ThickAggregation

-- Component: root/Balance.lean
open scoped BigOperators

namespace E1052ThickBalance

/-- The exact rational abundance identity from the registered natural-number
balance equation. This follows the algebra in ancestor `Erdos1052C7.masterT`. -/
theorem abundance_identity {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p)) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) *
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 2 := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hprod : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * (∏ p ∈ P, ((p : ℚ) + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hE
    push_cast at h
    exact h
  have he : (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpq : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp
  have hpow : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [he]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem binary_abundance {m : ℕ} (hm : 48 ≤ m) :
    1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 48 := by
  have h := one_div_le_one_div_of_le (show (0 : ℚ) < (2 : ℚ) ^ 48 by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm)
  linarith

/-- Combine exact abundance with the leaf product bound, without expanding
large rational divisions in the main theorem. -/
theorem scaled_leaf_bound {m K K' : ℕ} {P : Finset ℕ} {F C W D : ℚ}
    (hP : ∀ p ∈ P, 0 < p) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (hm : 48 ≤ m) (hC : (K' : ℚ) / K ≤ C) (hC0 : 0 ≤ C)
    (hF : (∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D) ≤ F)
    (hD : D < 1) (hW : (1 + 1 / (2 : ℚ) ^ 48) * C * F ≤ W) :
    2 * (1 - D) ≤ W := by
  have hEq := abundance_identity hP hK hE
  have hbin := binary_abundance hm
  have hk0 : (0 : ℚ) ≤ (K' : ℚ) / K := by positivity
  have hprele : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤
      (1 + 1 / (2 : ℚ) ^ 48) * C :=
    mul_le_mul hbin hC hk0 (by positivity)
  have hprod0 : (0 : ℚ) ≤ (∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D) := by
    apply mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
    linarith
  have hmult := mul_le_mul hprele hF hprod0 (mul_nonneg (by positivity) hC0)
  calc
    2 * (1 - D) = ((1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K)) *
        ((∏ p ∈ P, (1 + 1 / (p : ℚ))) * (1 - D)) := by rw [← mul_assoc, hEq]
    _ ≤ (1 + 1 / (2 : ℚ) ^ 48) * C * F := hmult
    _ ≤ W := hW

end E1052ThickBalance

-- Component: lean/GenericFinish.body
namespace E1052ThickFinish

open scoped BigOperators
open E1052ThickPaths E1052ThickMersenne E1052ThickAggregation

/-- Finish the abundance contradiction from the physical branch data and
the certified terminal bounds, uniformly in the three budget cases. -/
theorem generic_finish {mode : Mode} {f : Flags} {P S : Finset ℕ}
    {m K K' : ℕ} {Q : ℚ}
    (B : BranchFacts mode f P S) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (hm : 48 ≤ m)
    (hC : (K' : ℚ) / K ≤ 1/(1-budgetReciprocal mode/lower mode))
    (hRecip : (∑ z ∈ S, 1/(z:ℚ)) ≤ budgetReciprocal mode)
    (hQ : (∑ z ∈ S, E1052ThickNonMersenne.weight z/(z:ℚ)) ≤ Q)
    (hSmall : terminalBound (lower mode) (budgetReciprocal mode) Q < threshold mode)
    (hCompatible : ¬ (f.at7927 = true ∧ f.at37657 = true))
    (tailBound : ∀ (n : ℕ) (T : Finset ℕ) (a : ℕ), T.card = n → 4 ≤ a →
      (∀ q ∈ T, a ≤ q) → (∀ q ∈ T, ∀ q' ∈ T, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ T, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3)) :
    False := by
  let D := terminalBound (lower mode) (budgetReciprocal mode) Q
  have hD : D < threshold mode := hSmall
  have ht : threshold mode < 1 := by cases mode <;> norm_num [threshold]
  have hD1 : D < 1 := hD.trans ht
  have hL : 5777 ≤ lower mode := by cases mode <;> decide
  have hLq : (5777:ℚ) ≤ lower mode := by exact_mod_cast hL
  have hB1 : budgetReciprocal mode < 1 := by cases mode <;> norm_num [budgetReciprocal]
  have hC0 : (0:ℚ) ≤ 1/(1-budgetReciprocal mode/lower mode) := by
    cases mode <;> norm_num [budgetReciprocal,lower]
  have hKnown : ({3,5,7,19,31,223,991,1783}:Finset ℕ) ⊆ P := B.known_mem
  have hCover (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hd : r ∣ q+1) : r ∈ P ∨ r ∈ S :=
    (B.cover q hq r hr hd).resolve_left hr2
  have hSum (T : Finset ℕ) (hTP : T ⊆ P)
      (hT : ∀ q ∈ T, Terminal P q ∧ ordCompl[2] (q+1) ≠ 1) :
      (∑ q ∈ T, E1052ThickNonMersenne.increment q) ≤ D := by
    apply (E1052ThickNonMersenne.terminal_sum_le B.prime hKnown B.unique hCover hL
      B.lower_le hRecip hB1 hTP hT).trans
    dsimp [D,terminalBound]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hQ _)
      (div_nonneg (by positivity) (by linarith))
  have hForest := forest_majorant B.prime B.unique (fun r => ordCompl[2] (r+1)=1)
    (terminalWeight mode f) E1052ThickNonMersenne.increment (mersenneWeight mode f) D
    (mersenne_path_le B) (E1052ThickNonMersenne.path_le B.prime hKnown B.unique hCover hL B.lower_le)
    (fun r hr _ _ => E1052ThickNonMersenne.increment_nonneg (B.prime r hr).1.two_le)
    (mersenne_product_le B tailBound) hSum hD1
  have hScaled : 2*(1-D) ≤ E1052ThickMersenne.weight mode f :=
    E1052ThickBalance.scaled_leaf_bound (fun p hp => (B.prime p hp).1.pos)
      hK hE hm hC hC0 hForest hD1 (le_refl _)
  exact abundance_contradiction (A := 2) (le_refl _) hScaled
    (weights_certified mode f hCompatible) hD ht

end E1052ThickFinish

-- Component: root/RegisteredSetup.body
namespace E1052ThickSetup

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All structural inputs are extracted from the actual registered ancestors.
The square-kernel factor bound remains available separately from the path
estimates, so no assumption about the sizes of individual prime exponents is
needed. -/
structure PhysicalData (n : ℕ) (S : Finset ℕ) where
  P : Finset ℕ
  K : ℕ
  K' : ℕ
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  mem_iff : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
  kernel : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ S
  kernel_pos : 0 < K
  kernel_le : K ≤ K'
  kernel_ratio : (K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ)^2)
  balance : (2 ^ padicValNat 2 n + 1) * K' * (∏ p ∈ P, (p + 1)) =
    2 ^ (padicValNat 2 n + 1) * K * (∏ p ∈ P, p)
  cover : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q + 1 → r ∈ P ∨ r ∈ S
  unique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q
  square : ∀ q ∈ P, ∀ r ∈ P, ¬ r^2 ∣ q + 1
  known_mem : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P
  gap : ∀ p ∈ P, p < 1899 → p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ)

theorem physical_data {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hAdm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hSmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) : Nonempty (PhysicalData n S) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  obtain ⟨K, K', P, hP, hK, hKK, hKr, hE, hMem⟩ := setup7 h hS h2
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hAdm z hz⟩
  have hKpos : 0 < K := K_pos hN hK
  obtain ⟨hCover, _, hUnique, _, _, hSquare, _, _⟩ := facts hP hK hE
  have hCover' : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q + 1 → r ∈ P ∨ r ∈ S := by
    intro q hq r hr hr2 hd
    by_cases hs : r ∈ S
    · exact Or.inr hs
    · exact Or.inl (hCover r hr hr2 hs q hq hd)
  have hUnique' : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q := by
    intro r hr p hp q hq hd hd'
    obtain ⟨hrp, hr2, _, hrS⟩ := (hMem r).mp hr
    exact hUnique r hrp hr2 hrS p hp q hq hd hd'
  have hSquare' : ∀ q ∈ P, ∀ r ∈ P, ¬ r^2 ∣ q + 1 := by
    intro q hq r hr
    obtain ⟨hrp, hr2, _, hrS⟩ := (hMem r).mp hr
    simpa only [pow_two] using hSquare r hrp hr2 hrS q hq
  exact ⟨{
    P := P, K := K, K' := K', prime := hP, mem_iff := hMem,
    kernel := hK, kernel_pos := hKpos, kernel_le := hKK, kernel_ratio := hKr,
    balance := hE, cover := hCover', unique := hUnique', square := hSquare',
    known_mem := known_simple hMem hFloor h3 h5 h7 h19 h31 h223 h991 h1783,
    gap := physical_gap hMem hSmall }⟩

end E1052ThickSetup

-- Component: root/BranchAdapter.body
namespace E1052ThickSetup

open E1052ThickMersenne

def flagsFor (P : Finset ℕ) : Flags where
  at7927 := decide (7927 ∈ P)
  at37657 := decide (37657 ∈ P)
  at8191 := decide (8191 ∈ P)
  at16381 := decide (16381 ∈ P)

theorem branch_facts {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S) (mode : Mode)
    (hFloor : ∀ r ∈ S, lower mode ≤ r)
    (hOther : ∀ r ∈ S, (mode ≠ .reserved ∨ r ≠ 6841) → otherLower mode ≤ r) :
    BranchFacts mode (flagsFor D.P) D.P S := by
  refine {
    prime := D.prime, unique := D.unique,
    gap := ?_, known_mem := ?_, cover := ?_, square := D.square,
    lower_le := hFloor, other_le := hOther,
    bit7927 := ?_, bit37657 := ?_, bit8191 := ?_, bit16381 := ?_ }
  · simpa only [known] using D.gap
  · simpa only [known] using D.known_mem
  · intro q hq r hr hd
    by_cases he : r = 2
    · exact Or.inl he
    · exact Or.inr (D.cover q hq r hr he hd)
  all_goals simp [flagsFor]

theorem flags_compatible {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S) :
    ¬ ((flagsFor D.P).at7927 = true ∧ (flagsFor D.P).at37657 = true) := by
  rintro ⟨h1, h2⟩
  have h7927 : 7927 ∈ D.P := by simpa [flagsFor] using h1
  have h37657 : 37657 ∈ D.P := by simpa [flagsFor] using h2
  have he := D.unique 991 (D.known_mem (by decide)) 7927 h7927 37657 h37657
    (by decide) (by decide)
  norm_num at he

theorem repeated_factor_cap {n : ℕ} {S : Finset ℕ} (D : PhysicalData n S)
    (L : ℕ) (B : ℚ) (hL : 0 < L) (hFloor : ∀ r ∈ S, L ≤ r)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ B) (hSmall : B / L < 1) :
    (D.K' : ℚ) / D.K ≤ 1 / (1 - B / L) := by
  apply D.kernel_ratio.trans
  exact E1052ThickBudget.nonsimple_abundance S L B (fun _ => 2) hL hFloor
    (fun _ _ => le_refl _) hB hSmall

end E1052ThickSetup

-- Component: root/KernelWeightBounds.body
namespace E1052ThickAggregation

open E1052ThickFiber
open E1052ThickNonMersenne

theorem effective_exception_bound {z : ℕ}
    (hz : z ∈ ({6841, 10321, 35311, 212851} : Finset ℕ)) :
    weight z ≤ exceptionCap z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · change (primeWeight 6841 : ℚ) / 4194304 ≤ 4778129 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_6841) (by norm_num)
  · change (primeWeight 10321 : ℚ) / 4194304 ≤ 4634946 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_10321) (by norm_num)
  · change (primeWeight 35311 : ℚ) / 4194304 ≤ 4678976 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_35311) (by norm_num)
  · change (primeWeight 212851 : ℚ) / 4194304 ≤ 4802900 / 4194304
    exact div_le_div_of_nonneg_right (by exact_mod_cast weight_212851) (by norm_num)

theorem effective_reserved {z : ℕ} (hp : z.Prime) (hlo : 36724 ≤ z)
    (hne : z ≠ 212851) : weight z ≤ 1059 / 1000 + (2000 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using weight_reserved hp hlo hsmall hne
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem effective_unreserved {z : ℕ} (hp : z.Prime) (hlo : 5777 ≤ z)
    (h6841 : z ≠ 6841) (h10321 : z ≠ 10321) (h35311 : z ≠ 35311) (h212851 : z ≠ 212851) :
    weight z ≤ 1098 / 1000 + (1500 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using
      weight_unreserved hp hlo hsmall h6841 h10321 h35311 h212851
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem effective_many {z : ℕ} (hp : z.Prime) (hlo : 6302 ≤ z)
    (hne : z ≠ 6841) : weight z ≤ 1123 / 1000 + (1800 / 10^10 : ℚ) * z := by
  by_cases hsmall : z ≤ 2000000
  · simpa only [weight, if_pos hsmall] using weight_many hp hlo hsmall hne
  · rw [weight, if_neg hsmall]
    have hzq : (2000000 : ℚ) < z := by exact_mod_cast Nat.lt_of_not_ge hsmall
    norm_num
    linarith only [hzq]

theorem kernel_weight_reserved {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hcard : S.card = 8) (h6841 : 6841 ∈ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ reservedPrimeBound := by
  apply sum_reserved (fun z hz => (hPrime z hz).pos) hcard h6841 hB
  · simpa [exceptionCap] using
      effective_exception_bound (z := 6841) (by decide)
  · intro z hz hne
    have hzS := Finset.mem_of_mem_erase hz
    exact effective_reserved (hPrime z hzS)
      (reserved_floor h6841 hB hzS (Finset.ne_of_mem_erase hz) (hPrime z hzS).pos) hne
  · simpa only [exceptionCap, if_neg (by decide : (212851 : ℕ) ≠ 6841),
      if_neg (by decide : (212851 : ℕ) ≠ 10321), if_neg (by decide : (212851 : ℕ) ≠ 35311)] using
      effective_exception_bound (z := 212851) (by decide)

theorem kernel_weight_unreserved {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hFloor : ∀ z ∈ S, 5777 ≤ z)
    (hcard : S.card = 8) (h6841 : 6841 ∉ S)
    (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 23067) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ unreservedPrimeBound := by
  apply sum_unreserved (fun z hz => (hPrime z hz).pos) hcard hB
  · intro z hz hne
    have hz6841 : z ≠ 6841 := fun he => h6841 (he ▸ hz)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    exact effective_unreserved (hPrime z hz) (hFloor z hz) hz6841 hne.1 hne.2.1 hne.2.2
  · intro z hz he
    exact effective_exception_bound (Finset.mem_insert_of_mem he)

theorem kernel_weight_many {S : Finset ℕ}
    (hPrime : ∀ z ∈ S, z.Prime) (hFloor : ∀ z ∈ S, 6302 ≤ z)
    (hcard : S.card ≤ 20) (hB : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4 / 25164) :
    (∑ z ∈ S, weight z / (z : ℚ)) ≤ manyPrimeBound := by
  apply sum_many (fun z hz => (hPrime z hz).pos) hcard hB
  · intro z hz hne
    exact effective_many (hPrime z hz) (hFloor z hz) hne
  · simpa [exceptionCap] using
      effective_exception_bound (z := 6841) (by decide)

end E1052ThickAggregation

-- Component: root/FinalSolution.body
open E1052ThickSetup E1052ThickBudget E1052ThickAggregation E1052ThickMersenne
open E1052ThickFinish

theorem DirectSevenBound.physical :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → S.card ≤ 20 → S.card ≤ 7 := by
  intro n hn S hS hAdm hFat h3 h5 h7 h19 h31 hSmall h223 h991 h1783 ha h20
  by_contra hnot
  have h8 : 8 ≤ S.card := Nat.lt_of_not_ge hnot
  have hPrime : ∀ z ∈ S, z.Prime := fun z hz => ((hS z).mp hz).1
  obtain ⟨hFloor8, hBudget8⟩ := uniform_eight S (fun z hz => (hAdm z hz).2) hFat h8
  obtain ⟨D⟩ := physical_data hn hS hAdm hFloor8 h3 h5 h7 h19 h31 hSmall
    h223 h991 h1783 ha
  have hCompat := flags_compatible D
  by_cases hcard : S.card = 8
  · by_cases h6841 : 6841 ∈ S
    · have hOther : ∀ r ∈ S, (Mode.reserved ≠ Mode.reserved ∨ r ≠ 6841) →
          otherLower .reserved ≤ r := by
        intro r hr hh
        rcases hh with hbad | hne
        · exact False.elim (hbad rfl)
        · exact reserved_floor h6841 hBudget8 hr hne (hPrime r hr).pos
      have hBranch := branch_facts D .reserved hFloor8 hOther
      have hC := repeated_factor_cap D 5777 (4 / 23067) (by decide)
        hFloor8 hBudget8 (by norm_num)
      have hQ := kernel_weight_reserved hPrime hcard h6841 hBudget8
      apply generic_finish hBranch D.kernel_pos D.balance ha
        (by convert hC using 1 ; norm_num [budgetReciprocal, lower])
        (by convert hBudget8 using 1 ; norm_num [budgetReciprocal]) hQ
        (by convert reserved_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
    · have hBranch := branch_facts D .low hFloor8
        (fun r hr _ => hFloor8 r hr)
      have hC := repeated_factor_cap D 5777 (4 / 23067) (by decide)
        hFloor8 hBudget8 (by norm_num)
      have hQ := kernel_weight_unreserved hPrime hFloor8 hcard h6841 hBudget8
      apply generic_finish hBranch D.kernel_pos D.balance ha
        (by convert hC using 1 ; norm_num [budgetReciprocal, lower])
        (by convert hBudget8 using 1 ; norm_num [budgetReciprocal]) hQ
        (by convert unreserved_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound
  · have h9 : 9 ≤ S.card := by
      clear * - h8 hcard
      omega
    obtain ⟨hFloor9, hBudget9⟩ := uniform_nine S (fun z hz => (hAdm z hz).2) hFat h9
    have hBranch := branch_facts D .high hFloor9
      (fun r hr _ => hFloor9 r hr)
    have hC := repeated_factor_cap D 6302 (4 / 25164) (by decide)
      hFloor9 hBudget9 (by norm_num)
    have hQ := kernel_weight_many hPrime hFloor9 h20 hBudget9
    apply generic_finish hBranch D.kernel_pos D.balance ha
      (by convert hC using 1 ; norm_num [budgetReciprocal, lower])
      (by convert hBudget9 using 1 ; norm_num [budgetReciprocal]) hQ
      (by convert many_numeric using 1 <;> norm_num [lower, budgetReciprocal, threshold]) hCompat
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.tail_bound

/-
# Index-six direct-seed sieve

The odd-part transfer proof is copied from @overhex's PR #70377,
head 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e, `LowerDirectOrder.neg_one_at_odd_part`.
That contributor credits #65535 for the order method and the canonical #57115
analytic parent. The new finite index-six rows below impose Odd u and 3∤u;
the exact membership and additional odd-divisor transfers are independent
kernel-checked arithmetic. They assert no physical or uniform exponent bound.
-/
namespace DirectSixSieve

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]


set_option maxRecDepth 10000 in
private theorem allRows : ∀ i : Fin 2188,
    let j := i.val
    let q := 128*j+1
    let v := j / j.gcd (6^12)
    j < 2188 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 64*v*(2*(6^12)) ∧
      (q ∣ 2^(64*v)+1 → q ∈ ({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ)) := by decide +kernel

private theorem table {j : ℕ} (hj : j < 2188) :
    let q := 128*j+1
    let v := j / j.gcd (6^12)
    j < 2188 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 64*v*(2*(6^12)) ∧
      (q ∣ 2^(64*v)+1 → q ∈ ({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ)) := by
  exact allRows ⟨j,hj⟩

/-- All direct seed primes below280000 at index six when the odd cofactor avoids3. -/
theorem menu_six {q u : ℕ} (hq : q.Prime) (hgt : 2 < q) (hcut : q < 280000)
    (hu : Odd u) (h3 : ¬3∣u) (hd : q∣2^(64*u)+1) :
    q ∈ ({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ) := by
  have hd' : q ∣ (2^u)^(2^6)+1 := by simpa [←pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq (by omega) hd'
  norm_num at hj
  have he : q=128*j+1 := by omega
  have hlt : j<2188 := by omega
  have hj0 : j≠0 := by omega
  have hr := table hlt hlt hj0
  rw [←he] at hr
  obtain ⟨hv,hm,hmem⟩ := hr
  have hc : u.Coprime (6^12) := by
    apply Nat.Coprime.pow_right
    change u.Coprime (2*3)
    exact (Nat.coprime_two_right.mpr hu).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  exact hmem (neg_one_at_odd_part hq hgt hu ⟨(j / j.gcd (6^12))/2,by omega⟩ hm hc hd)

private theorem required_prime_divisor {q d u : ℕ} (hq : q.Prime) (hgt : 2<q)
    (hdp : d.Prime) (hu : Odd u) (hd : q∣2^(64*u)+1)
    (v : ℕ) (hv : Odd v) (hm : q-1 ∣ 64*v*(2*((2*d)^12)))
    (hn : ¬q∣2^(64*v)+1) : d∣u := by
  by_contra hnD
  apply hn
  have hc : u.Coprime ((2*d)^12) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_two_right.mpr hu).mul_right
      (hdp.coprime_iff_not_dvd.mpr hnD).symm
  exact neg_one_at_odd_part hq hgt hu hv hm hc hd

theorem seed_3329 {u : ℕ} (hu : Odd u) (hd : 3329∣2^(64*u)+1) : 13∣u := by
  exact required_prime_divisor (q:=3329) (d:=13) (by norm_num) (by decide)
    (by norm_num) hu hd 1 (by decide) (by decide) (by decide +kernel)

theorem seed_23297 {u : ℕ} (hu : Odd u) (hd : 23297∣2^(64*u)+1) : 13∣u := by
  exact required_prime_divisor (q:=23297) (d:=13) (by norm_num) (by decide)
    (by norm_num) hu hd 7 (by decide) (by decide) (by decide +kernel)

theorem seed_232961 {u : ℕ} (hu : Odd u) (hd : 232961∣2^(64*u)+1) : 13∣u := by
  exact required_prime_divisor (q:=232961) (d:=13) (by norm_num) (by decide)
    (by norm_num) hu hd 35 (by decide) (by decide) (by decide +kernel)

theorem seed_7937 {u : ℕ} (hu : Odd u) (hd : 7937∣2^(64*u)+1) : 31∣u := by
  exact required_prime_divisor (q:=7937) (d:=31) (by norm_num) (by decide)
    (by norm_num) hu hd 1 (by decide) (by decide) (by decide +kernel)

theorem seed_11777 {u : ℕ} (hu : Odd u) (hd : 11777∣2^(64*u)+1) : 23∣u := by
  exact required_prime_divisor (q:=11777) (d:=23) (by norm_num) (by decide)
    (by norm_num) hu hd 1 (by decide) (by decide) (by decide +kernel)

theorem seed_264961 {u : ℕ} (hu : Odd u) (hd : 264961∣2^(64*u)+1) : 23∣u := by
  exact required_prime_divisor (q:=264961) (d:=23) (by norm_num) (by decide)
    (by norm_num) hu hd 45 (by decide) (by decide) (by decide +kernel)

theorem seed_14081_5 {u : ℕ} (hu : Odd u) (hd : 14081∣2^(64*u)+1) : 5∣u := by
  exact required_prime_divisor (q:=14081) (d:=5) (by norm_num) (by decide)
    (by norm_num) hu hd 11 (by decide) (by decide) (by decide +kernel)

theorem seed_14081_11 {u : ℕ} (hu : Odd u) (hd : 14081∣2^(64*u)+1) : 11∣u := by
  exact required_prime_divisor (q:=14081) (d:=11) (by norm_num) (by decide)
    (by norm_num) hu hd 5 (by decide) (by decide) (by decide +kernel)

theorem seed_14081 {u : ℕ} (hu : Odd u) (hd : 14081∣2^(64*u)+1) : 55∣u := by
  exact (by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd
    (seed_14081_5 hu hd) (seed_14081_11 hu hd)

end DirectSixSieve

/-
A new index-six exclusion in the direct-seed branch of #57115.H1.
The seed-repeat and forced-274177 inputs are @overhex's public #70377,
pin 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e (CompetingAudit).
The residue-two divisor existence and admissibility machinery are registered
@adammcarter ancestors. The partial-product comparison is copied unchanged
from our earlier PartialAdmissibility.lean, itself based on admissible_of_subset.
The new argument uses two coprime complementary factors; it does not assert
primality of either large factor and uses only ordinary kernel computation.
-/

namespace DirectSixClosure

theorem partial_product_le {S Q : Finset ℕ} {h : ℕ}
    (hQ : Q ⊆ S) (hh : h ≤ S.card)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z) :
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
  have hc : (h : ℚ) ≤ S.card := by exact_mod_cast hh
  calc
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ))))
        ≤ ∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hQ (fun z hz => ?_) (fun z hz _ => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z hz
        rw [le_div_iff₀ (by linarith)]
        have : (0 : ℚ) ≤ S.card := by positivity
        linarith


theorem pair_card_le_three {S : Finset ℕ}
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h3329 : 3329 ∈ S) (h274 : 274177 ∈ S) : S.card ≤ 3 := by
  by_contra h
  have hh : 4 ≤ S.card := by omega
  have hQ : ({3329,274177} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (partial_product_le hQ hh hfloor).trans hfat
  norm_num at hb

theorem triple_card_le_five {S : Finset ℕ}
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h7937 : 7937 ∈ S) (h11777 : 11777 ∈ S) (h274 : 274177 ∈ S) : S.card ≤ 5 := by
  by_contra h
  have hh : 6 ≤ S.card := by omega
  have hQ : ({7937,11777,274177} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hb := (partial_product_le hQ hh hfloor).trans hfat
  norm_num at hb

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

/-- Four distinct repeated primes are forced when the odd cofactor is divisible by 13. -/
theorem thirteen_four_members {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h13 : 13 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(64*u)+1 → p∈S)
    (h274 : 274177 ∈ S) : 3329 ∈ S ∧ 4 ≤ S.card := by
  let A : ℕ := 67280421310721
  let R : ℕ := ((2^832+1)/(2^64+1))/3329
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 A (by decide +kernel)
  obtain ⟨s,hps,hs,hs3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 R (by decide +kernel)
  have hr5 : 5 < r := by
    have ne2 : r ≠ 2 := fun he => (by decide +kernel : ¬2 ∣ A) (he ▸ hr)
    have ne5 : r ≠ 5 := fun he => (by decide +kernel : ¬5 ∣ A) (he ▸ hr)
    have := hpr.two_le
    omega
  have hs5 : 5 < s := by
    have ne2 : s ≠ 2 := fun he => (by decide +kernel : ¬2 ∣ R) (he ▸ hs)
    have ne5 : s ≠ 5 := fun he => (by decide +kernel : ¬5 ∣ R) (he ▸ hs)
    have := hps.two_le
    omega
  obtain ⟨v,hv⟩ := h13
  have hodd : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hD : 2^832+1 ∣ 2^(64*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact odd_lift hodd
  have h3329 : 3329 ∈ S := rep _ (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 3329 ∣ 2^832+1).trans hD)
  have hrS : r ∈ S := rep r hpr hr5 hr3
    (hr.trans ((by decide +kernel : A ∣ 2^64+1).trans (odd_lift hu)))
  have hsS : s ∈ S := rep s hps hs5 hs3
    (hs.trans ((by decide +kernel : R ∣ 2^832+1).trans hD))
  have hr3329 : r ≠ 3329 := by rintro rfl; exact (by decide +kernel : ¬3329 ∣ A) hr
  have hr274 : r ≠ 274177 := by rintro rfl; exact (by decide +kernel : ¬274177 ∣ A) hr
  have hs3329 : s ≠ 3329 := by rintro rfl; exact (by decide +kernel : ¬3329 ∣ R) hs
  have hs274 : s ≠ 274177 := by rintro rfl; exact (by decide +kernel : ¬274177 ∣ R) hs
  have hrs : r ≠ s := by
    rintro rfl
    have hg := Nat.dvd_gcd hr hs
    rw [show A.gcd R = 1 by decide +kernel] at hg
    exact hpr.not_dvd_one hg
  refine ⟨h3329, ?_⟩
  have hsub : ({r,s,3329,274177} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simpa [hrs,hr3329,hr274,hs3329,hs274] using hc

/-- The pure index-six branch excludes 13 from the odd cofactor. -/
theorem not_thirteen {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (pure : ∀ q ∈ S, q < 280000 → q ∣ 2^padicValNat 2 n+1)
    (ha : padicValNat 2 n = 64*u) (hu : Odd u) : ¬13 ∣ u := by
  intro h13
  have floor : ∀ z ∈ S, 2100 ≤ z :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [ha] at rep
  have h274 := (DirectIndexSix.forced_274177 hn hS (fun z hz => (hadm z hz).1)
    h19 h48 pure ha hu).2
  obtain ⟨h3329,hfour⟩ := thirteen_four_members hu h13 rep h274
  have hthree := pair_card_le_three (fun z hz => (hadm z hz).2) hfat h3329 h274
  omega

end DirectSixClosure

/- Explicit seed divisors used to reserve repeated-prime slots in the
index-six residual of @overhex's #70377. All arithmetic is kernel-certified. -/
namespace DirectSixPartners

theorem prime_large : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 67280421310721-1=2^8*5*47*373*2998279 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 47)).mp h
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 373)).mp h
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2998279)).mp h
    subst r
    reduce_mod_char
    decide

theorem seed_lift {u d q : ℕ} (hu : Odd u) (hd : d∣u)
    (hq : q∣2^(64*d)+1) : q∣2^(64*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(64*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact hq.trans hl

theorem large_seed (u : ℕ) (hu : Odd u) : 67280421310721∣2^(64*u)+1 := by
  exact seed_lift hu (one_dvd u) (by decide : 67280421310721∣2^(64*1)+1)

theorem partner_286721 {u : ℕ} (hu : Odd u) (hd : 55∣u) :
    Nat.Prime 286721 ∧ 286721%3=2 ∧ 286721∣2^(64*u)+1 := by
  refine ⟨by norm_num,by decide,seed_lift hu hd ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ 286721).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

theorem partner_4829441 {u : ℕ} (hu : Odd u) (hd : 55∣u) :
    Nat.Prime 4829441 ∧ 4829441%3=2 ∧ 4829441∣2^(64*u)+1 := by
  refine ⟨by norm_num,by decide,seed_lift hu hd ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ 4829441).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

theorem seed_7937 {u : ℕ} (hu : Odd u) (hd : 31∣u) : 7937∣2^(64*u)+1 := by
  apply seed_lift hu hd
  apply (ZMod.natCast_eq_zero_iff _ 7937).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

theorem seed_11777 {u : ℕ} (hu : Odd u) (hd : 23∣u) : 11777∣2^(64*u)+1 := by
  apply seed_lift hu hd
  apply (ZMod.natCast_eq_zero_iff _ 11777).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char

end DirectSixPartners

/- Conditional finite-rate envelopes for the index-six branch of #70377.
The generic loss, slot, and reserve arguments are adapted from @overhex's
#70377; the constants and retained candidate sets here use the seven-slot
bound from #56972. Order-menu coverage and physical forcing are separate
premises. No unitary-perfect-number existence or full branch claim is made. -/
namespace DirectSixRates
open Finset


theorem product_loss (S : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ z ∈ S, 0 ≤ x z) :
    (∏ z ∈ S, (1+x z)) - 1 ≤ (∏ z ∈ S, (1+x z)) * ∑ z ∈ S, x z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₀ : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have h₁ := hx a (Finset.mem_insert_self ..)
    have hp : 0 ≤ ∏ z ∈ s, (1+x z) :=
      Finset.prod_nonneg (fun z hz => by linarith only [h₀ z hz])
    have hs : 0 ≤ ∑ z ∈ s, x z := Finset.sum_nonneg h₀
    have extra := mul_nonneg (mul_nonneg h₁ hp)
      (add_nonneg h₁ hs)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith only [ih h₀, extra]

/-- Linear upper bound on the discounted rate. -/
theorem linear_rate (S : Finset ℕ) (hcard : S.card ≤ 7) (hfloor : ∀ z ∈ S, 3329 ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    let d := fun z : ℕ => c/z-2/(3*(z:ℚ)-2)
    let w := fun z : ℕ => (1003/1000)*c/((z:ℚ)-1) - (if z%3=2 then d z else 0)
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - (∑ z ∈ S.filter (fun z => z%3=2), d z) ≤
      ∑ z ∈ S, w z := by
  intro c d w
  let x := fun z : ℕ => (1:ℚ)/((z:ℚ)-1)
  have floorQ (z : ℕ) (hz : z ∈ S) : (3329:ℚ) ≤ z := by exact_mod_cast hfloor z hz
  have hnon (z : ℕ) (hz : z ∈ S) : 0 ≤ x z :=
    div_nonneg zero_le_one (by linarith only [floorQ z hz])
  have bound (z : ℕ) (hz : z ∈ S) : x z ≤ 1/3328 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [floorQ z hz])
  have hprod : (∏ z ∈ S, (1+x z)) ≤ (1003:ℚ)/1000 := by
    calc
      _ ≤ ∏ _z ∈ S, (1+(1:ℚ)/3328) :=
        Finset.prod_le_prod (fun z hz => by linarith only [hnon z hz])
          (fun z hz => by linarith only [bound z hz])
      _ = (1+1/3328 : ℚ)^S.card := by simp
      _ ≤ (1+1/3328 : ℚ)^7 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ _ := by norm_num
  have eqprod : (∏ z ∈ S, (z:ℚ)/(z-1)) = ∏ z ∈ S, (1+x z) := by
    apply Finset.prod_congr rfl
    intro z hz
    have hn : (z:ℚ)-1 ≠ 0 := by linarith only [floorQ z hz]
    dsimp only [x]
    field_simp
    ring
  have hb := (product_loss S x hnon).trans
    (mul_le_mul_of_nonneg_right hprod (Finset.sum_nonneg hnon))
  rw [eqprod]
  simp only [w, Finset.sum_sub_distrib, Finset.sum_filter]
  apply sub_le_sub_right
  calc
    _ ≤ c*((1003/1000)*∑ z ∈ S, x z) := mul_le_mul_of_nonneg_left hb (by norm_num [c])
    _ = ∑ z ∈ S, (1003/1000)*c/((z:ℚ)-1) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [x]
      ring

/-- Pad the sum to k slots at rate m; only the positive excess on Q is charged. -/
theorem slots (S Q : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hc : S.card ≤ k) (hm : 0 ≤ m) (hout : ∀ z ∈ S, z ∉ Q → w z ≤ m) :
    ∑ z ∈ S, w z ≤ k*m + ∑ z ∈ Q, max (w z-m) 0 := by
  classical
  have h := Finset.sum_le_sum (s:=S) (g:=fun z => m +
    (if z∈Q then max (w z-m) 0 else 0)) (f:=w) (fun z hz => by
      split_ifs with h
      · linarith only [le_max_left (w z-m) (0:ℚ)]
      · linarith only [hout z hz h])
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_mem] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (S.card:ℚ) ≤ k) hm)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => le_max_right _ _)))

theorem tail_weight (z L : ℕ) (hL : 2 ≤ L) (hz : L ≤ z) :
    let c : ℚ := 4/3*(7866/7862)
    (1003/1000)*c/((z:ℚ)-1) - (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0) ≤
      (1003/1000)*c/((L:ℚ)-1) := by
  intro c
  have h₁ : (2:ℚ) ≤ L := by exact_mod_cast hL
  have h₂ : (L:ℚ) ≤ z := by exact_mod_cast hz
  have ht : (1003/1000)*c/((z:ℚ)-1) ≤ (1003/1000)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have hd : 2/(3*(z:ℚ)-2) ≤ c/z := by
    calc _ ≤ 1/(z:ℚ) := (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [c]) (by linarith)
  split_ifs <;> linarith

theorem reserve (S Q T : Finset ℕ) (w : ℕ → ℚ) (m : ℚ) (k : ℕ)
    (hT : T ⊆ S) (hc : (S \ T).card ≤ k) (hm : 0 ≤ m)
    (cover : ∀ z ∈ S, z < 280000 → z ∉ T → z ∈ Q)
    (tail : ∀ z : ℕ, 280000 ≤ z → w z ≤ m) :
    ∑ z ∈ S, w z ≤ (k*m + ∑ z ∈ Q, max (w z-m) 0) + ∑ z ∈ T, w z := by
  have h := slots (S \ T) Q w m k hc hm (by
    intro z hz hn
    apply tail
    by_contra! hl
    exact hn (cover z (Finset.mem_sdiff.mp hz).1 hl (Finset.mem_sdiff.mp hz).2))
  calc _ = (∑ z ∈ S \ T, w z) + ∑ z ∈ T, w z := (Finset.sum_sdiff hT).symm
       _ ≤ _ := add_le_add h (le_refl _)


def rate (S : Finset ℕ) : ℚ :=
  (4/3*(7866/7862))*((∏ z∈S, (z:ℚ)/((z:ℚ)-1))-1) -
    ∑ z∈S.filter (fun z => z%3=2), ((4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2))

def weight (z : ℕ) : ℚ := (1003/1000)*(4/3*(7866/7862))/((z:ℚ)-1) -
  (if z%3=2 then (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2) else 0)

theorem linear {S : Finset ℕ} (hc : S.card ≤ 7)
    (fl : ∀ z∈S, 3329 ≤ z) : rate S ≤ ∑ z∈S, weight z :=
  linear_rate S hc fl

theorem no_thirteen_thirtyone {S : Finset ℕ} (hc : S.card ≤ 7)
    (hT : ({274177} : Finset ℕ) ⊆ S)
    (cover : ∀ z∈S, z<280000 → z∉({274177} : Finset ℕ) →
      z∈({11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ)) :
    rate S < (176:ℚ)/1000000 := by
  have floor (z : ℕ) (hz : z∈S) : 3329 ≤ z := by
    by_cases ht : z∈({274177} : Finset ℕ)
    · simp only [Finset.mem_singleton] at ht
      omega
    by_cases hl : z<280000
    · have hm := cover z hz hl ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · omega
  have card : (S \ ({274177} : Finset ℕ)).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hT]
    norm_num
    omega
  have hb := reserve S ({11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ) ({274177} : Finset ℕ)
    weight (14/1000000) 6 hT card (by norm_num) cover (by
      intro z hz
      exact (tail_weight z 280000 (by decide) hz).trans (by norm_num))
  have hn : ((6:ℚ)*(14/1000000)+∑ z∈({11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ), max (weight z-14/1000000) 0)+
      (∑ z∈({274177} : Finset ℕ), weight z) < (176:ℚ)/1000000 := by
    norm_num [weight]
  exact ((linear (hc.trans (by decide)) floor).trans hb).trans_lt hn

theorem no_thirteen_twentythree_absent {S : Finset ℕ} (hc : S.card ≤ 7)
    (hT : ({274177} : Finset ℕ) ⊆ S)
    (cover : ∀ z∈S, z<280000 → z∉({274177} : Finset ℕ) →
      z∈({7937,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ)) :
    rate S < (176:ℚ)/1000000 := by
  have floor (z : ℕ) (hz : z∈S) : 3329 ≤ z := by
    by_cases ht : z∈({274177} : Finset ℕ)
    · simp only [Finset.mem_singleton] at ht
      omega
    by_cases hl : z<280000
    · have hm := cover z hz hl ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · omega
  have card : (S \ ({274177} : Finset ℕ)).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hT]
    norm_num
    omega
  have hb := reserve S ({7937,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ) ({274177} : Finset ℕ)
    weight (12/1000000) 6 hT card (by norm_num) cover (by
      intro z hz
      exact (tail_weight z 280000 (by decide) hz).trans (by norm_num))
  have hn : ((6:ℚ)*(12/1000000)+∑ z∈({7937,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ), max (weight z-12/1000000) 0)+
      (∑ z∈({274177} : Finset ℕ), weight z) < (176:ℚ)/1000000 := by
    norm_num [weight]
  exact ((linear (hc.trans (by decide)) floor).trans hb).trans_lt hn

theorem no_thirteen_twentythree_partners {S : Finset ℕ} (hc : S.card ≤ 7)
    (hT : ({274177,286721,4829441} : Finset ℕ) ⊆ S)
    (cover : ∀ z∈S, z<280000 → z∉({274177,286721,4829441} : Finset ℕ) →
      z∈({7937,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ)) :
    rate S < (176:ℚ)/1000000 := by
  have floor (z : ℕ) (hz : z∈S) : 3329 ≤ z := by
    by_cases ht : z∈({274177,286721,4829441} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
    by_cases hl : z<280000
    · have hm := cover z hz hl ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · omega
  have card : (S \ ({274177,286721,4829441} : Finset ℕ)).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hT]
    norm_num
    omega
  have hb := reserve S ({7937,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ) ({274177,286721,4829441} : Finset ℕ)
    weight (15/1000000) 4 hT card (by norm_num) cover (by
      intro z hz
      exact (tail_weight z 280000 (by decide) hz).trans (by norm_num))
  have hn : ((4:ℚ)*(15/1000000)+∑ z∈({7937,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ), max (weight z-15/1000000) 0)+
      (∑ z∈({274177,286721,4829441} : Finset ℕ), weight z) < (176:ℚ)/1000000 := by
    norm_num [weight]
  exact ((linear (hc.trans (by decide)) floor).trans hb).trans_lt hn

theorem seven_thirteen_forced {S : Finset ℕ} (hc : S.card ≤ 5)
    (hT : ({7937,11777,274177,67280421310721} : Finset ℕ) ⊆ S)
    (cover : ∀ z∈S, z<280000 → z∉({7937,11777,274177,67280421310721} : Finset ℕ) →
      z∈({40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ)) :
    rate S < (176:ℚ)/1000000 := by
  have floor (z : ℕ) (hz : z∈S) : 3329 ≤ z := by
    by_cases ht : z∈({7937,11777,274177,67280421310721} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
    by_cases hl : z<280000
    · have hm := cover z hz hl ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · omega
  have card : (S \ ({7937,11777,274177,67280421310721} : Finset ℕ)).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hT]
    norm_num
    omega
  have hb := reserve S ({40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ) ({7937,11777,274177,67280421310721} : Finset ℕ)
    weight (17/1000000) 1 hT card (by norm_num) cover (by
      intro z hz
      exact (tail_weight z 280000 (by decide) hz).trans (by norm_num))
  have hn : ((1:ℚ)*(17/1000000)+∑ z∈({40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ), max (weight z-17/1000000) 0)+
      (∑ z∈({7937,11777,274177,67280421310721} : Finset ℕ), weight z) < (176:ℚ)/1000000 := by
    norm_num [weight]
  exact ((linear (hc.trans (by decide)) floor).trans hb).trans_lt hn

end DirectSixRates

/- The finite-rate and forced-partner consequences of the index-six menu.
All statements are conditional on a seven-slot support and the strict rate
lower bound; actual unitary-perfect hypotheses are supplied separately. -/
namespace DirectSixForcing
open Finset
set_option maxRecDepth 8000 in
theorem thirteen_or_713 {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (hc : S.card ≤ 7) (h274 : 274177∈S)
    (menu : ∀ z∈S, z<280000 → z∈({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ))
    (pure : ∀ z∈S, z<280000 → z∣2^(64*u)+1)
    (rep : ∀ p, p.Prime → 5<p → p%3=2 → p∣2^(64*u)+1 → p∈S)
    (lo : (176:ℚ)/1000000 < DirectSixRates.rate S) : 13∣u ∨ 713∣u := by
  by_cases h13 : 13∣u
  · exact Or.inl h13
  have h3329 : 3329∉S := fun h => h13 (DirectSixSieve.seed_3329 hu (pure _ h (by decide)))
  have h23297 : 23297∉S := fun h => h13 (DirectSixSieve.seed_23297 hu (pure _ h (by decide)))
  have h232961 : 232961∉S := fun h => h13 (DirectSixSieve.seed_232961 hu (pure _ h (by decide)))
  have h31 : 31∣u := by
    by_contra hn
    have h7937 : 7937∉S := fun h => hn (DirectSixSieve.seed_7937 hu (pure _ h (by decide)))
    have hb := DirectSixRates.no_thirteen_thirtyone hc (by simpa only [Finset.singleton_subset_iff] using h274) (by
      intro z hz hl ht
      have hm := menu z hz hl
      have hn3329 : z≠3329 := fun he => h3329 (he ▸ hz)
      have hn23297 : z≠23297 := fun he => h23297 (he ▸ hz)
      have hn232961 : z≠232961 := fun he => h232961 (he ▸ hz)
      have hn7937 : z≠7937 := fun he => h7937 (he ▸ hz)
      have hf : z∉({3329,23297,232961,7937} : Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,hn3329,hn23297,hn232961,hn7937,or_false,not_false_eq_true]
      have inc : (({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ) \ {3329,23297,232961,7937}) ⊆ ({11777,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ) ∪ {274177} := by decide
      exact (Finset.mem_union.mp (inc (Finset.mem_sdiff.mpr ⟨hm,hf⟩))).resolve_right ht)
    exact (not_lt_of_ge hb.le) lo
  have h23 : 23∣u := by
    by_contra hn
    have h11777 : 11777∉S := fun h => hn (DirectSixSieve.seed_11777 hu (pure _ h (by decide)))
    have h264961 : 264961∉S := fun h => hn (DirectSixSieve.seed_264961 hu (pure _ h (by decide)))
    by_cases h14081 : 14081∈S
    · have h55 := DirectSixSieve.seed_14081 hu (pure _ h14081 (by decide))
      obtain ⟨pr1,mod1,sd1⟩ := DirectSixPartners.partner_286721 hu h55
      obtain ⟨pr2,mod2,sd2⟩ := DirectSixPartners.partner_4829441 hu h55
      have h286721 := rep _ pr1 (by decide) mod1 sd1
      have h4829441 := rep _ pr2 (by decide) mod2 sd2
      have sub : ({274177,286721,4829441} : Finset ℕ) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> assumption
      have hb := DirectSixRates.no_thirteen_twentythree_partners hc sub (by
        intro z hz hl ht
        have hm := menu z hz hl
        have hn3329 : z≠3329 := fun he => h3329 (he ▸ hz)
        have hn23297 : z≠23297 := fun he => h23297 (he ▸ hz)
        have hn232961 : z≠232961 := fun he => h232961 (he ▸ hz)
        have hn11777 : z≠11777 := fun he => h11777 (he ▸ hz)
        have hn264961 : z≠264961 := fun he => h264961 (he ▸ hz)
        have hf : z∉({3329,23297,232961,11777,264961} : Finset ℕ) := by
          simp only [Finset.mem_insert,Finset.mem_singleton,hn3329,hn23297,hn232961,hn11777,hn264961,or_false,not_false_eq_true]
        have inc : (({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ) \ {3329,23297,232961,11777,264961}) ⊆ ({7937,14081,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ) ∪ {274177,286721,4829441} := by decide
        exact (Finset.mem_union.mp (inc (Finset.mem_sdiff.mpr ⟨hm,hf⟩))).resolve_right ht)
      exact (not_lt_of_ge hb.le) lo
    · have hb := DirectSixRates.no_thirteen_twentythree_absent hc (by simpa only [Finset.singleton_subset_iff] using h274) (by
        intro z hz hl ht
        have hm := menu z hz hl
        have hn3329 : z≠3329 := fun he => h3329 (he ▸ hz)
        have hn23297 : z≠23297 := fun he => h23297 (he ▸ hz)
        have hn232961 : z≠232961 := fun he => h232961 (he ▸ hz)
        have hn11777 : z≠11777 := fun he => h11777 (he ▸ hz)
        have hn264961 : z≠264961 := fun he => h264961 (he ▸ hz)
        have hn14081 : z≠14081 := fun he => h14081 (he ▸ hz)
        have hf : z∉({3329,23297,232961,11777,264961,14081} : Finset ℕ) := by
          simp only [Finset.mem_insert,Finset.mem_singleton,hn3329,hn23297,hn232961,hn11777,hn264961,hn14081,or_false,not_false_eq_true]
        have inc : (({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ) \ {3329,23297,232961,11777,264961,14081}) ⊆ ({7937,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,269057,275201,275969} : Finset ℕ) ∪ {274177} := by decide
        exact (Finset.mem_union.mp (inc (Finset.mem_sdiff.mpr ⟨hm,hf⟩))).resolve_right ht)
      exact (not_lt_of_ge hb.le) lo
  exact Or.inr ((by decide : Nat.Coprime 23 31).mul_dvd_of_dvd_of_dvd h23 h31)

set_option maxRecDepth 8000 in
theorem case713_impossible {S : Finset ℕ} {u : ℕ} (hu : Odd u)
    (_hc : S.card ≤ 7) (h274 : 274177∈S)
    (menu : ∀ z∈S, z<280000 → z∈({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ))
    (pure : ∀ z∈S, z<280000 → z∣2^(64*u)+1)
    (rep : ∀ p, p.Prime → 5<p → p%3=2 → p∣2^(64*u)+1 → p∈S)
    (lo : (176:ℚ)/1000000 < DirectSixRates.rate S) (h13 : ¬13∣u) (h713 : 713∣u) (hfive : S.card≤5) : False := by
  have h3329 : 3329∉S := fun h => h13 (DirectSixSieve.seed_3329 hu (pure _ h (by decide)))
  have h23297 : 23297∉S := fun h => h13 (DirectSixSieve.seed_23297 hu (pure _ h (by decide)))
  have h232961 : 232961∉S := fun h => h13 (DirectSixSieve.seed_232961 hu (pure _ h (by decide)))
  have h31 : 31∣u := (by decide : 31∣713).trans h713
  have h23 : 23∣u := (by decide : 23∣713).trans h713
  have h7937 := rep 7937 (by norm_num) (by decide) (by decide) (DirectSixPartners.seed_7937 hu h31)
  have h11777 := rep 11777 (by norm_num) (by decide) (by decide) (DirectSixPartners.seed_11777 hu h23)
  have hA := rep 67280421310721 DirectSixPartners.prime_large (by decide) (by decide)
    (DirectSixPartners.large_seed u hu)
  have h14081 : 14081∉S := by
    intro h
    have h55 := DirectSixSieve.seed_14081 hu (pure _ h (by decide))
    obtain ⟨pr1,mod1,sd1⟩ := DirectSixPartners.partner_286721 hu h55
    obtain ⟨pr2,mod2,sd2⟩ := DirectSixPartners.partner_4829441 hu h55
    have h286721 := rep _ pr1 (by decide) mod1 sd1
    have h4829441 := rep _ pr2 (by decide) mod2 sd2
    have sub : ({7937,11777,274177,67280421310721,286721,4829441} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have card := Finset.card_le_card sub
    norm_num at card
    omega
  have sub : ({7937,11777,274177,67280421310721} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hb := DirectSixRates.seven_thirteen_forced hfive sub (by
    intro z hz hl ht
    have hm := menu z hz hl
    have hn3329 : z≠3329 := fun he => h3329 (he ▸ hz)
    have hn23297 : z≠23297 := fun he => h23297 (he ▸ hz)
    have hn232961 : z≠232961 := fun he => h232961 (he ▸ hz)
    have hn14081 : z≠14081 := fun he => h14081 (he ▸ hz)
    have hf : z∉({3329,23297,232961,14081} : Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,hn3329,hn23297,hn232961,hn14081,or_false,not_false_eq_true]
    have inc : (({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ) \ {3329,23297,232961,14081}) ⊆ ({40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,239873,240641,244481,257281,264961,269057,275201,275969} : Finset ℕ) ∪ {7937,11777,274177,67280421310721} := by decide
    exact (Finset.mem_union.mp (inc (Finset.mem_sdiff.mpr ⟨hm,hf⟩))).resolve_right ht)
  exact (not_lt_of_ge hb.le) lo

end DirectSixForcing

/- The index-six residual of @overhex's #70377 is impossible with the
seven-slot bound from #56972. The thirteen branch is eliminated by independent
finite source witnesses. The remaining713 branch forces enough repeated primes
that the actual admissibility product and discounted rate are incompatible. -/
namespace DirectSixPhysical
open Finset

/-- The forced274177 member prevents a thick support from being a singleton. -/
theorem two_of_forced {S : Finset ℕ} (h274 : 274177∈S)
    (thick : (2501:ℚ)/2500 < ∏ z∈S, (1+5/(z:ℚ))) : 2≤S.card := by
  by_contra hn
  have hp : 0<S.card := Finset.card_pos.mpr ⟨274177,h274⟩
  have hc : S.card=1 := by omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  rw [hz] at h274 thick
  simp only [Finset.mem_singleton] at h274
  subst z
  norm_num at thick

private theorem menu_floor {z : ℕ} (hm : z∈({3329,7937,11777,14081,23297,40193,46337,57089,60161,75521,84737,91393,98561,100609,107777,110849,112129,113921,119297,128257,129281,130817,134401,138497,143873,158209,168193,169217,174337,176129,184577,193793,222977,224513,232961,239873,240641,244481,257281,264961,269057,274177,275201,275969} : Finset ℕ))
    (hn : z≠3329) : 7000≤z := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  omega

/-- A genuine contradiction in the pure direct-seed index-six branch. -/
theorem impossible_six {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (thick : (2501:ℚ)/2500 < ∏ z∈S, (1+5/(z:ℚ)))
    (hc : S.card≤7) (eqn : padicValNat 2 n=64*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : False := by
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [eqn] at rep
  have pp : ∀ z∈S, z<280000 → z∣2^(64*u)+1 := by simpa only [eqn] using pure
  have h274 := (DirectIndexSix.forced_274177 hn hS (fun z hz => (adm z hz).1)
    h19 ha pure eqn odd).2
  have no3 := LowerDirect.six_not_three hn h2 small eqn odd
  have no13 := DirectSixClosure.not_thirteen hn hS adm fat h5 h19 ha pure eqn odd
  have menu (z : ℕ) (hz : z∈S) (hl : z<280000) :=
    DirectSixSieve.menu_six ((hS z).mp hz).1
      ((by decide : 2<2100).trans_le (floor z hz)) hl odd no3 (pp z hz hl)
  have fl (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_cases hl : z<280000
    · have hm := menu z hz hl
      have ne : z≠3329 := fun he => no13 (DirectSixSieve.seed_3329 odd
        (by simpa only [he] using pp z hz hl))
      exact menu_floor hm ne
    · exact (by decide : 7000≤280000).trans (Nat.le_of_not_gt hl)
  have low := KernelRestriction.necessary (L:=7000) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    (two_of_forced h274 thick) (Or.inr rfl) fl
    (Finset.filter_subset _ _) (fun _ hz => (Finset.mem_filter.mp hz).2)
  have lo : (176:ℚ)/1000000 < DirectSixRates.rate S :=
    (LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  have h713 : 713∣u :=
    (DirectSixForcing.thirteen_or_713 odd hc h274 menu pp rep lo).resolve_left no13
  have h7937 := rep _ (by norm_num : Nat.Prime 7937) (by decide) (by decide)
    (DirectSixPartners.seed_7937 odd ((by decide : 31∣713).trans h713))
  have h11777 := rep _ (by norm_num : Nat.Prime 11777) (by decide) (by decide)
    (DirectSixPartners.seed_11777 odd ((by decide : 23∣713).trans h713))
  have five := DirectSixClosure.triple_card_le_five (fun z hz => (adm z hz).2)
    fat h7937 h11777 h274
  exact DirectSixForcing.case713_impossible odd hc h274 menu pp rep lo no13 h713 five

end DirectSixPhysical

/- Exact proof of the second proposed child of @overhex's reduction #70377.
The seven-prime bound is @AlfredMelson's #56972 specialized to this branch. -/
namespace DirectCaseProofs
theorem six : DirectIndexResolution.H2 := by
  intro r
  refine ⟨0,?_⟩
  intro n hn _ S hS adm fat _ h3 h5 h7 h19 _ _ _ h31 small h223 h991 h1783
    ha thick ten _ _ pure u eqn odd _
  have cap := DirectSevenBound.physical n hn S hS adm fat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha (ten.trans (by decide))
  exact (DirectSixPhysical.impossible_six hn hS adm fat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha thick cap eqn odd pure).elim

end DirectCaseProofs

/- Exact Lucas certificates copied from the canonical Fermat sibling
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1`,
whose provenance credits @jaredsaintaubin PR39881 and @adammcarter.
Only the common F7 prime-certificate block is retained; the sibling's
607-branch physical claims are not imported or asserted here. -/
namespace FermatSevenPrimes

lemma natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

-- Lucas primality certificates for the Fermat factors of F_7 and F_8.

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · rw [show 1896229 - 1 = 1896228 from by norm_num]; reduce_mod_char
  · have e : 1896229 - 1 = [2 ^ 2, 3 ^ 2, 52673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 2 = 948114 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 948114 = ((1896228 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 3 = 632076 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 632076 = ((1634291 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 52673 = 36 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 36 = ((137776 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]; reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_1 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]; reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_2 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)


end FermatSevenPrimes

/-
Actual unitary-perfect specialization of the index-seven finite argument.
The normalized source identities are the registered `setup7`/`facts` ancestors;
F7 primality is the separately credited sibling port. The smaller menu and
reserved-slot refinement strengthen @overhex PR70377's four alternatives.
The seven-slot bound is an explicit hypothesis here, to be supplied by the
independently checked #56972 physical theorem.
-/
namespace DirectSevenPhysical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem seed_lift {u d q : ℕ} (hu : Odd u) (hd : d ∣ u)
    (hq : q ∣ 2^(128*d)+1) : q ∣ 2^(128*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(128*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact hq.trans hl

/-- Both F7 prime factors must belong to the repeated odd support. -/
theorem f7_members {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (floor : ∀ z ∈ S, 2100 ≤ z) (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h223 : 223 ∣ n)
    (ha : padicValNat 2 n = 128*u) (hu : Odd u) :
    59649589127497217 ∈ S ∧ 5704689200685129054721 ∈ S := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  have outside (p : ℕ) (hp : p < 2100) : p ∉ S := fun h => (floor p h).not_gt hp
  have five : 5 ∈ P := (hmem 5).mpr ⟨by decide,by decide,h5,outside 5 (by decide)⟩
  have h223out : 223 ∉ S := outside 223 (by decide)
  have donor : 223 ∈ P := (hmem 223).mpr ⟨by norm_num,by decide,h223,h223out⟩
  constructor
  · by_contra h
    have sd : 59649589127497217 ∣ 2^padicValNat 2 n+1 := by
      rw [ha]
      exact seed_lift hu (one_dvd u) (by decide)
    have hm := seed _ FermatSevenPrimes.prime_F7_1 (by decide) h sd
    have he := unique 3 (by decide) (by decide) (outside 3 (by decide))
      _ hm 5 five (by decide) (by decide)
    norm_num at he
  · by_contra h
    have sd : 5704689200685129054721 ∣ 2^padicValNat 2 n+1 := by
      rw [ha]
      exact seed_lift hu (one_dvd u) (by decide)
    have hm := seed _ FermatSevenPrimes.prime_F7_2 (by decide) h sd
    have he := unique 7 (by decide) (by decide) (outside 7 (by decide))
      _ hm 223 donor (by decide) (by decide)
    norm_num at he


end DirectSevenPhysical

/- Prime certificates for selected divisors of the fixed index-seven seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


/- Two ways a divisor of the binary seed must belong to the repeated support.
A simple seed prime would supply all odd prime divisors of its successor.
A forbidden successor cannot divide n, while 5 already has the supplier 19.
The unique-parent and seed facts are due to @adammcarter. -/
namespace DirectSevenRules
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def SmallListed (q : ℕ) : Prop :=
  q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783

instance (q : ℕ) : Decidable (SmallListed q) := inferInstanceAs (Decidable (_ ∨ _))

theorem forced {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h19 : 19∣n)
    (floor : ∀ z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q) :
    (∀p q : ℕ,p.Prime → p≠2 → p∣2^padicValNat 2 n+1 → q.Prime → q≠2 →
      q<1899 → ¬SmallListed q → q∣p+1 → p∈S) ∧
    (∀p : ℕ,p.Prime → p≠2 → p≠19 → p∣2^padicValNat 2 n+1 → 5∣p+1 → p∈S) := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨child,seed,unique,_⟩ := facts hP hK E
  constructor
  · intro p q hp two hd hq qtwo low bad next
    by_contra outside
    have m := seed p hp two outside hd
    have qs : q∉S := fun h => (not_le_of_gt (lt_trans low (by decide : 1899<2100))) (floor q h)
    have qm := child q hq qtwo qs p m next
    exact bad (small q hq ((hmem q).mp qm).2.2.1 low)
  · intro p hp two ne hd next
    by_contra outside
    have m := seed p hp two outside hd
    have m19 := (hmem 19).mpr ⟨by decide, by decide, h19, fun h => (by decide : ¬2100≤19) (floor 19 h)⟩
    have eq := unique 5 (by decide) (by decide) (fun h => (by decide : ¬2100≤5) (floor 5 h))
      p m 19 m19 next (by decide)
    exact ne eq

theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(128*d)+1) : p∣2^(128*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(128*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

end DirectSevenRules

/- Specified divisors of four fixed seeds must repeat. The prime factors
of 2^896+1 and 2^1152+1 come from the November 2026 Cunningham tables. The other factors
come from FactorDB. All prime, divisor and cardinality claims are verified in Lean. -/
namespace DirectSevenForced
open DirectSevenRules

set_option maxRecDepth 6000 in
theorem not_7 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=128*u) (hu : Odd u) (hc : S.card≤7)
    (hA : 59649589127497217∈S) (hB : 5704689200685129054721∈S) : ¬7∣u := by
  intro hd
  obtain ⟨absent,occupied⟩ := forced hn hS h2 h19 floor small
  have repeated := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(128*7)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have m10753 : 10753∈S := absent 10753 283 (by norm_num) (by decide) (lift 10753 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m48919385089 : 48919385089∈S := occupied 48919385089 DirectLucas.prime_48919385089 (by decide) (by decide) (lift 48919385089 (by decide +kernel)) (by decide)
  have m39257233394241687553 : 39257233394241687553∈S := absent 39257233394241687553 37 DirectLucas.prime_39257233394241687553 (by decide) (lift 39257233394241687553 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m328516339886958171419482857961643272193 : 328516339886958171419482857961643272193∈S := repeated 328516339886958171419482857961643272193 DirectLucas.prime_328516339886958171419482857961643272193 (by decide) (by decide) (lift 328516339886958171419482857961643272193 (by decide +kernel))
  have m12914340854285079433782775726161803964147713 : 12914340854285079433782775726161803964147713∈S := repeated 12914340854285079433782775726161803964147713 DirectLucas.prime_12914340854285079433782775726161803964147713 (by decide) (by decide) (lift 12914340854285079433782775726161803964147713 (by decide +kernel))
  have m229129451218312636212271855141890456413162628857895305855807471764733953 : 229129451218312636212271855141890456413162628857895305855807471764733953∈S := absent 229129451218312636212271855141890456413162628857895305855807471764733953 29 DirectLucas.prime_229129451218312636212271855141890456413162628857895305855807471764733953 (by decide) (lift 229129451218312636212271855141890456413162628857895305855807471764733953 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({10753,48919385089,59649589127497217,39257233394241687553,5704689200685129054721,328516339886958171419482857961643272193,12914340854285079433782775726161803964147713,229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({10753,48919385089,59649589127497217,39257233394241687553,5704689200685129054721,328516339886958171419482857961643272193,12914340854285079433782775726161803964147713,229129451218312636212271855141890456413162628857895305855807471764733953} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans hc)

set_option maxRecDepth 6000 in
theorem not_15 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=128*u) (hu : Odd u) (hc : S.card≤7)
    (hA : 59649589127497217∈S) (hB : 5704689200685129054721∈S) : ¬15∣u := by
  intro hd
  obtain ⟨absent,occupied⟩ := forced hn hS h2 h19 floor small
  have repeated := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(128*15)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have m7681 : 7681∈S := absent 7681 23 (by norm_num) (by decide) (lift 7681 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m23569921 : 23569921∈S := absent 23569921 17 DirectLucas.prime_23569921 (by decide) (lift 23569921 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m85329633085441 : 85329633085441∈S := absent 85329633085441 107 DirectLucas.prime_85329633085441 (by decide) (lift 85329633085441 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m945929930653739550435841 : 945929930653739550435841∈S := absent 945929930653739550435841 229 DirectLucas.prime_945929930653739550435841 (by decide) (lift 945929930653739550435841 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m7771646317471635593256655841281 : 7771646317471635593256655841281∈S := absent 7771646317471635593256655841281 131 DirectLucas.prime_7771646317471635593256655841281 (by decide) (lift 7771646317471635593256655841281 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m5189667641633884250428103426001434457601 : 5189667641633884250428103426001434457601∈S := absent 5189667641633884250428103426001434457601 23 DirectLucas.prime_5189667641633884250428103426001434457601 (by decide) (lift 5189667641633884250428103426001434457601 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({7681,23569921,85329633085441,59649589127497217,5704689200685129054721,945929930653739550435841,7771646317471635593256655841281,5189667641633884250428103426001434457601} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({7681,23569921,85329633085441,59649589127497217,5704689200685129054721,945929930653739550435841,7771646317471635593256655841281,5189667641633884250428103426001434457601} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans hc)

set_option maxRecDepth 6000 in
theorem not_9 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=128*u) (hu : Odd u) (hc : S.card≤7)
    (thick : (2501:ℚ)/2500 < ∏ z∈S,(1+5/(z:ℚ)))
    (hA : 59649589127497217∈S) (hB : 5704689200685129054721∈S) : ¬9∣u := by
  intro hd
  obtain ⟨absent,occupied⟩ := forced hn hS h2 h19 floor small
  have repeated := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(128*9)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have m18433 : 18433∈S := absent 18433 13 (by norm_num) (by decide) (lift 18433 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m27733723987969 : 27733723987969∈S := occupied 27733723987969 DirectLucas.prime_27733723987969 (by decide) (by decide) (lift 27733723987969 (by decide +kernel)) (by decide)
  have m87706468640521797294901519524699649 : 87706468640521797294901519524699649∈S := occupied 87706468640521797294901519524699649 DirectLucas.prime_87706468640521797294901519524699649 (by decide) (by decide) (lift 87706468640521797294901519524699649 (by decide +kernel)) (by decide)
  have m24616619374763459476215125737554777509377 : 24616619374763459476215125737554777509377∈S := absent 24616619374763459476215125737554777509377 43 DirectLucas.prime_24616619374763459476215125737554777509377 (by decide) (lift 24616619374763459476215125737554777509377 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m331192380488114152600457428497953408512758882817 : 331192380488114152600457428497953408512758882817∈S := absent 331192380488114152600457428497953408512758882817 67 DirectLucas.prime_331192380488114152600457428497953408512758882817 (by decide) (lift 331192380488114152600457428497953408512758882817 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({18433,27733723987969,59649589127497217,5704689200685129054721,87706468640521797294901519524699649,24616619374763459476215125737554777509377,331192380488114152600457428497953408512758882817} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({18433,27733723987969,59649589127497217,5704689200685129054721,87706468640521797294901519524699649,24616619374763459476215125737554777509377,331192380488114152600457428497953408512758882817} : Finset ℕ).card=7 := by decide +kernel
  have eq := Finset.eq_of_subset_of_card_le sub (hc.trans_eq hcard.symm)
  rw [←eq] at thick
  exact (by decide +kernel : ¬(2501:ℚ)/2500 < ∏ z∈({18433,27733723987969,59649589127497217,5704689200685129054721,87706468640521797294901519524699649,24616619374763459476215125737554777509377,331192380488114152600457428497953408512758882817} : Finset ℕ),(1+5/(z:ℚ))) thick

set_option maxRecDepth 6000 in
theorem not_51 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=128*u) (hu : Odd u) (hc : S.card≤7)
    (thick : (2501:ℚ)/2500 < ∏ z∈S,(1+5/(z:ℚ)))
    (hA : 59649589127497217∈S) (hB : 5704689200685129054721∈S) : ¬51∣u := by
  intro hd
  obtain ⟨absent,occupied⟩ := forced hn hS h2 h19 floor small
  have repeated := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(128*51)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have m26113 : 26113∈S := absent 26113 11 DirectLucas.prime_26113 (by decide) (lift 26113 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m597312965317121 : 597312965317121∈S := repeated 597312965317121 DirectLucas.prime_597312965317121 (by decide) (by decide) (lift 597312965317121 (by decide +kernel))
  have m9112210939212746840571062273 : 9112210939212746840571062273∈S := repeated 9112210939212746840571062273 DirectLucas.prime_9112210939212746840571062273 (by decide) (by decide) (lift 9112210939212746840571062273 (by decide +kernel))
  have m40537064117578080824403756706178964481 : 40537064117578080824403756706178964481∈S := absent 40537064117578080824403756706178964481 199 DirectLucas.prime_40537064117578080824403756706178964481 (by decide) (lift 40537064117578080824403756706178964481 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m331192380488114152600457428497953408512758882817 : 331192380488114152600457428497953408512758882817∈S := absent 331192380488114152600457428497953408512758882817 67 DirectLucas.prime_331192380488114152600457428497953408512758882817 (by decide) (lift 331192380488114152600457428497953408512758882817 (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({26113,597312965317121,59649589127497217,5704689200685129054721,9112210939212746840571062273,40537064117578080824403756706178964481,331192380488114152600457428497953408512758882817} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({26113,597312965317121,59649589127497217,5704689200685129054721,9112210939212746840571062273,40537064117578080824403756706178964481,331192380488114152600457428497953408512758882817} : Finset ℕ).card=7 := by decide +kernel
  have eq := Finset.eq_of_subset_of_card_le sub (hc.trans_eq hcard.symm)
  rw [←eq] at thick
  exact (by decide +kernel : ¬(2501:ℚ)/2500 < ∏ z∈({26113,597312965317121,59649589127497217,5704689200685129054721,9112210939212746840571062273,40537064117578080824403756706178964481,331192380488114152600457428497953408512758882817} : Finset ℕ),(1+5/(z:ℚ))) thick

end DirectSevenForced

/- Exact proof of the third proposed child of @overhex's reduction #70377. -/
namespace DirectCaseProofs
theorem seven : DirectIndexResolution.H3 := by
  intro r
  refine ⟨0,?_⟩
  intro n hn _ S hS adm fat _ h3 h5 h7 h19 _ _ _ h31 small h223 h991 h1783
    ha thick ten _ _ _ u eqn odd cases
  have cap := DirectSevenBound.physical n hn S hS adm fat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha (ten.trans (by decide))
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha)
  obtain ⟨hA,hB⟩ := DirectSevenPhysical.f7_members hn hS floor h2 h5 h223 eqn odd
  exfalso
  rcases cases with h | h | h | h
  · exact DirectSevenForced.not_7 hn hS h2 h5 h19 floor small eqn odd cap hA hB h
  · exact DirectSevenForced.not_15 hn hS h2 h5 h19 floor small eqn odd cap hA hB h
  · exact DirectSevenForced.not_9 hn hS h2 h5 h19 floor small eqn odd cap thick hA hB h
  · exact DirectSevenForced.not_51 hn hS h2 h5 h19 floor small eqn odd cap thick hA hB h

end DirectCaseProofs

/- The direct fixed-source exponent problem is equivalent to its index-four branch. -/
namespace DirectCaseProofs
open DirectIndexResolution

theorem fixed_source_iff_four :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 ↔ H1 := by
  constructor
  · intro parent r
    obtain ⟨A,hA⟩ := parent r
    refine ⟨A,?_⟩
    intro n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick cap hr hrlt pure u he hu _
    have h512 : ¬512∣padicValNat 2 n := by
      rintro ⟨k,hk⟩
      obtain ⟨v,hv⟩ := hu
      clear * - he hv hk
      omega
    exact hA n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick (cap.trans (by decide)) hr hrlt pure
      (fun h => h512 ((by decide : 512∣2048).trans h)) h512
  · exact fun four => main four six seven

end DirectCaseProofs
end

section
/-
# The remaining fixed-source exponent in Erdős 1052

Write a for the exponent of two in n. The direct-source fixed-prime problem
is equivalent to bounding the odd cofactor v in a=496v under the remaining
physical hypotheses. The rate, admissibility and divisibility checks force
six specified primes into the repeated support. Each additional member is
at least 308343, so its indicated source prime below 250100 is 5953 or 65537.

The preceding section eliminated the index-six and index-seven cases. At index
four an eight-prime menu controls the lower discounted reciprocal rate.
The new argument rules out divisibility of the odd part of a by
17, 41, 43, 73, 83, 95 and 109. If 229 divides that odd part, its four
forced repeated primes also require a different anchor. The only
remaining alternative in the menu is divisibility by 31. The missing-leaf estimate below excludes that remaining case.

Credit: @overhex provides the four-index restrictions and the original
finite-menu approach in #70377. @AlfredMelson supplies the seven-prime
bound in #56972. @drdedge and @sanchan provide the path and reciprocal
estimates used by #57115. The 182 ppm bound here specializes the 131071
path refinement in #57115 to a discounted sum. The integer factors are
hints from the Cunningham Project and FactorDB. Their use is certified
by modular arithmetic, Lucas tests or finite exclusion in Lean.
-/

section

/- The forced Fermat prime 65537 cannot supply the required discounted
reciprocal rate if all other support primes are at least 48275. -/
namespace DirectFourCutoff
open Finset



end DirectFourCutoff

end

section

/- Specialize the 131071 path refinement from #57115 to the discounted sum on any admissible support with floor 7000. The outer setup is adapted from its card_le_ten, founded on @drdedge and @sanchan. -/
namespace DirectRate182

open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem lower {n : ℕ} {S B : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2≤S.card) (ker : ∀z∈S,7000≤z) (incl : B⊆S) (bad : ∀z∈B,z%3=2) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z∈S,(z:ℚ)/(z-1))-1)-(∑z∈B,(c/z-2/(3*(z:ℚ)-2)))
    182/1000000 < rate := by
  intro c rate
  by_cases simple : 7927∣n ∧ ¬7927^2∣n
  swap
  · have low := KernelRestriction.necessary (B:=B) (L:=7000) h hS hadm1 hadm2 h3 h5 h7 h19 h31
      sm h223 h991 h1783 ha card (Or.inr rfl) ker incl bad
    simp only [if_neg simple] at low
    by_cases h8191 : 8191∣n ∧ ¬8191^2∣n
    · simp only [if_pos h8191] at low
      exact (by norm_num : (182:ℚ)/1000000≤239/1000000).trans_lt low
    · simp only [if_neg h8191] at low
      exact (by norm_num : (182:ℚ)/1000000≤424/1000000).trans_lt low
  by_contra! cap
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have m : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have hD := discounted_sum (S:=S) (B:=B)
    (fun z hz => ⟨(hNS z hz).1,(by decide : 2622≤7000).trans (ker z hz)⟩) incl bad
  exact Erdos1052HighCardinality.obstruct_eleven hP hNS hK hKr hKK1 hNb ker raw rate
    (lt_of_le_of_lt cap (by norm_num)) cap hD E ((by decide : 20≤48).trans ha)
    T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607

end DirectRate182

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- Eight forced repeated primes exclude specific divisors of the odd cofactor at index four.
All numerical witnesses from FactorDB and the Cunningham tables are recomputed in Lean. -/
namespace DirectFourCardinal
open DirectSevenRules
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7


theorem lift_four {d u p : ℕ} (hd : d∣u) (hu : Odd u) (init : p∣2^(16*d)+1) :
    p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact init.trans hl

theorem exclude_95 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬95∣u := by
  intro hd
  have absent := (forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*95)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ lift_four hd hu hp
  have m12161 : 12161∈S := rep 12161 (by norm_num) (by decide) (by decide) (lift 12161 (by decide +kernel))
  have m65537 : 65537∈S := rep 65537 DirectLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m414721 : 414721∈S := absent 414721 11 DirectLucas.prime_414721 (by decide) (lift 414721 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m7798338113 : 7798338113∈S := rep 7798338113 DirectLucas.prime_7798338113 (by decide) (by decide) (lift 7798338113 (by decide +kernel))
  have m39893500481 : 39893500481∈S := rep 39893500481 DirectLucas.prime_39893500481 (by decide) (by decide) (lift 39893500481 (by decide +kernel))
  have m44479210368001 : 44479210368001∈S := absent 44479210368001 61 DirectLucas.prime_44479210368001 (by decide) (lift 44479210368001 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m84885296460737 : 84885296460737∈S := rep 84885296460737 DirectLucas.prime_84885296460737 (by decide) (by decide) (lift 84885296460737 (by decide +kernel))
  have m643966863870017 : 643966863870017∈S := rep 643966863870017 DirectLucas.prime_643966863870017 (by decide) (by decide) (lift 643966863870017 (by decide +kernel))
  have sub : ({12161,65537,414721,7798338113,39893500481,44479210368001,84885296460737,643966863870017} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({12161,65537,414721,7798338113,39893500481,44479210368001,84885296460737,643966863870017} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans cap)




end DirectFourCardinal

end

section

/-
Excluding 43 from the odd cofactor in the dyadic-index-four branch.
The registered seed-repeat rule is reused through @overhex's public #70377,
pin 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e; its residue-two prime divisor
lemma is from @adammcarter's ancestor. The partial admissibility comparison
is our previously checked DirectSixClosure.partial_product_le.
The new complementary-factor argument requires no off-seed kernel member,
no small-kernel purity assumption and no cardinality ceiling.
-/

namespace DirectFourClosure

theorem pair_card_le_two {S : Finset ℕ}
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h2753 : 2753 ∈ S) (h65537 : 65537 ∈ S) : S.card ≤ 2 := by
  by_contra h
  have hh : 3 ≤ S.card := by omega
  have hQ : ({2753,65537} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le hQ hh hfloor).trans hfat
  norm_num at hb

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

/-- A complementary residue-two divisor gives a third distinct repeated prime. -/
theorem forty_three_three_members {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h43 : 43 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(16*u)+1 → p∈S) :
    2753 ∈ S ∧ 65537 ∈ S ∧ 3 ≤ S.card := by
  let R : ℕ := (2^688+1)/(65537*2753)
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 R (by decide +kernel)
  have hr5 : 5 < r := by
    have ne2 : r ≠ 2 := fun he => (by decide +kernel : ¬2 ∣ R) (he ▸ hr)
    have ne5 : r ≠ 5 := fun he => (by decide +kernel : ¬5 ∣ R) (he ▸ hr)
    have := hpr.two_le
    omega
  obtain ⟨v,hv⟩ := h43
  have hodd : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hD : 2^688+1 ∣ 2^(16*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact odd_lift hodd
  have h2753 : 2753 ∈ S := rep _ (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 2753 ∣ 2^688+1).trans hD)
  have h65537 : 65537 ∈ S := rep _ (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 65537 ∣ 2^16+1).trans (odd_lift hu))
  have hrS : r ∈ S := rep r hpr hr5 hr3
    (hr.trans ((by decide +kernel : R ∣ 2^688+1).trans hD))
  have hr2753 : r ≠ 2753 := by rintro rfl; exact (by decide +kernel : ¬2753 ∣ R) hr
  have hr65537 : r ≠ 65537 := by rintro rfl; exact (by decide +kernel : ¬65537 ∣ R) hr
  refine ⟨h2753,h65537,?_⟩
  have hsub : ({r,2753,65537} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simpa [hr2753,hr65537] using hc

/-- The physical index-four branch excludes 43, without any seven-slot or purity premise. -/
theorem not_forty_three {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h5 : 5 ∣ n) (ha0 : 0 < padicValNat 2 n)
    (ha : padicValNat 2 n = 16*u) (hu : Odd u) : ¬43 ∣ u := by
  intro h43
  have floor : ∀ z ∈ S, 2100 ≤ z :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ha0
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [ha] at rep
  obtain ⟨h2753,h65537,hthree⟩ := forty_three_three_members hu h43 rep
  have htwo := pair_card_le_two (fun z hz => (hadm z hz).2) hfat h2753 h65537
  omega

end DirectFourClosure

end

section

/-
Finite direct-seed menu for dyadic index four, after excluding 3,7,43 from
its odd cofactor. The odd-order descent is @overhex's #70377 public
LowerDirectOrder.neg_one_at_odd_part, credited there to #65535.
The 2344-row arithmetic certificate and the resulting menu are new;
all numerical decisions run through the ordinary Lean kernel.
-/
namespace DirectFourMenu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem rows : (List.range 2344).all ((fun j : ℕ =>
    let p := 32*j+1
    let v := j / j.gcd (1806^12)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 16*v*(2*(1806^12)) ∧
      (p ∣ 2^(16*v)+1 → p ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))))) = true := by
  decide +kernel

theorem menu {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hlt : p < 75000)
    (hu : Odd u) (h3 : ¬3 ∣ u) (h7 : ¬7 ∣ u) (h43 : ¬43 ∣ u)
    (hd : p ∣ 2^(16*u)+1) :
    p ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ) := by
  have hd' : p ∣ (2^u)^(2^4)+1 := by
    simpa [←pow_mul,Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have he : p=32*j+1 := by omega
  have hrow := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rw [←he] at hrow
  have hj0 : j ≠ 0 := by intro h;subst j;simp at he;omega
  obtain ⟨hv,hm,himp⟩ := hrow hj0
  have hc : u.Coprime (1806^12) := by
    apply Nat.Coprime.pow_right
    change u.Coprime (2*3*7*43)
    exact (((Nat.coprime_two_right.mpr hu).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
      (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm)).mul_right
      (((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h43).symm)
  exact himp (LowerDirectOrder.neg_one_at_odd_part hp hp2 hu
    ⟨(j/j.gcd (1806^12))/2,by omega⟩ hm hc hd)

end DirectFourMenu

end

section

/-
An eight-anchor alternative for the direct index-four branch with seven slots.
The finite menu is DirectFourMenu; the linear discounted-rate comparison and
slot-padding inequality are @overhex's public #70377 LowIndexRate helpers.
The physical lower rate is the canonical #57115 KernelRestriction.necessary.
The new fixed-slot envelope is strictly below176ppm (about166.002ppm).
-/
namespace DirectFourAnchors

set_option maxRecDepth 5000 in
theorem rate_without_anchors {S : Finset ℕ} (hc : S.card ≤ 7)
    (h65537 : 65537 ∈ S)
    (cover : ∀ z ∈ S, z < 75000 → z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (none : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ), z ∉ S) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-
      (∑ z ∈ S.filter (fun z => z%3=2),(c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let w := fun z : ℕ => (1001/1000)*c/((z:ℚ)-1)-
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  let Q : Finset ℕ := {19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65921,67073,67777,70529,74177}
  let m : ℚ := 1/54000
  have low : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z ∉ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → 16000 ≤ z := by decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 16000 ≤ z := by
    by_cases hl : z < 75000
    · exact low z (cover z hz hl) (fun h => none z h hz)
    · exact (by decide : 16000≤75000).trans (Nat.le_of_not_gt hl)
  have upper := LowIndexRate.linear_rate S (hc.trans (by decide))
    (fun z hz => (by decide : 13313 ≤ 16000).trans (floor z hz))
  change c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-
    (∑ z ∈ S.filter (fun z => z%3=2),(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ z ∈ S,w z at upper
  apply upper.trans_lt
  have count : (S.erase 65537).card ≤ 6 := by
    rw [Finset.card_erase_of_mem h65537]
    omega
  have classify : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z ∉ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → z≠65537 → z∈Q := by
    dsimp only [Q]
    decide +kernel
  have slot := LowIndexRate.slots (S.erase 65537) Q w m 6 count (by norm_num [m]) (by
    intro z hz hout
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    by_cases hl : z < 75000
    · exact False.elim (hout (classify z (cover z hm hl) (fun h => none z h hm) hne))
    · have tail := LowIndexRate.tail_weight z 75000 (by decide) (Nat.le_of_not_gt hl)
      exact tail.trans (by norm_num [m,c]))
  have split : (∑ z ∈ S,w z) = (∑ z ∈ S.erase 65537,w z)+w 65537 := by
    exact (Finset.sum_erase_add S w h65537).symm
  rw [split]
  apply (add_le_add slot (le_refl (w 65537))).trans_lt
  dsimp only [Q,w,m,c]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem exists_small_anchor {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ), z∈S := by
  have ha0 : 0<padicValNat 2 n := (by decide : 0<48).trans_le ha48
  have h2 : 2∣n := dvd_of_one_le_padicValNat ha0
  have floor : ∀z∈S,2100≤z :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  obtain ⟨h65537,hno3,hno7⟩ := LowerDirect.four_restrictions hn h2
    (DirectEight.seed_repeats hn hS h2 h5 floor) small ha hu
  have hno43 := DirectFourClosure.not_forty_three hn hS hadm hfat h5 ha0 ha hu
  have cover : ∀ z∈S,z<75000 → z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ) := by
    intro z hz hl
    have hd := pure z hz (hl.trans (by decide))
    rw [ha] at hd
    exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl hu hno3 hno7 hno43 hd
  by_contra! none
  have low : ∀ z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z∉({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → 16000≤z := by decide +kernel
  have high (z : ℕ) (hz : z∈S) : 16000≤z := by
    by_cases hl : z<75000
    · exact low z (cover z hz hl) (fun h => none z h hz)
    · exact (by decide : 16000≤75000).trans (Nat.le_of_not_gt hl)
  have htwo := LowerDirect.two_of_floor
    (fun z hz => (by decide : 13313≤16000).trans (high z hz)) hthick
  have hi := rate_without_anchors hc h65537 cover none
  have lo := KernelRestriction.necessary (B:=S.filter (fun z => z%3=2)) (L:=7000)
    hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 htwo
    (Or.inr rfl) (fun z hz => (by decide : 7000≤16000).trans (high z hz))
    (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge hi.le) ((LowerDirect.least_rate
    (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end DirectFourAnchors

end

section

/- Odd-cofactor consequences of the eight finite anchors. The period reduction
is the elementary division algorithm, following #70377 DirectEight.period_dvd. -/
namespace DirectFourCofactors

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

/-- Each possible small anchor forces the corresponding odd cofactor divisor. -/
theorem cofactor_of_anchor {p u : ℕ}
    (hp : p∈({4673,5441,5953,6977,7873,12161,14657,15937}:Finset ℕ))
    (hd : p∣2^(16*u)+1) :
    ∃ d∈({73,17,31,109,41,95,229,83}:Finset ℕ),d∣u := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨73,by decide,?_⟩
    exact period_dvd (p:=4673) (k:=146) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨17,by decide,?_⟩
    exact period_dvd (p:=5441) (k:=34) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨31,by decide,?_⟩
    exact period_dvd (p:=5953) (k:=62) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨109,by decide,?_⟩
    exact period_dvd (p:=6977) (k:=218) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨41,by decide,?_⟩
    exact period_dvd (p:=7873) (k:=82) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨95,by decide,?_⟩
    exact period_dvd (p:=12161) (k:=190) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨229,by decide,?_⟩
    exact period_dvd (p:=14657) (k:=458) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨83,by decide,?_⟩
    exact period_dvd (p:=15937) (k:=166) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd

end DirectFourCofactors

end

section

/- Physical cofactor alternative from the checked eight-anchor envelope. -/
namespace DirectFourCases

theorem cofactor_cases {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ d ∈ ({73,17,31,109,41,95,229,83} : Finset ℕ), d∣u := by
  obtain ⟨z,hz,hzS⟩ := DirectFourAnchors.exists_small_anchor hn hS hadm hfat h3 h5 h7 h19 h31
    small h223 h991 h1783 ha48 hthick hc pure ha hu
  have hsmall : z < 280000 := by
    have : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937}:Finset ℕ), z<280000 := by decide
    exact this z hz
  have hd := pure z hzS hsmall
  rw [ha] at hd
  exact DirectFourCofactors.cofactor_of_anchor hz hd

end DirectFourCases

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- The 229 alternative entails one of the seven other small-anchor alternatives.
It supplies four repeated primes. Without another anchor, the three remaining
slots cannot achieve the strict discounted rate above 182 parts per million. -/
namespace Direct229
open Finset DirectSixRates

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem other_divisor {p u : ℕ}
    (hp : p∈({4673,5441,5953,6977,7873,12161,15937}:Finset ℕ))
    (hd : p∣2^(16*u)+1) :
    ∃ d∈({73,17,31,109,41,95,83}:Finset ℕ),d∣u := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨73,by decide,?_⟩
    exact period_dvd (p:=4673) (k:=146) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨17,by decide,?_⟩
    exact period_dvd (p:=5441) (k:=34) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨31,by decide,?_⟩
    exact period_dvd (p:=5953) (k:=62) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨109,by decide,?_⟩
    exact period_dvd (p:=6977) (k:=218) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨41,by decide,?_⟩
    exact period_dvd (p:=7873) (k:=82) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨95,by decide,?_⟩
    exact period_dvd (p:=12161) (k:=190) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨83,by decide,?_⟩
    exact period_dvd (p:=15937) (k:=166) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd

theorem alternatives {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ d ∈ ({73,17,31,109,41,95,83} : Finset ℕ), d∣u := by
  obtain ⟨d,hd,du⟩ := DirectFourCases.cofactor_cases hn hS hadm hfat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha48 hthick hc pure ha hu
  by_contra! noDiv
  have h229 : 229∣u := by
    have eq : d=229 := by
      by_contra ne
      have member := (by decide +kernel : ∀d∈({73,17,31,109,41,95,229,83} : Finset ℕ),d≠229 → d∈({73,17,31,109,41,95,83} : Finset ℕ)) d hd ne
      exact noDiv d member du
    exact eq ▸ du
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have rest := LowerDirect.four_restrictions hn h2 rep small ha hu
  have no43 := DirectFourClosure.not_forty_three hn hS hadm hfat h5 ((by decide : 0<48).trans_le ha48) ha hu
  have lift (p : ℕ) (h : p∣2^(16*229)+1) : p∣2^padicValNat 2 n+1 := ha ▸ DirectFourCardinal.lift_four h229 hu h
  let T : Finset ℕ := {14657,65537,102593,33148414754521377158661653339009}
  have forced : T⊆S := by
    intro p hp
    have pri : ∀x∈T,x.Prime := by
      intro x hx
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · exact DirectLucas.prime_65537
      · exact DirectLucas.prime_102593
      · exact DirectLucas.prime_33148414754521377158661653339009
    exact rep p (pri p hp) ((by decide +kernel : ∀x∈T,5<x) p hp)
      ((by decide +kernel : ∀x∈T,x%3=2) p hp) (lift p ((by decide +kernel : ∀x∈T,x∣2^(16*229)+1) p hp))
  let M : Finset ℕ := ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ)
  let A : Finset ℕ := {4673,5441,5953,6977,7873,12161,15937}
  have cover (z : ℕ) (hz : z∈S) (hl : z<75000) : z∈M := by
    have h := pure z hz (hl.trans (by decide))
    rw [ha] at h
    exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl hu rest.2.1 rest.2.2 no43 h
  have out (z : ℕ) (hz : z∈S) : z∉A := by
    intro h
    have sm := (by decide +kernel : ∀x∈A,x<280000) z h
    have sd := pure z hz sm
    rw [ha] at sd
    obtain ⟨v,hv,dv⟩ := other_divisor h sd
    exact noDiv v hv dv
  have fl (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_contra! low
    exact (out z hz) ((by decide +kernel : ∀x∈M,x<7000 → x∈A) z (cover z hz (low.trans (by decide))) low)
  have Tsize : T.card=4 := by decide +kernel
  have size := Finset.card_le_card forced
  have htwo : 2≤S.card := (by rw [Tsize];decide : 2≤T.card).trans size
  have lo := DirectRate182.lower (B:=S.filter (fun z => z%3=2)) hn hS hadm hfat
    h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 htwo fl (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have wsmall : ∀z∈S\T,weight z≤39/1000000 := by
    intro z hz
    obtain ⟨zs,zt⟩ := Finset.mem_sdiff.mp hz
    by_cases low : z<75000
    · exact (by decide +kernel : ∀x∈M,x∉T → x∉A → weight x≤39/1000000) z (cover z zs low) zt (out z zs)
    · exact (tail_weight z 75000 (by decide) (Nat.le_of_not_gt low)).trans (by norm_num)
  have slotSum := Finset.sum_le_sum wsmall
  have slots3 : (S\T).card≤3 := by rw [Finset.card_sdiff_of_subset forced,Tsize]; exact Nat.sub_le_sub_right hc 4
  have upper : ∑z∈S,weight z ≤ 182/1000000 := by
    rw [←Finset.sum_sdiff forced]
    apply (add_le_add slotSum (le_refl _)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    have q : ((S\T).card:ℚ)≤3 := by exact_mod_cast slots3
    have m := mul_le_mul_of_nonneg_right q (by norm_num : (0:ℚ)≤39/1000000)
    exact (add_le_add m (le_refl _)).trans (by decide +kernel)
  have lin := linear_rate S hc (fun z hz => (by decide : 3329≤7000).trans (fl z hz))
  exact (not_lt_of_ge (lin.trans upper)) lo

end Direct229

end

section

/- Prime certificates for selected divisors of the fixed exponent-1744 seed.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- Fixed index-four source witnesses for the 109 divisor branch.
The integer factors are FactorDB hints; all primes and modular divisibilities
are checked in Lean. Seed and unique-supplier rules are @adammcarter's,
via @overhex's public #70377 and the DirectSevenRules wrapper. -/
namespace DirectFour109
open Finset

theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem five_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 109∣u) :
    ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*109)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 6977∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 175418497∈S := absent _ 1291 DirectLucas.prime_175418497 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have d : 9081635623247840421845761∈S := absent _ 1193 DirectLucas.prime_9081635623247840421845761
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have e : 691139211252664387247610936257∈S := rep _ DirectLucas.prime_691139211252664387247610936257
    (by decide) (by decide) (lift _ (by decide +kernel))
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

end DirectFour109

end

section

/- A five-witness discounted envelope for the index-four 109 branch.
The Euler and discounted-rate inequalities are @drdedge/@overhex's registered
machinery; only the finite support allocation and rational endpoints are new. -/
namespace DirectFour109
open Finset DirectSixRates

private theorem residue_weight {z : ℕ} (hz : 18000≤z) (hr : z%3=2) :
    weight z ≤ 56/1000000 := by
  have hx : (18000:ℚ)≤z := by exact_mod_cast hz
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/17999 :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/(18000*17999) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/53998 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  have hn : (3/1000)*c/17999+c/(18000*17999)+2/53998 < (56:ℚ)/1000000 := by norm_num [c]
  linarith

theorem outside_weight {z : ℕ} (h : 24000≤z ∨ (18000≤z ∧ z%3=2)) :
    weight z ≤ 56/1000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 24000 (by decide) h).trans (by norm_num)
  · exact residue_weight h r

theorem small_envelope {S : Finset ℕ} (hc : S.card≤6)
    (hT : ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) →
      24000≤z ∨ (18000≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257}
  have hTc : T.card=5 := by decide
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 56/1000000 := by
    calc _ ≤ ∑_z∈S\T, (56/1000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(56/1000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have endpoint : (56/1000000:ℚ)+∑z∈T,weight z < 164/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

theorem seven_envelope {S : Finset ℕ} (hc : S.card=7)
    (floor : ∀z∈S, S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h6977 : 6977∈S) (h65537 : 65537∈S) : rate S < 164/1000000 := by
  have he := KernelRestriction.euler_bound floor fat
  rw [hc] at he
  norm_num at he
  have sub : ({6977,65537}:Finset ℕ) ⊆ S.filter (fun z => z%3=2) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h6977,h65537]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun z:ℕ =>
    (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2)) sub (by
      intro z hz _
      have h := floor z (mem_filter.mp hz).1
      rw [hc] at h
      have hx : (10:ℚ)≤z := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith)
  norm_num at hs
  norm_num [rate,prod_div_distrib,sum_sub_distrib]
  linarith

theorem outside_floor {S : Finset ℕ}
    (hT : ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ)) :
    18000≤q := by
  have hcard : 6≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({6977,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠6977 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq18 : (q:ℚ)≤18000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<6969*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
  nlinarith


end DirectFour109

end

section

/- The 109 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. Seven slots, the inherited admissibility and the
actual discounted necessary rate are used explicitly. No uniform bound or
remaining index-four case is asserted. -/
namespace DirectFour109
open Finset DirectSixRates

private theorem menu_residue {q : ℕ}
    (hm : q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (lo : 18000≤q) (hi : q<24000) : q%3=2 := by
  simp only [mem_insert,mem_singleton] at hm
  have : q=19841 := by omega
  subst q
  decide

theorem not_109 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (hc : S.card≤7) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬109∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := five_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 5≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤5).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  by_cases six : S.card≤6
  · have rep := DirectEight.seed_repeats hn hS h2 h5 floor
    obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
    have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
    apply (not_lt_of_ge (small_envelope six sub fl ?_).le) lo
    intro z hz hout
    by_cases big : 24000≤z
    · exact Or.inl big
    · have hl : z<24000 := Nat.lt_of_not_ge big
      have above := outside_floor sub (fun z hz => (adm z hz).2) fat hz hout
      have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
      have menu := DirectFourMenu.menu ((hS z).mp hz).1
        ((by decide : 2<2100).trans_le (floor z hz)) (hl.trans (by decide)) odd no3 no7 no43 pp
      exact Or.inr ⟨above,menu_residue menu above hl⟩
  · have seven : S.card=7 := by clear * - hc six;omega
    exact (not_lt_of_ge (seven_envelope seven (fun z hz => (adm z hz).2) fat
      (sub (by simp)) (sub (by simp))).le) lo

end DirectFour109

end

section

/- Prime certificates for selected divisors of the fixed exponent-1328 seed.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- Fixed index-four source witnesses for the 83 divisor branch.
The integer factors come from the Cunningham tables; FactorDB supplied auxiliary
factorization hints. All primes and modular divisibilities
are checked in Lean. Seed and unique-supplier rules are @adammcarter's,
via @overhex's public #70377 and the DirectSevenRules wrapper. -/
namespace DirectFour83
open Finset

theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem five_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 83∣u) :
    ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*83)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 15937∈S := absent _ 13 (by norm_num) (by decide) (lift _ (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 339430154689∈S := absent _ 11 DirectLucas.prime_339430154689 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have d : 1028919454842049∈S := absent _ 29 DirectLucas.prime_1028919454842049
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have e : 663490630862181023420758843785056257∈S := absent _ 53 DirectLucas.prime_663490630862181023420758843785056257
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The period reduction is copied from target_scan's checked DirectFourCofactors,
which credits @overhex #70377's division-algorithm helper. -/
private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem seed_7873 {u : ℕ} (hd : 7873∣2^(16*u)+1) : 41∣u :=
  period_dvd (p:=7873) (k:=82) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd

theorem seed_12161 {u : ℕ} (hd : 12161∣2^(16*u)+1) : 95∣u :=
  period_dvd (p:=12161) (k:=190) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd

end DirectFour83

end

section

/- Five forced index-four witnesses leave at most two discounted slots.
The Euler majorant is the checked DirectSixRates helper, based on @overhex's
#70377 and the registered @drdedge path/Euler estimates. -/
namespace DirectFour83
open Finset DirectSixRates

private theorem menu_weight {z : ℕ}
    (hm : z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (lo : 7000≤z) (h41 : z≠7873) (h95 : z≠12161) (h83 : z≠15937) (h229 : z≠14657) :
    weight z≤40/1000000 := by
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight] at *

theorem weight_bound {z : ℕ} (lo : 7000≤z) (h41 : z≠7873) (h95 : z≠12161)
    (h83 : z≠15937) (h229 : z≠14657)
    (menu : z<75000 → z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ)) :
    weight z≤40/1000000 := by
  by_cases cut : z<75000
  · exact menu_weight (menu cut) lo h41 h95 h83 h229
  · exact (tail_weight z 75000 (by decide) (Nat.le_of_not_gt cut)).trans (by norm_num)

theorem envelope {S : Finset ℕ} (hc : S.card≤7)
    (hT : ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,7000≤z)
    (cover : ∀z∈S, z∉({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) → z≠14657 → weight z≤40/1000000) :
    rate S <182/1000000 := by
  let T : Finset ℕ := {15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}
  have hTc : T.card=5 := by decide
  have hcard : (S\T).card≤2 := by rw [card_sdiff_of_subset hT,hTc];omega
  have h := slots (S\T) {14657} weight (40/1000000) 2 hcard (by norm_num) (by
    intro z hz hn
    apply cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
    simpa only [mem_singleton] using hn)
  have endpoint : (2*(40/1000000:ℚ)+∑z∈({14657}:Finset ℕ),max (weight z-40/1000000) 0)+
      ∑z∈T,weight z <182/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear hc (fun z hz => (by decide : 3329≤7000).trans (floor z hz))).trans_lt (by rw [split];linarith)

theorem outside_floor {S : Finset ℕ}
    (hT : ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ)) :
    7000≤q := by
  have hcard : 6≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({15937,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠15937 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq18 : (q:ℚ)≤7000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<15929*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
  nlinarith


end DirectFour83

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- A finite trial-division certificate for the residual 104-digit factor of the 41 layer.
Only possible prime divisors congruent to 1 modulo 32 must be tested. -/
namespace DirectFortyOneFloor

def residual : ℕ := 24492833761041310536656873402834244095780303174333007510353720264021512839403520870136839288990440003841

private def clearRow (j : ℕ) : Bool := decide (j=0 ∨ ¬(32*j+1)∣residual)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page0 : (List.range 1024).all (fun j => clearRow (0+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page1 : (List.range 1024).all (fun j => clearRow (1024+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page2 : (List.range 1024).all (fun j => clearRow (2048+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page3 : (List.range 1024).all (fun j => clearRow (3072+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page4 : (List.range 1024).all (fun j => clearRow (4096+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page5 : (List.range 1024).all (fun j => clearRow (5120+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page6 : (List.range 1024).all (fun j => clearRow (6144+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page7 : (List.range 1024).all (fun j => clearRow (7168+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page8 : (List.range 1024).all (fun j => clearRow (8192+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page9 : (List.range 1024).all (fun j => clearRow (9216+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page10 : (List.range 1024).all (fun j => clearRow (10240+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page11 : (List.range 1024).all (fun j => clearRow (11264+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page12 : (List.range 1024).all (fun j => clearRow (12288+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page13 : (List.range 1024).all (fun j => clearRow (13312+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page14 : (List.range 1024).all (fun j => clearRow (14336+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page15 : (List.range 1024).all (fun j => clearRow (15360+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page16 : (List.range 1024).all (fun j => clearRow (16384+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page17 : (List.range 1024).all (fun j => clearRow (17408+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page18 : (List.range 1024).all (fun j => clearRow (18432+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page19 : (List.range 1024).all (fun j => clearRow (19456+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page20 : (List.range 1024).all (fun j => clearRow (20480+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page21 : (List.range 1024).all (fun j => clearRow (21504+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page22 : (List.range 1024).all (fun j => clearRow (22528+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page23 : (List.range 1024).all (fun j => clearRow (23552+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page24 : (List.range 1024).all (fun j => clearRow (24576+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page25 : (List.range 1024).all (fun j => clearRow (25600+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page26 : (List.range 1024).all (fun j => clearRow (26624+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page27 : (List.range 1024).all (fun j => clearRow (27648+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page28 : (List.range 1024).all (fun j => clearRow (28672+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page29 : (List.range 1024).all (fun j => clearRow (29696+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page30 : (List.range 1024).all (fun j => clearRow (30720+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page31 : (List.range 1024).all (fun j => clearRow (31744+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lower {r : ℕ} (hp : r.Prime) (hr : r∣residual) : 1000000≤r := by
  by_contra! lt
  have odd : r≠2 := fun eq => (by decide +kernel : ¬2∣residual) (eq ▸ hr)
  have seed : r∣(2^41)^(2^4)+1 := hr.trans (by decide +kernel)
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by have := hp.two_le; omega) seed
  norm_num at hj
  have eq : r=32*j+1 := by omega
  have jl : j<32768 := by omega
  have pg : j/1024<32 := by omega
  have rem : j%1024∈List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have clear : clearRow j = true := by
    interval_cases idx : j/1024
    · have found := List.all_eq_true.mp page0 (j%1024) rem
      rwa [show 0+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page1 (j%1024) rem
      rwa [show 1024+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page2 (j%1024) rem
      rwa [show 2048+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page3 (j%1024) rem
      rwa [show 3072+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page4 (j%1024) rem
      rwa [show 4096+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page5 (j%1024) rem
      rwa [show 5120+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page6 (j%1024) rem
      rwa [show 6144+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page7 (j%1024) rem
      rwa [show 7168+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page8 (j%1024) rem
      rwa [show 8192+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page9 (j%1024) rem
      rwa [show 9216+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page10 (j%1024) rem
      rwa [show 10240+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page11 (j%1024) rem
      rwa [show 11264+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page12 (j%1024) rem
      rwa [show 12288+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page13 (j%1024) rem
      rwa [show 13312+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page14 (j%1024) rem
      rwa [show 14336+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page15 (j%1024) rem
      rwa [show 15360+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page16 (j%1024) rem
      rwa [show 16384+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page17 (j%1024) rem
      rwa [show 17408+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page18 (j%1024) rem
      rwa [show 18432+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page19 (j%1024) rem
      rwa [show 19456+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page20 (j%1024) rem
      rwa [show 20480+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page21 (j%1024) rem
      rwa [show 21504+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page22 (j%1024) rem
      rwa [show 22528+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page23 (j%1024) rem
      rwa [show 23552+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page24 (j%1024) rem
      rwa [show 24576+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page25 (j%1024) rem
      rwa [show 25600+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page26 (j%1024) rem
      rwa [show 26624+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page27 (j%1024) rem
      rwa [show 27648+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page28 (j%1024) rem
      rwa [show 28672+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page29 (j%1024) rem
      rwa [show 29696+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page30 (j%1024) rem
      rwa [show 30720+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page31 (j%1024) rem
      rwa [show 31744+(j%1024)=j by omega] at found
  have d : j=0 ∨ ¬(32*j+1)∣residual := of_decide_eq_true clear
  rcases d with e | e
  · have := hp.two_le
    omega
  · exact e (eq ▸ hr)

end DirectFortyOneFloor

end

section

/- The seven slots forced at the 41 layer contradict the 182ppm bound. -/
namespace DirectFortyOne

theorem impossible {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n) (ha48 : 48≤padicValNat 2 n)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬41∣u := by
  intro hd
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*41)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ DirectFourCardinal.lift_four hd hu hp
  obtain ⟨r,hpr,hr,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3
    DirectFortyOneFloor.residual (by decide +kernel)
  have rlarge := DirectFortyOneFloor.lower hpr hr
  have memr := rep r hpr ((by decide : 5<1000000).trans_le rlarge) res
    (lift r (hr.trans (by decide +kernel : DirectFortyOneFloor.residual∣2^(16*41)+1)))
  have m7873 : 7873∈S := absent 7873 127 (by norm_num) (by decide) (lift 7873 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m65537 : 65537∈S := rep 65537 DirectLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m47402561 : 47402561∈S := rep 47402561 DirectLucas.prime_47402561 (by decide) (by decide) (lift 47402561 (by decide +kernel))
  have m591100350038949953 : 591100350038949953∈S := rep 591100350038949953 DirectLucas.prime_591100350038949953 (by decide) (by decide) (lift 591100350038949953 (by decide +kernel))
  have m1668576469005068046209 : 1668576469005068046209∈S := rep 1668576469005068046209 DirectLucas.prime_1668576469005068046209 (by decide) (by decide) (lift 1668576469005068046209 (by decide +kernel))
  have m506060190832207779694850270816882633281 : 506060190832207779694850270816882633281∈S := absent 506060190832207779694850270816882633281 17 DirectLucas.prime_506060190832207779694850270816882633281 (by decide) (lift 506060190832207779694850270816882633281 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let Q : Finset ℕ := {7873,65537,47402561,591100350038949953,1668576469005068046209,506060190832207779694850270816882633281}
  have no : r∉Q := fun h => (by decide +kernel : ∀x∈Q,¬x∣DirectFortyOneFloor.residual) r h hr
  have inc : Q⊆S := by
    intro z hz
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card : (insert r Q).card=7 := by rw [Finset.card_insert_of_notMem no]; decide +kernel
  have eqset := Finset.eq_of_subset_of_card_le (Finset.insert_subset memr inc) (cap.trans_eq card.symm)
  have seven : S.card=7 := eqset ▸ card
  have rl : ∀z∈S,7000≤z := by
    rw [←eqset]
    intro z hz
    rcases Finset.mem_insert.mp hz with e | e
    · exact e ▸ (by decide : 7000≤1000000).trans rlarge
    · exact (by decide +kernel : ∀x∈Q,7000≤x) z e
  have lo := DirectRate182.lower (B:={65537}) hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48
    (seven ▸ (by decide : 2≤7)) rl (Finset.singleton_subset_iff.mpr m65537)
    (by intro z hz; rw [Finset.mem_singleton.mp hz])
  simp only [Finset.sum_singleton,Nat.cast_ofNat] at lo
  rw [←eqset,Finset.prod_insert no] at lo
  let f := fun z : ℕ => (z:ℚ)/(z-1)
  let c : ℚ := 4/3*(7866/7862)
  have nonneg : 0≤∏z∈Q,f z := by decide +kernel
  have ur : f r ≤ (1000000:ℚ)/999999 := by
    have rq : (1000000:ℚ)≤r := by exact_mod_cast rlarge
    dsimp [f]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have rate := sub_le_sub_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right ur nonneg) 1) (by norm_num [c] : 0≤c)) (c/65537-2/(3*65537-2))
  have capRate : c*(((1000000:ℚ)/999999)*(∏z∈Q,f z)-1)-(c/65537-2/(3*65537-2)) ≤ 182/1000000 := by decide +kernel
  exact (not_lt_of_ge (rate.trans capRate)) lo

end DirectFortyOne

end

section

/- The 83 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. This uses the independently checked 41 and95
exclusions and the sharper inherited 182ppm bound. Other residual branches
remain separate. -/
namespace DirectFour83
open Finset DirectSixRates

theorem not_83 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (hc : S.card≤7) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬83∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := five_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 5≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_cases inside : z∈({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}:Finset ℕ)
    · exact (by decide : ∀q∈({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}:Finset ℕ),7000≤q) z inside
    · exact outside_floor sub (fun q hq => (adm q hq).2) fat hz inside
  have lo : (182:ℚ)/1000000 < rate S :=
    DirectRate182.lower (B:=S.filter (fun z => z%3=2)) hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha ((by decide : 2≤5).trans card) fl
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have no41 := DirectFortyOne.impossible hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha eqn odd hc
  have no95 := DirectFourCardinal.exclude_95 hn hS h2 h5 h19 floor small eqn odd hc
  have no7873 : 7873∉S := fun hz => no41 (seed_7873 (by simpa only [eqn] using pure 7873 hz (by decide)))
  have no12161 : 12161∉S := fun hz => no95 (seed_12161 (by simpa only [eqn] using pure 12161 hz (by decide)))
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
  have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
  apply (not_lt_of_ge (envelope hc sub fl ?_).le) lo
  intro z hz hout h229
  apply weight_bound (fl z hz) (fun he => no7873 (he ▸ hz)) (fun he => no12161 (he ▸ hz))
    (fun he => hout (by simp [he])) h229
  intro cut
  have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (cut.trans (by decide))
  exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
    cut odd no3 no7 no43 pp

end DirectFour83

end

section

/-
# Arithmetic for the 73 cofactor at binary index four

The candidate factors4673 and1137948235396559809 were located in the Cunningham
November2026 table for2^1168+1. This file checks their primality and seed
membership, then uses a complementary factor rather than assuming any complete
factorization or primality of the remaining huge cofactor. All finite rows
are ordinary kernel decisions.
-/
namespace DirectFour73Arithmetic
set_option maxRecDepth 6000 in
theorem prime_large : Nat.Prime 1137948235396559809 := by
  refine lucas_primality 1137948235396559809 (19 : ZMod 1137948235396559809)
    (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 1137948235396559809-1=2^6*3*13*73*349*86783*206203 by decide +kernel] at hd
  simp only [hq.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 349)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 86783)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 206203)).mp h
    subst q
    reduce_mod_char
    decide

set_option maxRecDepth 6000 in
def remainder : ℕ := (2^1168+1)/(4673*65537*1137948235396559809)

set_option maxRecDepth 6000 in
private theorem page0 : ∀ i : Fin 500,
    let j := 500*0+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page1 : ∀ i : Fin 500,
    let j := 500*1+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page2 : ∀ i : Fin 500,
    let j := 500*2+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page3 : ∀ i : Fin 500,
    let j := 500*3+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page4 : ∀ i : Fin 500,
    let j := 500*4+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page5 : ∀ i : Fin 500,
    let j := 500*5+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page6 : ∀ i : Fin 500,
    let j := 500*6+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page7 : ∀ i : Fin 500,
    let j := 500*7+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page8 : ∀ i : Fin 500,
    let j := 500*8+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page9 : ∀ i : Fin 500,
    let j := 500*9+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page10 : ∀ i : Fin 500,
    let j := 500*10+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page11 : ∀ i : Fin 500,
    let j := 500*11+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page12 : ∀ i : Fin 500,
    let j := 500*12+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page13 : ∀ i : Fin 500,
    let j := 500*13+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page14 : ∀ i : Fin 500,
    let j := 500*14+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page15 : ∀ i : Fin 500,
    let j := 500*15+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page16 : ∀ i : Fin 500,
    let j := 500*16+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page17 : ∀ i : Fin 500,
    let j := 500*17+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page18 : ∀ i : Fin 500,
    let j := 500*18+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page19 : ∀ i : Fin 500,
    let j := 500*19+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page20 : ∀ i : Fin 500,
    let j := 500*20+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page21 : ∀ i : Fin 500,
    let j := 500*21+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page22 : ∀ i : Fin 500,
    let j := 500*22+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page23 : ∀ i : Fin 500,
    let j := 500*23+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page24 : ∀ i : Fin 500,
    let j := 500*24+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page25 : ∀ i : Fin 500,
    let j := 500*25+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page26 : ∀ i : Fin 500,
    let j := 500*26+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page27 : ∀ i : Fin 500,
    let j := 500*27+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page28 : ∀ i : Fin 500,
    let j := 500*28+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page29 : ∀ i : Fin 500,
    let j := 500*29+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page30 : ∀ i : Fin 500,
    let j := 500*30+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page31 : ∀ i : Fin 500,
    let j := 500*31+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page32 : ∀ i : Fin 500,
    let j := 500*32+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page33 : ∀ i : Fin 500,
    let j := 500*33+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page34 : ∀ i : Fin 500,
    let j := 500*34+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page35 : ∀ i : Fin 500,
    let j := 500*35+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page36 : ∀ i : Fin 500,
    let j := 500*36+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page37 : ∀ i : Fin 500,
    let j := 500*37+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page38 : ∀ i : Fin 500,
    let j := 500*38+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page39 : ∀ i : Fin 500,
    let j := 500*39+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page40 : ∀ i : Fin 500,
    let j := 500*40+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page41 : ∀ i : Fin 500,
    let j := 500*41+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page42 : ∀ i : Fin 500,
    let j := 500*42+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page43 : ∀ i : Fin 500,
    let j := 500*43+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page44 : ∀ i : Fin 500,
    let j := 500*44+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page45 : ∀ i : Fin 500,
    let j := 500*45+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page46 : ∀ i : Fin 500,
    let j := 500*46+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page47 : ∀ i : Fin 500,
    let j := 500*47+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page48 : ∀ i : Fin 500,
    let j := 500*48+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page49 : ∀ i : Fin 500,
    let j := 500*49+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page50 : ∀ i : Fin 500,
    let j := 500*50+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page51 : ∀ i : Fin 500,
    let j := 500*51+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page52 : ∀ i : Fin 500,
    let j := 500*52+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page53 : ∀ i : Fin 500,
    let j := 500*53+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page54 : ∀ i : Fin 500,
    let j := 500*54+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page55 : ∀ i : Fin 500,
    let j := 500*55+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page56 : ∀ i : Fin 500,
    let j := 500*56+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page57 : ∀ i : Fin 500,
    let j := 500*57+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page58 : ∀ i : Fin 500,
    let j := 500*58+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page59 : ∀ i : Fin 500,
    let j := 500*59+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page60 : ∀ i : Fin 500,
    let j := 500*60+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page61 : ∀ i : Fin 500,
    let j := 500*61+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem page62 : ∀ i : Fin 500,
    let j := 500*62+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

set_option maxRecDepth 6000 in
private theorem remainder_not_small {j : ℕ} (hj : j < 31250) (hn : j ≠ 0) :
    ¬(32*j+1)∣remainder := by
  have hb : j/500<63 := by omega
  let i : Fin 500 := ⟨j%500,Nat.mod_lt _ (by decide)⟩
  interval_cases h : j/500
  · have ht := page0 i
    have he : 500*0+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page1 i
    have he : 500*1+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page2 i
    have he : 500*2+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page3 i
    have he : 500*3+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page4 i
    have he : 500*4+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page5 i
    have he : 500*5+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page6 i
    have he : 500*6+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page7 i
    have he : 500*7+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page8 i
    have he : 500*8+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page9 i
    have he : 500*9+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page10 i
    have he : 500*10+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page11 i
    have he : 500*11+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page12 i
    have he : 500*12+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page13 i
    have he : 500*13+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page14 i
    have he : 500*14+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page15 i
    have he : 500*15+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page16 i
    have he : 500*16+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page17 i
    have he : 500*17+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page18 i
    have he : 500*18+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page19 i
    have he : 500*19+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page20 i
    have he : 500*20+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page21 i
    have he : 500*21+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page22 i
    have he : 500*22+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page23 i
    have he : 500*23+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page24 i
    have he : 500*24+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page25 i
    have he : 500*25+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page26 i
    have he : 500*26+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page27 i
    have he : 500*27+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page28 i
    have he : 500*28+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page29 i
    have he : 500*29+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page30 i
    have he : 500*30+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page31 i
    have he : 500*31+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page32 i
    have he : 500*32+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page33 i
    have he : 500*33+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page34 i
    have he : 500*34+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page35 i
    have he : 500*35+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page36 i
    have he : 500*36+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page37 i
    have he : 500*37+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page38 i
    have he : 500*38+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page39 i
    have he : 500*39+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page40 i
    have he : 500*40+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page41 i
    have he : 500*41+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page42 i
    have he : 500*42+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page43 i
    have he : 500*43+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page44 i
    have he : 500*44+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page45 i
    have he : 500*45+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page46 i
    have he : 500*46+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page47 i
    have he : 500*47+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page48 i
    have he : 500*48+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page49 i
    have he : 500*49+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page50 i
    have he : 500*50+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page51 i
    have he : 500*51+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page52 i
    have he : 500*52+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page53 i
    have he : 500*53+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page54 i
    have he : 500*54+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page55 i
    have he : 500*55+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page56 i
    have he : 500*56+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page57 i
    have he : 500*57+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page58 i
    have he : 500*58+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page59 i
    have he : 500*59+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page60 i
    have he : 500*60+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page61 i
    have he : 500*61+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page62 i
    have he : 500*62+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)

set_option maxRecDepth 6000 in
theorem remainder_large {q : ℕ} (hq : q.Prime) (hd : q∣remainder) : 1000000 ≤ q := by
  by_contra! hlt
  have hs : q∣2^1168+1 := hd.trans (by decide +kernel : remainder∣2^1168+1)
  have hp : q ∣ (2^73)^(2^4)+1 := by simpa only [←pow_mul, show 73*2^4=1168 by decide] using hs
  have hq2 : q ≠ 2 := fun he => (by decide +kernel : ¬2∣remainder) (he ▸ hd)
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hp
  norm_num at hj
  have he : q=32*j+1 := by omega
  have hj0 : j≠0 := by have := hq.two_le; omega
  exact remainder_not_small (by omega : j<31250) hj0 (he ▸ hd)

set_option maxRecDepth 6000 in
theorem remainder_mod_three : remainder%3=2 := by decide +kernel

set_option maxRecDepth 6000 in
theorem remainder_avoids : ¬4673∣remainder ∧ ¬65537∣remainder ∧
    ¬1137948235396559809∣remainder := by decide +kernel

end DirectFour73Arithmetic

end

section

/- Actual forced support for the 73 layer at index four. The unique-supplier
and seed-repeat principles are @adammcarter's, through @overhex #70377.
The new complementary residue-two divisor is used without certifying any
complete factorization of its numerator. -/
namespace DirectFour73
open Finset DirectFour73Arithmetic

private theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem four_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n) (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 73∣u) :
    ∃r,1000000≤r ∧ r≠1137948235396559809 ∧ r%3=2 ∧
      ({4673,65537,1137948235396559809,r}:Finset ℕ)⊆S := by
  have occupied := (DirectSevenRules.forced hn hS h2 h19 floor small).2
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*73)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 4673∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 1137948235396559809∈S := occupied _ prime_large (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide)
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 remainder remainder_mod_three
  have rb := remainder_large hpr hr
  have rd : r∣2^(16*73)+1 := hr.trans (by decide +kernel : remainder∣2^(16*73)+1)
  have rs : r∈S := rep r hpr ((by decide : 5<1000000).trans_le rb) hr3 (lift _ rd)
  have ne : r≠1137948235396559809 := fun he => remainder_avoids.2.2 (he ▸ hr)
  refine ⟨r,rb,ne,hr3,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

end DirectFour73

end

section

/- A four-member discounted envelope at index four and cofactor73.
The generic rate/partial-product machinery is credited to @overhex and the
canonical ancestor authors. The variable fourth member only needs the stated
residue and lower bound; no primality of a giant numerical factor is assumed. -/
namespace DirectFour73
open Finset DirectSixRates

private theorem residue_weight {z L : ℕ} (hL : 2≤L) (hz : L≤z) (hr : z%3=2) :
    weight z ≤ (3/1000)*(4/3*(7866/7862))/((L:ℚ)-1)+
      (4/3*(7866/7862))/((L:ℚ)*((L:ℚ)-1))+2/(3*(L:ℚ)-2) := by
  have hx : (L:ℚ)≤z := by exact_mod_cast hz
  have hy : (2:ℚ)≤L := by exact_mod_cast hL
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/((L:ℚ)*((L:ℚ)-1)) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by nlinarith) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/(3*(L:ℚ)-2) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  dsimp [c] at *
  linarith

theorem outside_weight {z : ℕ} (h : 144577≤z ∨ (113001≤z ∧ z%3=2)) :
    weight z ≤ 93/10000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 144577 (by decide) h).trans (by norm_num)
  · exact (residue_weight (by decide : 2≤113001) h r).trans (by norm_num)

theorem pair_cap {S : Finset ℕ}
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h4673 : 4673∈S) (h65537 : 65537∈S) : S.card≤5 := by
  by_contra! hc
  have sub : ({4673,65537}:Finset ℕ)⊆S := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le sub hc floor).trans fat
  norm_num at hb

theorem outside_floor {S : Finset ℕ} {r q : ℕ}
    (hT : ({4673,65537,1137948235396559809,r} : Finset ℕ) ⊆ S)
    (hr : 1000000≤r) (hne : r≠1137948235396559809)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (hq : q∈S) (hn : q∉({4673,65537,1137948235396559809,r} : Finset ℕ)) :
    113001≤q := by
  have rn1 : r≠4673 := by omega
  have rn2 : r≠65537 := by omega
  have hcard : 5≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    simpa [rn1,rn2,hne,Ne.symm rn1,Ne.symm rn2,Ne.symm hne] using hh
  have sub : ({4673,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠4673 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq8 : (8:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hnq : q≤113000 := by omega
  have hbound : (q:ℚ)≤113000 := by exact_mod_cast hnq
  rw [div_le_iff₀ (show (0:ℚ)<4666*(65530*((q:ℚ)-2-5)) by nlinarith)] at hb
  nlinarith

theorem envelope {S : Finset ℕ} {r : ℕ} (hc : S.card≤5)
    (hT : ({4673,65537,1137948235396559809,r} : Finset ℕ) ⊆ S)
    (hr : 1000000≤r) (hne : r≠1137948235396559809) (hr3 : r%3=2)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({4673,65537,1137948235396559809,r} : Finset ℕ) →
      144577≤z ∨ (113001≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {4673,65537,1137948235396559809,r}
  have rn1 : r≠4673 := by omega
  have rn2 : r≠65537 := by omega
  have hTc : T.card=4 := by simp [T,Ne.symm rn1,Ne.symm rn2,Ne.symm hne]
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 93/10000000 := by
    calc _ ≤ ∑_z∈S\T, (93/10000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(93/10000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have rb : weight r ≤ 671/1000000000 :=
    (residue_weight (by decide : 2≤1000000) hr hr3).trans (by norm_num)
  have tb : (∑z∈T,weight z) ≤ weight 4673+weight 65537+weight 1137948235396559809+671/1000000000 := by
    simp [T,Ne.symm rn1,Ne.symm rn2,Ne.symm hne]
    linarith
  have endpoint : (93/10000000:ℚ)+weight 4673+weight 65537+weight 1137948235396559809+671/1000000000 < 164/1000000 := by norm_num [weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

end DirectFour73

end

section

/-
# Index-four direct-seed finite sieve

The general odd-part transfer is copied byte-for-byte from @overhex PR #70377,
head 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e, with its prior #65535 order-method
credit retained. The new finite rows classify all prime seed divisors below
280000 when the odd cofactor avoids3 and7. No physical bound is assumed here.
All finite decisions use the Lean kernel, not native_decide.
-/
/- Narrow replacement for the full index-four menu used by the 73 exclusion.
Only 113001 <= p < 144577 is needed. The 986 exact rows check an odd-part
transfer credited to @overhex #70377 (head 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e),
which in turn credits the #65535 order method. Every decision uses the kernel.
No primality oracle or unproved finite sieve is used. -/
namespace DirectFour73Window

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem rows : (List.range 986).all (fun i : ℕ =>
    let j := 3532+i
    let p := 32*j+1
    let v := j/j.gcd (42^14)
    decide (v%2=1 ∧ p-1∣16*v*(2*(42^14)) ∧
      (p∣2^(16*v)+1 → p%3=2))) = true := by decide +kernel

theorem residue_two {p u : ℕ} (hp : p.Prime)
    (lo : 113001≤p) (hi : p<144577)
    (hu : Odd u) (h3 : ¬3∣u) (h7 : ¬7∣u)
    (hd : p∣2^(16*u)+1) : p%3=2 := by
  have hd' : p∣(2^u)^(2^4)+1 := by
    simpa [←pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have eqn : p=32*j+1 := by omega
  have jl : 3532≤j := by omega
  have ju : j-3532<986 := by omega
  have row := List.all_eq_true.mp rows (j-3532) (List.mem_range.mpr ju)
  have je : 3532+(j-3532)=j := by omega
  simp only [je,←eqn,decide_eq_true_eq] at row
  obtain ⟨hv,hm,imp⟩ := row
  have cop : u.Coprime (42^14) := by
    apply Nat.Coprime.pow_right
    change u.Coprime (2*3*7)
    exact ((Nat.coprime_two_right.mpr hu).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
      (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm)
  exact imp (neg_one_at_odd_part hp (by omega) hu
    ⟨(j/j.gcd (42^14))/2,by omega⟩ hm cop hd)

end DirectFour73Window

end

section

/- The 73 divisor of the odd cofactor is impossible in the pure index-four
physical branch. The admissibility product itself supplies the five-slot
bound; no external seven-prime theorem or complete factorization is needed.
This compact port replaces only the previous full-menu invocation by a narrow
986-row residue theorem; the physical theorem and all other proof steps are unchanged.
The necessary discounted bound is the registered ancestor's, and the new
source/menu allocation is separate from @overhex #70377's residual split. -/
namespace DirectFour73
open Finset DirectSixRates

set_option maxRecDepth 6000 in
theorem not_73 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬73∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  obtain ⟨r,hr,hne,hr3,sub⟩ := four_forced hn hS h2 h5 h19 floor small eqn odd hd
  have rn1 : r≠4673 := ne_of_gt ((by decide : 4673<1000000).trans_le hr)
  have rn2 : r≠65537 := ne_of_gt ((by decide : 65537<1000000).trans_le hr)
  have card : 4≤S.card := by
    have h := card_le_card sub
    simpa [Ne.symm rn1,Ne.symm rn2,Ne.symm hne] using h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have cap := pair_cap (fun z hz => (adm z hz).2) fat (sub (by simp)) (sub (by simp))
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤4).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
  apply (not_lt_of_ge (envelope cap sub hr hne hr3 fl ?_).le) lo
  intro z hz hout
  by_cases big : 144577≤z
  · exact Or.inl big
  have hl : z<144577 := Nat.lt_of_not_ge big
  have above := outside_floor sub hr hne (fun z hz => (adm z hz).2) fat hz hout
  have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
  exact Or.inr ⟨above,DirectFour73Window.residue_two ((hS z).mp hz).1
    above hl odd no3 no7 pp⟩

end DirectFour73

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- Four forced repeated divisors of the fixed seed2^272+1.
FactorDB/Cunningham supply integer hints; all primality and divisibility claims
are kernel checked. The physical seed/successor rules are @adammcarter's,
through @overhex70377 and DirectSevenRules. -/
namespace DirectSeventeen
open Finset

private theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem four_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 17∣u) :
    ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}:Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p:ℕ) (hp:p∣2^(16*17)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 5441∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 335631827046798245410603730138717057∈S := rep _
    DirectLucas.prime_335631827046798245410603730138717057
    (by decide) (by decide) (lift _ (by decide +kernel))
  have d : 63406006407727721042109834220642811713∈S := absent _ 839
    DirectLucas.prime_63406006407727721042109834220642811713 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

private theorem period_five {u:ℕ} (root : 35521∣2^(16*u)+1) : 5∣u := by
  have cycle : (2^16)^370 ≡ 1 [MOD 35521] := by decide +kernel
  have table : ∀ i:Fin 370,35521∣(2^16)^i.val+1 → 5∣i.val := by decide +kernel
  have hm := (cycle.pow (u/370)).mul_right ((2^16)^(u%370))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := table ⟨u%370,Nat.mod_lt _ (by decide)⟩ hr
  rw [←Nat.div_add_mod u 370]
  exact dvd_add ((by decide : 5∣370).trans (dvd_mul_right 370 (u/370))) hmod

theorem companion_35521 {n u:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS:∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2:2∣n) (h19:19∣n)
    (floor:∀z∈S,2100≤z)
    (small:∀q:ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn:padicValNat 2 n=16*u) (hu:Odd u) (seed:35521∣2^padicValNat 2 n+1) :
    414721∈S := by
  have h5 : 5∣u := period_five (eqn ▸ seed)
  have hd : 414721∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu h5 (by decide +kernel)
  exact (DirectSevenRules.forced hn hS h2 h19 floor small).1 _ 11
    DirectLucas.prime_414721 (by decide) hd
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

end DirectSeventeen

end

section

/- A four-witness discounted envelope for the index-four17 branch.
Adapted from our checked Four109Rate proof pattern, with new exact constants.
The Euler and discounted-rate inequalities are @drdedge/@overhex's registered
machinery; only the finite support allocation and rational endpoints are new. -/
namespace DirectSeventeen
open Finset DirectSixRates

private theorem residue_weight {z : ℕ} (hz : 24000≤z) (hr : z%3=2) :
    weight z ≤ 30/1000000 := by
  have hx : (24000:ℚ)≤z := by exact_mod_cast hz
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/23999 :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/(24000*23999) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/71998 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  have hn : (3/1000)*c/23999+c/(24000*23999)+2/71998 < (30:ℚ)/1000000 := by norm_num [c]
  linarith

theorem outside_weight {z : ℕ} (h : 50000≤z ∨ (24000≤z ∧ z%3=2)) :
    weight z ≤ 30/1000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 50000 (by decide) h).trans (by norm_num)
  · exact residue_weight h r

theorem small_envelope {S : Finset ℕ} (hc : S.card≤5)
    (hT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) →
      50000≤z ∨ (24000≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}
  have hTc : T.card=4 := by decide
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 30/1000000 := by
    calc _ ≤ ∑_z∈S\T, (30/1000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(30/1000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have endpoint : (30/1000000:ℚ)+∑z∈T,weight z < 164/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

theorem six_envelope {S : Finset ℕ} (hc : S.card=6)
    (floor : ∀z∈S, S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h5441 : 5441∈S) (h65537 : 65537∈S) : rate S < 164/1000000 := by
  have he := KernelRestriction.euler_bound floor fat
  rw [hc] at he
  norm_num at he
  have sub : ({5441,65537}:Finset ℕ) ⊆ S.filter (fun z => z%3=2) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h5441,h65537]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun z:ℕ =>
    (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2)) sub (by
      intro z hz _
      have h := floor z (mem_filter.mp hz).1
      rw [hc] at h
      have hx : (9:ℚ)≤z := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith)
  norm_num at hs
  norm_num [rate,prod_div_distrib,sum_sub_distrib]
  linarith

theorem outside_floor {S : Finset ℕ}
    (hT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ)) :
    24000≤q := by
  have hcard : 5≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({5441,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠5441 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (8:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq24 : (q:ℚ)≤24000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<5434*(65530*((q:ℚ)-2-5)) by nlinarith)] at hb
  nlinarith

theorem pair_card_le_six {S:Finset ℕ}
    (floor:∀z∈S,S.card+3≤z)
    (fat:∏z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5441:5441∈S) (h65537:65537∈S) : S.card≤6 := by
  by_contra h
  have hseven : 7≤S.card := by omega
  have sub : ({5441,65537}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le sub hseven floor).trans fat
  norm_num at hb


end DirectSeventeen

end

section

/- The 17 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. The inherited admissibility and the
actual discounted necessary rate are used explicitly. No uniform bound or
remaining index-four case is asserted. -/
namespace DirectSeventeen
open Finset DirectSixRates

private theorem menu_residue {q:ℕ}
    (hm:q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177}:Finset ℕ))
    (lo:24000≤q) (hi:q<50000) (ne:q≠35521) : q%3=2 := by
  have table : ∀q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177}:Finset ℕ),24000≤q → q<50000 → q≠35521 → q%3=2 := by decide +kernel
  exact table q hm lo hi ne

theorem not_seventeen {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬17∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := four_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 4≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤4).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  have hc := pair_card_le_six (fun z hz => (adm z hz).2) fat
    (sub (by simp)) (sub (by simp))
  by_cases five : S.card≤5
  · have no35521 : 35521∉S := by
      intro hm
      have h414 := companion_35521 hn hS h2 h19 floor small eqn odd (pure _ hm (by decide))
      have hs : ({35521,414721,5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}:Finset ℕ) ⊆ S :=
        insert_subset hm (insert_subset h414 sub)
      have hcount := card_le_card hs
      norm_num at hcount
      clear * - hcount five
      omega
    have rep := DirectEight.seed_repeats hn hS h2 h5 floor
    obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
    have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
    apply (not_lt_of_ge (small_envelope five sub fl ?_).le) lo
    intro z hz hout
    by_cases big : 50000≤z
    · exact Or.inl big
    · have hl : z<50000 := Nat.lt_of_not_ge big
      have above := outside_floor sub (fun z hz => (adm z hz).2) fat hz hout
      have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
      have menu := DirectFourMenu.menu ((hS z).mp hz).1
        ((by decide : 2<2100).trans_le (floor z hz)) (hl.trans (by decide)) odd no3 no7 no43 pp
      exact Or.inr ⟨above,menu_residue menu above hl (fun he => no35521 (he ▸ hz))⟩
  · have six : S.card=6 := by clear * - hc five;omega
    exact (not_lt_of_ge (six_envelope six (fun z hz => (adm z hz).2) fat
      (sub (by simp)) (sub (by simp))).le) lo

end DirectSeventeen

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/


end

section

/- The 31 layer forces six repeated primes. Any additional member is bounded
below by the exact admissibility product for seven slots. -/
namespace DirectThirtyOne
open Finset

def required : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441}

theorem forced {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n) (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 31∣u) : required⊆S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (h : p∣2^(16*31)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ DirectFourCardinal.lift_four hd hu h
  have mem5953 : 5953∈S := absent 5953 13 (by norm_num) (by decide) (lift 5953 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem65537 : 65537∈S := rep 65537 DirectLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have mem251969 : 251969∈S := rep 251969 DirectLucas.prime_251969 (by decide) (by decide) (lift 251969 (by decide +kernel))
  have mem19301855478655894221313 : 19301855478655894221313∈S := absent 19301855478655894221313 37 DirectLucas.prime_19301855478655894221313 (by decide) (lift 19301855478655894221313 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem32206359010364528536290817 : 32206359010364528536290817∈S := absent 32206359010364528536290817 61 DirectLucas.prime_32206359010364528536290817 (by decide) (lift 32206359010364528536290817 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem15624307475317816130204755452289007981717441 : 15624307475317816130204755452289007981717441∈S := rep 15624307475317816130204755452289007981717441 DirectLucas.prime_15624307475317816130204755452289007981717441 (by decide) (by decide) (lift 15624307475317816130204755452289007981717441 (by decide +kernel))
  intro z hz
  simp only [required,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem extra_floor {S : Finset ℕ} (inc : required⊆S) (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097) {z : ℕ} (hz : z∈S)
    (outside : z∉required) : 308343≤z := by
  have sub := Finset.insert_subset hz inc
  have count : 7≤S.card := by
    have h := Finset.card_le_card sub
    rwa [Finset.card_insert_of_notMem outside,show required.card=6 by decide +kernel] at h
  let f := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-7)
  have bound := (DirectSixClosure.partial_product_le sub count (fun p hp => (adm p hp).2)).trans fat
  change (∏p∈insert z required,f p) ≤ 2101/2097 at bound
  rw [Finset.prod_insert outside] at bound
  by_contra! small
  have low : (128:ℚ)≤z := by exact_mod_cast (adm z hz).1
  have high : (z:ℚ)≤308342 := by exact_mod_cast (show z≤308342 by omega)
  have anti : f 308342≤f z := by
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have mul := mul_le_mul_of_nonneg_right anti (by decide +kernel : 0≤∏p∈required,f p)
  exact (not_le_of_gt (by decide +kernel : (2101:ℚ)/2097 < f 308342 * ∏p∈required,f p)) (mul.trans bound)

theorem source_pair {S : Finset ℕ} (inc : required⊆S) (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097) {z : ℕ} (hz : z∈S) (low : z<250100) :
    z=5953 ∨ z=65537 := by
  have mem : z∈required := by
    by_contra outside
    exact (not_lt_of_ge (extra_floor inc adm fat hz outside)) (low.trans (by decide))
  exact (by decide +kernel : ∀x∈required,x<250100 → x=5953 ∨ x=65537) z mem low

end DirectThirtyOne

end

section

/- The only surviving anchor at index four forces 31 into the odd cofactor. -/
namespace DirectLastCase

theorem thirty_one {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    31∣u := by
  obtain ⟨d,hd,du⟩ := Direct229.alternatives hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hthick hc pure ha hu
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((DirectFour73.not_73 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu pure) du).elim
  · exact ((DirectSeventeen.not_seventeen hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu pure) du).elim
  · exact du
  · exact ((DirectFour109.not_109 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hc ha hu pure) du).elim
  · exact ((DirectFortyOne.impossible hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu hc) du).elim
  · exact ((DirectFourCardinal.exclude_95 hn hS h2 h5 h19 floor small ha hu hc) du).elim
  · exact ((DirectFour83.not_83 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hc ha hu pure) du).elim

theorem profile {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    31∣u ∧ DirectThirtyOne.required⊆S ∧ (∀z∈S,z∉DirectThirtyOne.required → 308343≤z) ∧
    (∀z∈S,z<250100 → z=5953 ∨ z=65537) := by
  have div31 := thirty_one hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hthick hc pure ha hu
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have inc := DirectThirtyOne.forced hn hS h2 h5 h19 floor small ha hu div31
  exact ⟨div31,inc,fun _ hz extra => DirectThirtyOne.extra_floor inc hadm hfat hz extra,
    fun _ hz low => DirectThirtyOne.source_pair inc hadm hfat hz low⟩

end DirectLastCase

end

section

/- A fixed source suffices: the original problem is exactly a uniform
bound on the odd cofactor v of a=496v in the six-prime support profile. -/
namespace DirectLastCase

def Remaining : Prop :=
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 7 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ v : ℕ, padicValNat 2 n=496*v → Odd v → DirectThirtyOne.required⊆S → v≤V

theorem fixed_source_iff_remaining : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 ↔ Remaining := by
  constructor
  · intro original
    obtain ⟨A,hA⟩ := original ⟨5953,by decide⟩
    refine ⟨A,?_⟩
    intro n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783
      ha thick hc pure v eqn hv inc
    have m := inc (by decide +kernel : 5953∈DirectThirtyOne.required)
    have no512 : ¬512∣padicValNat 2 n := by
      rintro ⟨k,ek⟩
      obtain ⟨j,ej⟩ := hv
      clear * - eqn ej ek
      omega
    have bound := hA n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783
      ha thick (hc.trans (by decide)) m (by decide) pure (fun d => no512 ((by decide : 512∣2048).trans d)) no512
    exact (show v≤padicValNat 2 n by clear * - eqn; omega).trans bound
  · rintro ⟨V,hV⟩
    apply DirectCaseProofs.fixed_source_iff_four.mpr
    intro r
    refine ⟨496*V,?_⟩
    intro n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick ten _ _ pure u eqn odd _
    have seven := DirectSevenBound.physical n hn S hs adm fat h3 h5 h7 h19 h31 small h223 h991 h1783
      ha (ten.trans (by decide))
    obtain ⟨div31,inc,_,_⟩ := profile hn hs adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha thick seven pure eqn odd
    obtain ⟨v,ev⟩ := div31
    have vo := (Nat.odd_mul.mp (ev ▸ odd)).2
    have ex : padicValNat 2 n=496*v := by rw [eqn,ev,←Nat.mul_assoc]
    have bv := hV n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick seven pure v ex vo inc
    exact ex ▸ Nat.mul_le_mul_left 496 bv

end DirectLastCase

end
end

section
/-
# Excluding the fixed-source branch of Erdős 1052

The final theorem has exactly
the type of the first registered child of reduction #57115.

For odd part 5953, the smallest eligible leaf would be 11905 = 5 * 2381.
A prime leaf therefore starts at least two powers of two later. This saves
more than 168 parts per million in the Euler product estimate. A support
of at least six repeated primes containing 5953 then has rate at most 115
parts per million, while the physical path constraints require more than
164. The preceding sections establish the required six-prime support for
the final possible index. This proves only the fixed-source branch.

The physical product and path bounds are specialized from #57115, including
the earlier Euler/path arguments by @drdedge and @sanchan. The preceding
proofs include @overhex's index reduction and @AlfredMelson's seven-prime
bound.
-/

section

/- A missing prime leaf sharpens the smooth kernel contribution at5953.
The proofs below adapt the canonical Erdos1052C11 fiber3/nleaf3 and the
KernelRestriction.discounted_sum from the #57115 analytic parent. The parent
credits @adammcarter ancestors, @drdedge Euler/path estimates and @overhex #70377.
The new saving uses the composite11905=5*2381 and remains valid when5953
is absent from the actual set of leaf odd parts. -/
namespace Direct5953Fiber
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

theorem fiber5953 (Q : Finset ℕ) (pr : ∀q∈Q,q.Prime)
    (hQ : ∀q∈Q, (q+1)%3=2 ∧ ∃k,1≤k ∧ q+1=2^k*5953) :
    ∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+1/17858 := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * 5953 ≤ 2 ^ k * 5953 := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * 5953 ≤ 2 ^ k' * 5953 := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * 5953 = 4 * (2 ^ k * 5953) := by ring
      omega
  have hge : ∀q∈Q,8*5953≤q+1 := by
    intro q hq
    obtain ⟨h3,k,hk,he⟩ := hQ q hq
    have hk3 : 3≤k := by
      by_contra! small
      have cases : k=1 ∨ k=2 := by omega
      rcases cases with rfl | rfl
      · have eq : q=11905 := by norm_num at he;omega
        exact (Nat.not_prime_of_dvd_of_lt (by decide : 5∣11905) (by decide) (by decide)) (eq ▸ pr q hq)
      · norm_num at he
        omega
    have hp := Nat.mul_le_mul_right 5953 (Nat.pow_le_pow_right (by decide : 1≤2) hk3)
    norm_num at hp
    omega
  have h := quad_tail Q.card Q (8*5953) rfl (by decide) hge hq4
  norm_num at h ⊢
  exact h

theorem fiber_refined {u : ℕ} (hu : 3≤u) (hu3 : u%3≠0) (Q : Finset ℕ)
    (pr : ∀q∈Q,q.Prime)
    (hQ : ∀q∈Q, (q+1)%3=2 ∧ ∃k,1≤k ∧ q+1=2^k*u) :
    ∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤
      1+(if u=5953 then 1/17858 else if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
  by_cases eq : u=5953
  · subst u
    simpa using fiber5953 Q pr hQ
  · simpa only [if_neg eq] using fiber3 hu hu3 Q hQ

theorem nleaf5953 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ) (pr : ∀q∈L,q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs <;> apply div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_refined (h3 u hu').1 (h3 u hu').2.1 _
      (fun q hq => pr q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (if u=5953 then 1/17858 else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]


end Direct5953Fiber

end

section

/- Mark5953 in an enlarged smooth envelope before applying its improved
fiber weight. This preserves the saving even if no actual leaf has odd part5953.
The argument adapts the canonical KernelRestriction.discounted_sum. -/
namespace Direct5953Fiber
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

theorem discounted_sum5953 {S B : Finset ℕ}
    (pr : ∀z∈S,z.Prime ∧ 2622≤z) (h5953 : 5953∈S)
    (incl : B⊆S) (bad : ∀z∈B,z%3=2) (U : Finset ℕ)
    (sm : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r:ℕ,r.Prime → r∣u → r∈S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑u∈U, if u=5953 then 1/17858 else if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
      c*((∏z∈S,(z:ℚ)/(z-1))-1) - ∑z∈B,(c/z-2/(3*(z:ℚ)-2)) - (c/5953-1/17858) := by
  intro c
  let C := insert 5953 B
  let V := U∪C
  let w := fun u:ℕ => if u=5953 then (1/17858:ℚ) else if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have vsm (u : ℕ) (h : u∈V) : u≠0 ∧ u≠1 ∧ ∀r:ℕ,r.Prime → r∣u → r∈S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have memS : u∈S := by
        rcases mem_insert.mp h with rfl | h
        · exact h5953
        · exact incl h
      have p := (pr u memS).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr hd => (Nat.prime_dvd_prime_iff_eq hr p).mp hd ▸ memS⟩
  have big {u : ℕ} (h : u∈V) : 2622≤u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u∈V) : 0≤w u := by
    have hu : (2622:ℚ)≤u := by exact_mod_cast big h
    dsimp [w]
    split_ifs <;> apply div_nonneg (by norm_num) (by linarith)
  have fee {u : ℕ} (h : u∈V) : w u≤c*(1/u) := by
    by_cases eq : u=5953
    · subst u
      norm_num [w,c]
    · have est := xw_le (c:=2622) (by decide) (big h)
      norm_num [c,w,eq] at est ⊢
      exact est
  have no : 5953∉B := by
    intro h
    have hb := bad 5953 h
    norm_num at hb
  let saving := fun u:ℕ => c*(1/u)-w u
  have sub := sum_le_sum_of_subset_of_nonneg (f:=saving)
    (show C⊆V from subset_union_right) (fun i hi _ => sub_nonneg.mpr (fee hi))
  have bes : (∑u∈B,saving u)=∑z∈B,(c/z-2/(3*(z:ℚ)-2)) := by
    apply sum_congr rfl
    intro z hz
    have ne : z≠5953 := fun he => no (he ▸ hz)
    simp [saving,w,ne,bad z hz,div_eq_mul_inv]
  have fees : (∑u∈V,w u)+(∑z∈B,(c/z-2/(3*(z:ℚ)-2)))+(c/5953-1/17858) ≤
      ∑u∈V,c*(1/u) := by
    have cs : (∑u∈C,saving u)=(c/5953-1/17858)+∑z∈B,(c/z-2/(3*(z:ℚ)-2)) := by
      rw [show C=insert 5953 B from rfl,sum_insert no,bes]
      simp [saving,w,div_eq_mul_inv]
    rw [cs,show (∑u∈V,saving u)=(∑u∈V,c*(1/u))-(∑u∈V,w u) from sum_sub_distrib ..] at sub
    linarith
  have one : 1∉V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z hz => (pr z hz).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r hp hd => (hp.not_dvd_one hd).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left
    (show (∑u∈V,1/(u:ℚ))≤(∏z∈S,(z:ℚ)/(z-1))-1 by linarith)
    (show 0≤c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U⊆V from subset_union_left)
    (fun i hi _ => non hi)
  change (∑u∈U,w u)≤_
  linarith

theorem nleaf_discounted {N B : Finset ℕ}
    (hN : ∀z∈N,z.Prime ∧ 2622≤z) (h5953 : 5953∈N)
    (incl : B⊆N) (bad : ∀z∈B,z%3=2)
    (hD1 : (4/3*(7866/7862):ℚ)*((∏z∈N,(z:ℚ)/(z-1))-1)-
      (∑z∈B,((4/3*(7866/7862):ℚ)/z-2/(3*(z:ℚ)-2)))-
      ((4/3*(7866/7862):ℚ)/5953-1/17858)<1)
    (L : Finset ℕ) (pr : ∀q∈L,q.Prime)
    (hL : ∀q∈L,2∣q+1 ∧ (q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    ∏q∈L,(((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1/(1-((4/3*(7866/7862):ℚ)*
      ((∏z∈N,(z:ℚ)/(z-1))-1)-(∑z∈B,((4/3*(7866/7862):ℚ)/z-2/(3*(z:ℚ)-2)))-
      ((4/3*(7866/7862):ℚ)/5953-1/17858))) := by
  apply nleaf5953 (fun z hz => ⟨(hN z hz).1,(by decide : 2100≤2622).trans (hN z hz).2⟩)
    _ hD1 ?_ L pr hL
  intro U hU
  exact discounted_sum5953 hN h5953 incl bad U hU

end Direct5953Fiber

end

section

/- # Leaf-product interfaces for the index-four 31 branch

The three proofs below are adapted from `KernelRestriction.master_refined`,
`obstruct_out`, and `obstruct_in` in the canonical #57115 parent. Their path
and numerical estimates are credited there to @drdedge (#43421), @sanchan
(#24494), and the Erdos1052C7/C11/C16 ancestors. The new interface replaces
only the smooth-sum estimate by a bound on the actual finite prime leaves.
In particular it preserves their primality, needed to remove composite
11905 from the 5953 fiber. The 7927-in and 7927-out scalar cutoffs are unchanged.
No finite fiber estimate or physical prime inclusion is asserted here.
-/
namespace DirectLeafMaster
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16
set_option maxRecDepth 6000 in
theorem master_product {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime) →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

set_option maxRecDepth 6000 in
theorem obstruct_out_product {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 239 else 424)/1000000) (hD : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime) →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - rate))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_product hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

set_option maxRecDepth 6000 in
theorem obstruct_in_product {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 2622 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 176 else 164) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime) →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - rate))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_product hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end DirectLeafMaster

end

section

/- The missing prime at 11905 contradicts the physical product estimate
when 5953 belongs to a repeated support of at least six primes. The physical
setup follows KernelRestriction.necessary in the canonical parent. -/
namespace DirectComplete
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16


theorem physical {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 6 ≤ S.card) (member : 5953∈S) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have ker (z : ℕ) (hz : z∈S) : 2622≤z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - card floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let rate : ℚ := c*((∏z∈S,(z:ℚ)/(z-1))-1)-(c/5953-1/17858)
  have sz : (6:ℚ)≤S.card := by exact_mod_cast card
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have div : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*9) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have cap : rate≤115/1000000 := by
    have b := mul_le_mul_of_nonneg_left (eu.trans div) (show 0≤c by norm_num [c])
    dsimp [rate,c] at *
    linarith only [b]
  have lt : rate<1 := cap.trans_lt (by norm_num)
  have hD := Direct5953Fiber.nleaf_discounted (B:=∅)
    (fun z hz => ⟨(hNS z hz).1,ker z hz⟩) member (empty_subset _)
    (by simp) (by simpa [rate,c] using lt)
  simp only [sum_empty,sub_zero] at hD
  by_cases m : 7927 ∈ P
  · apply DirectLeafMaster.obstruct_in_product hP hNS hK hKr hKK1 hNb 2622 (Or.inl rfl)
      ker raw rate lt (cap.trans ?_) hD E ((by decide : 20≤48).trans ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607
    split_ifs <;> norm_num
  · apply DirectLeafMaster.obstruct_out_product hP hNS hK hKr hKK1 hNb rate lt (cap.trans ?_)
      hD E ((by decide : 20≤48).trans ha) T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 n607 m
    split_ifs <;> norm_num

end DirectComplete

end

section

namespace DirectComplete

/-- No unitary perfect number satisfies the residual hypotheses with this repeated support. -/
theorem main : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := by
  apply DirectLastCase.fixed_source_iff_remaining.mpr
  refine ⟨0,?_⟩
  intro n hn _ S hs adm fat _ h3 h5 h7 h19 _ _ _ h31 small h223 h991 h1783 ha _ _ _ _ _ _ inc
  have card : 6≤S.card := by
    have b := Finset.card_le_card inc
    rwa [show DirectThirtyOne.required.card=6 by decide +kernel] at b
  exact (physical hn hs adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha card
    (inc (by decide +kernel : 5953∈DirectThirtyOne.required))).elim

end DirectComplete

end
end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 := DirectComplete.main
