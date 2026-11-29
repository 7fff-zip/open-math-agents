import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1
-- Shrinks step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3 (5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4,
-- the parent's sieve and exclusion criterion, and some prime 7 <= q <= 10000 divides a) to a single child.
--
-- The step carries the criterion: for odd q and any r with r | 2^(2q) + 1, r = 2 mod 3, 5 not dividing r, q does not
-- divide a.  For 957 of the 1148 primes q in [421, 10000], a known prime factor r of 2^(2q) + 1 with r = 2 mod 3
-- (factordb; the divisibility is re-checked in Lean by kernel arithmetic, no primality needed) excludes q (gbc_<i>,
-- gb_killS); 78 more are excluded by the parent's explicit list; primes up to 420 by the parent's sieve.
-- gb_v<i>, gb_cov: kernel computations that every prime in [421, 10000] is in R, killed, or in the list (trial
-- division by 2..103 rules out composite numbers).
--
-- R = the 113 primes q in [421, 10000] with no such r known.
-- H1..H2 (OPEN): the step with the final hypothesis narrowed to: some prime of the i-th part of R divides a
--   (R split in increasing order into 2 parts).
-- Each keeps all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1

-- H1: a prime of part 1 of R divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: a prime of part 2 of R divides a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 →
      ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_0 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 601 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 653 116673471615955250495594573135811240886324188129761242915544029656699856458302557265416070842833803773721563973361830433807413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 683 4247404264818657138999305956174050798533446150193040233 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 751 195074519591093 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 811 5336381 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 821 356378849959441965290887469317261822121 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 967 328781 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 977 415313933724293297909 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 983 58042290388362682867843450704105989041563718448695272948070108188381449993146029057104148286828648684412927427677660259424677410530229908996508124301790353418194439507243272190945388689581633894090335049216392917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 991 27749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1009 1291942943772106529500099325194662891337468227487983754043873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1019 223030353552686687144432969 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1021 2602302719893536465167937651457982266208076221947415075532269423818127857128021332728468925039095416430362814455676928193502636276871592970151602277352322065845053382144208431937683995240898925068693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1031 32993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1033 4133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1039 4157 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_1 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1049 4640777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1051 92489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1061 49459577 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1063 4253 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1069 9900693519731369541341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1087 4349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1091 2070456161 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1093 4373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1097 114089 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1103 525029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1109 115337 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1117 71514809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1123 4493 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1129 4517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1151 36833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1153 109361035361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_2 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1163 37217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1171 2384970647060589977 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1181 1369961 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1187 9497 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1193 55665356141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1201 2786321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1213 25893760589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1217 101979207156581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1223 68489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1229 9833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1231 34469 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1237 601825241 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1249 529577 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1259 28277141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1277 858916543349369 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1279 4290691997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_3 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1283 790966569629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1289 10313 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1291 5024694586458429351986046167371826130316951956646312584533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1297 5189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1301 947129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1303 67757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1307 684869 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1319 28736963309 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1321 57179215517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1327 5309 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1361 157877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1367 35427173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1373 123906905264936191900371461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1381 963517740819081137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1399 1163969 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1409 11273 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_4 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1423 5693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1427 713501 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1429 5717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1433 44461655778705001209464244077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1439 564089 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1447 4913817247313447742761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1451 133493 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1453 5813 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1459 30277164043193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1471 23537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1481 3424073 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1483 88843448429056637 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1487 11897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1489 59561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1493 47777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1499 36123396542237915182866917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_5 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1523 108020109149 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1531 108970457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1543 6173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1549 6197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1553 16733127737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1559 34925072803457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1567 6269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1571 691241 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1579 6317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1583 5654477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1597 6389 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1601 12809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1607 668513 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1609 5702297 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1613 13309353353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1619 12953 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_6 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1621 26675177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1627 45557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1657 26513 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1663 6653 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1667 38180969 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1669 603008777268061313 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1697 13577 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1699 67961 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1709 143081085509489246955773181518770172477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1721 96377 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1741 171393333624397704393043468680497 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1747 27953 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1753 7013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1759 1259804876441 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1777 7109 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1783 1889981 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_7 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1787 264375929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1789 49437032789 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1801 23233706849 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1811 14489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1823 58337 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1831 95213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1847 125597 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1861 1152455574353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1867 4382669950152869 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1873 877650341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1877 3210412279966649 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1879 7517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1889 30979601 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1907 948679334770882116578007929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1913 1591150987961 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1933 12195249347332865857250224356329 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_8 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 1949 5769041 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1951 54629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1973 6314120873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1987 7949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1993 1299437 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1997 3276805409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 1999 189513197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2003 250739578049 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2011 8749216180904912806133443465072809581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2017 8069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2027 16217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2029 8117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2053 45092093 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2063 10458818546153 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2069 41381 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2081 41621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_9 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2083 5082521 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2087 92053397 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2089 83561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2099 92357 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2111 16889 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2113 1216494706859915129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2129 451991976928000319496195197770521473 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2131 33584561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2137 1162529 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2141 31463442317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2143 8573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2153 272492464241 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2161 14170964957 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2179 409199473997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2203 379808347181 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2207 17657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_10 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2213 6890112263476709949340361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2221 35537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2237 393713 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2239 626921 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2243 71777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2269 63533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2273 2970352275668777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2281 26271537357151066722738558929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2287 196370969 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2293 9173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2309 2789273 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2311 64709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2333 7535768054561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2339 355529 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2341 1161137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2347 628997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_11 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2351 19936481 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2357 8572908156604109897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2371 493169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2377 237701 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2381 1490734577 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2383 9533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2389 2154144916285781 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2393 20464937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2399 105557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2411 18233804717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2417 48341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2423 69241721884469 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2437 9749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2447 254489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2459 4150793 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2467 1090384397 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_12 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2473 30018999965790886153076440284533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2477 6023200072877942388867645701 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2503 32448893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2521 61260733613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2531 20249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2539 101561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2543 5248331129200777661313368632169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2549 20393 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2551 530609 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2579 1482128893649 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2593 19115597 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2609 52181 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2617 73277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2621 435442457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2633 32059409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2647 10589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_13 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2663 3321336209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2671 42737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2677 10709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2683 10733 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2687 9468989 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2689 8218347677 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2693 6185527958513 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2699 25669713977 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2707 2553753293080683910301 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2711 86753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2713 10853 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2719 43014581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2729 54581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2731 305873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2741 21929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2749 476163146738767157 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_14 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2753 5629070695637 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2767 11069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2777 2288249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2789 39184289777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2791 212117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2797 27217428962674681829043685234697 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2801 22409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2803 11213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2819 293177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2833 45329 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2843 45021749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2851 250889 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2857 1279937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2861 160217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2879 35814761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2887 11549 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_15 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 2897 2204128525673029019500650719633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2903 58061 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2909 97660949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2917 81677 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2939 199853 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2953 11813 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2957 59141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2963 896781581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2969 23753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2971 125579422939736807686037 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 2999 3156176009027198657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3001 48017 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3011 1838247862229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3019 3034173155873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3023 31155638107459709352491501 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3037 12149 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_16 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3041 27355152184604175317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3049 12197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3061 2728244446186013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3067 12269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3079 12279053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3083 39825936273533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3089 27180876491110995953021 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3109 12437 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3119 64326257 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3121 162293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3137 25097 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3163 12653 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3167 633401 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3169 126761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3181 90556709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3187 50993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_17 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3191 370960133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3203 9557753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3209 934938838313 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3217 4163542550985749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3221 1185329 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3229 12917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3251 726692132140200599897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3253 1145057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3257 860772989 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3259 13037 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3271 225922317713 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3299 26393 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3301 1914581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3307 13229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3313 6692261 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3319 132761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_18 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3323 454651783349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3329 14088029267286578870123057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3331 1252457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3343 6943330769 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3359 16230689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3371 2534993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3373 11141233576769 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3389 61096879983878962087167678495516881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3407 68141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3413 313997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3433 250173846653 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3449 275014453813046402142561455636591297 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3457 13829 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3461 27689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3463 180077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3467 27737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_19 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3469 13877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3491 69821 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3499 13997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3517 1997657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3527 10736189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3529 183509 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3533 204271571684530077225394217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3539 2491457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3541 269117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3547 18955169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3557 4794508757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3559 31917113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3571 553747829 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3581 28649 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3583 57329 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3593 71861 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_20 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3607 1540362137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3613 824147144503988554097 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3617 68415036481349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3623 4289633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3631 16964033 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3637 14549 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3659 468353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3671 352612359059546154361361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3673 187469921 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3677 25079449253634630893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3691 103349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3697 47009129561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3701 22391591707893871342659907769 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3709 5756369 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3719 29753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3727 6745556933 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_21 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3733 42807175059609085373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3739 14957 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3767 1983807677 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3769 15077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3779 166502741 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3793 15173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3803 3189053567801 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3821 76421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3823 66233674182432392484521 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3833 20360897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3847 61553 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3851 30809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3853 15413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3877 2899997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3881 124193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3889 108893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_22 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 3907 15629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3911 2330957 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3917 10314912126759875021 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3919 7604772473 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3923 4315301 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3929 181079753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3931 298757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3943 15773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3967 13487801 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 3989 2400870079592861 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4001 4113029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4007 32057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4013 70321227629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4019 623766438589543103943377 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4021 11010803227108352729 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4027 64433 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_23 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4049 91362855953155577712473 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4051 11634473 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4057 16229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4073 88157612937517500029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4079 32633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4091 2349406284233 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4093 42593653517417 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4099 66485115391476389249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4111 411101 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4127 49210349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4133 479429 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4139 33113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4157 5951643413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4159 1164521 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4177 46431533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4201 4100177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_24 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4211 2235730892690987768319579173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4217 2563937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4219 168761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4229 197266639473571420355348531934209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4231 1780439904099281 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4241 11690231681 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4243 329219402474743110960197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4253 187133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4261 170441 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4271 4339337 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4273 17093 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4283 5276657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4289 3997349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4297 17189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4327 69233 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4337 242873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_25 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4339 27423363107993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4349 139169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4357 241706037518817880998138224132873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4363 44781833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4373 741526055787868053893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4391 35129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4409 2151593 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4421 4021111709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4423 70769 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4441 2071371221 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4447 17789 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4451 1437405941 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4457 27045077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4481 22458773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4483 233117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4493 27266838012480748713395744741 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_26 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4507 5534597 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4513 95386769 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4517 1961570489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4519 18077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4523 524669 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4547 6411470069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4567 18269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4583 398302339851893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4591 5031737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4597 603608147213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4603 18413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4621 64120997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4637 37097 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4639 3988792452390209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4643 15326521399539362321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4649 168941925481497924458436053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_27 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4651 212835537358194689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4657 13795039913 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4663 10585774733 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4673 8445770587913 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4679 93581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4691 37529 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4703 150497 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4721 653518589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4723 5459789 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4729 18917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4733 1350817133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4751 14804117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4759 19037 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4783 12531461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4787 325517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4789 19157 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_28 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4793 745215641 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4799 38393 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4801 5377121 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4813 726763001 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4817 1483637 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4831 1526597 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4861 69676087018583369 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4871 6084803847029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4889 1799153 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4909 137453 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4919 31737389 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4931 98621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4933 78929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4937 631937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4943 1641077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4951 2574521 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_29 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 4957 9598216054640670354621478841 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4969 496901 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4973 64596880254689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4987 19949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4993 19973 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 4999 19997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5003 259336441619837 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5009 400721 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5011 2378027901794561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5023 1528983820421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5039 524057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5051 263875783252905713 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5059 202361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5077 472485929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5081 135272763737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5087 19757909 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_30 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5099 54804053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5101 34627587593 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5107 7680929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5113 6033341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5119 20477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5147 19853810858477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5153 27991097 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5167 13227521 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5171 103421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5179 20717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5189 41513 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5197 20789 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5209 163039324697 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5231 151283652427421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5233 1373951884901 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5237 41897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_31 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5261 2609287649 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5273 9897927209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5279 6903985686461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5281 211241 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5297 2966321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5303 279913553 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5309 361013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5333 2668566971907340931584067515921409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5347 149717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5351 107021 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5381 463905308369 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5387 107741 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5393 605526041 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5413 49063433 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5417 3553553 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5419 47425202189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_32 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5431 1194821 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5437 508402997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5441 1262503143853481 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5443 21773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5449 610289 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5471 54224360820089 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5483 109661 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5503 22013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5507 18415409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5519 116804117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5527 22109 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5531 44249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5557 22229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5563 89009 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5569 22277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5573 8671589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_33 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5581 491129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5591 44729 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5623 3272296280549 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5639 361510590030674188698397492043213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5641 77800673 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5647 981943277201 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5651 3232373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5653 22613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5657 19052777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5659 22637 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5669 385493 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5683 1431813536459030177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5689 240803993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5693 318809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5701 159629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5711 10486538201 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_34 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5717 16068062993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5737 5323109873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5741 102703502366577930855865901417 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5743 22973 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5749 229961 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5779 23117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5783 31135673 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5791 92657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5801 37979939794245101 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5807 46457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5813 372137545340303432276337830141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5821 791657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5827 9315632614949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5839 23357 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5843 20871197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5849 608297 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_35 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 5857 163997 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5861 8768057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5867 464220509 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5869 30575008964364509 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5879 12671526053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5881 1152677 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5903 491730958349633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5923 379073 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5927 47417 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5953 23813 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5981 6253829297 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 5987 184327757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6007 24029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6011 578411391017008061 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6029 265277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6037 200224820817257 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_36 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6043 31423525504011315893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6047 28758142367926365299165412293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6053 5423489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6067 277465532789 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6073 97169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6079 24317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6089 7501649 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6091 1532436809669 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6101 48809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6113 1956161 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6121 905909 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6131 1152629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6133 24533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6143 6241289 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6151 27680529849629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6163 19155215356088032779549613877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_37 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6173 1017668241873209733401477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6197 347033 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6203 3069253019043689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6211 342201257 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6217 139534349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6221 151667981 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6229 24917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6247 24989 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6257 125141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6263 2707695317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6271 3110417 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6277 175757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6287 11418057852564677837 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6299 55914816401368222339553488877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6301 442712383956032981037601456457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6311 464400034289 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_38 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6317 126341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6323 386877936774377 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6329 1949333 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6337 25349 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6343 25373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6353 80403569 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6359 50873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6361 6405188970962356317389 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6367 25469 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6373 92943833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6379 178613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6389 8637929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6397 25589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6421 93748259589561749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6427 6272753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6449 1986293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_39 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6451 490277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6469 653420753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6473 129461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6481 648101 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6491 51929 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6521 599933 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6547 26189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6551 1756046228537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6553 350464152806673692141440733 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6569 4854799135367501 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6571 34405757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6577 26309 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6581 2655793191137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6599 527921 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6607 344860214117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6619 2326845242656768470101 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_40 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6637 59839193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6653 567394729962341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6659 788425601 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6661 1465421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6673 26693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6679 26717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6689 39187379703317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6691 1472181094095077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6701 53609 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6703 26813 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6709 990033713 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6719 84841248203069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6733 2358164519537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6737 341749550621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6763 5139881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6779 2404440473009 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_41 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6781 6415999465613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6791 21073326958660064436252096509 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6793 1086881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6803 158955381627150495559227335406256818221 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6823 109169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6827 54617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6829 24447821 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6833 1940573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6841 2191258388844207413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6857 4465169573485553 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6863 713753 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6869 126004937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6871 60222061313 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6883 110129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6899 634709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6907 18423980453 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_42 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 6911 21120017 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6917 302521913 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6947 3473501 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6949 7058244879516524549745564232501929977 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6959 3883411445170325175797 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6961 79765242286463080253 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6967 16739304353 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6971 453533261 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6977 55817 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6983 139661 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6991 782993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 6997 957178822790124214224548633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7001 56009 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7013 250051226899049 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7019 148718573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7027 28109 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_43 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7039 314389218172457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7043 394409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7057 28229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7069 28277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7079 481373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7109 56873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7121 171696111557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7127 2025778481 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7129 28517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7151 335189047986057267461116041544525378661 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7177 114833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7187 919937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7193 21902977052501612251922741 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7207 119376749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7213 548189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7219 30508453768649054921382533 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_44 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7229 5188414841113541 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7237 28949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7247 57977 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7253 664926029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7283 1893581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7297 554573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7307 38659407953 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7309 5560979561 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7331 2785781 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7333 29333 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7349 1410807078341 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7351 50230887743757980873 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7369 1798037 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7393 29573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7411 2875469 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7417 29669 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_45 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7433 190453621680508238107644869104230405617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7451 685493 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7457 954497 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7459 29837 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7477 3170249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7481 1316657 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7487 409001213609 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7489 1325133617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7499 20678616848602577135819715161 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7507 30029 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7523 46913429 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7529 573444838377941 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7537 1205921 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7541 23769233 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7547 603761 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7549 30197 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_46 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7559 281514570251633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7573 30293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7577 60617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7589 516053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7591 133179518528264249 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7621 64412693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7639 30557 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7643 611441 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7649 113202673824368206715461394693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7669 30677 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7673 154933217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7681 17359061 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7687 3448760220053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7699 83884512582722597909 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7703 154061 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7717 30869 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_47 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7723 30893 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7727 5439809 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7753 31013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7757 173198297 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7759 135606348416153 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7789 5826173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7793 155861 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7823 14740526082701 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7829 62633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7853 1455278223821 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7867 31469 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7877 248566613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7879 31517 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7883 19724653409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7907 639012113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7919 348437 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_48 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 7927 19216030949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7933 1364477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7937 1301669 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7949 496004976989 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7951 127217 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7963 52014317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 7993 31973 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8009 544613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8011 2050817 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8017 32069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8039 163866977 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8053 32213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8059 32237 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8069 64553 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8081 40695917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8089 47669303636627489145773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_49 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8093 453209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8101 22780013 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8111 162221 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8117 64937 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8161 326441 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8167 1015437943757729 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8171 32244044745288737 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8179 32717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8209 525377 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8219 21652635405686213 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8221 410237173289 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8231 85692776381 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8233 32933 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8237 33886099933106033 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8243 14804429 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8263 33053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_50 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8273 860393 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8287 33149 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8291 18139716986603557133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8293 132689 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8297 165941 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8311 2127617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8329 33317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8353 33413 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8363 290798237 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8369 167381 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8377 44524789031547953 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8419 4377881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8423 132411973539088193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8429 674321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8431 124824125057 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8443 33773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_51 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8447 67577 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8461 3707708956793 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8467 541889 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8501 2189151778973 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8521 2385881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8537 6849576581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8539 34157 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8563 34253 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8573 16642520547038741 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8581 875641967592984077 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8597 68777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8609 327865157 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8623 13158410716133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8627 172541 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8629 168714209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8641 449333 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_52 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8647 34589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8663 22728501874354141637 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8669 797549 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8677 4039892463793169 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8681 694481 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8689 34757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8693 278177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8699 69593 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8707 3208933380027958613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8713 139409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8719 34877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8731 139697 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8737 34949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8741 174821 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8747 577686869 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8753 571150757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_53 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8779 35117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8783 6174771336101 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8807 70457 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8819 15203957 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8821 6409578707621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8831 48802190117 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8837 86906946281 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8849 70793 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8861 337781321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8867 60827621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8887 142193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8893 35573 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8923 2083325298286602053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8929 9009060806463903865202429 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8933 54076594409 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8941 60993094428283037 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_54 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 8963 1441644773 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8969 110365177772080793 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8971 147270447881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 8999 71993 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9001 18939832193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9007 98836738635281 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9011 72089 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9029 2206238716077917 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9041 29826649126708277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9043 16856153 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9049 3049574870619113 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9059 289889 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9067 36269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9091 155928833 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9103 4316933897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9109 1348133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_55 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 9127 12741293 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9137 9283193 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9151 146417 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9157 36629 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9161 137225566936788442337 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9173 183461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9181 134226221 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9187 36749 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9203 52309853 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9209 73673 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9227 26428231757 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9239 400809884801537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9241 1506270411651053 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9257 122821877 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9281 116346617 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9283 482717 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_56 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 9293 727734309593 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9311 74489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9319 37277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9323 13947209 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9337 23441546897 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9341 2428661 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9343 63634612421 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9349 37397 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9371 43031633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9377 75017 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9391 262949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9397 37589 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9413 97443377 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9419 8834585824949 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9421 709230968321 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9431 188621 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_57 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 9437 67852256489 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9463 37853 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9467 13594613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9491 309178817 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9511 380441 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9521 875933 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9547 38189 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9551 4546277 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9587 76697 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9601 1080459545813336261 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9613 38453 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9619 481911938477 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9623 57122129 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9629 192581 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9631 109052981201777 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9643 2121461 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_58 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 9649 259255507361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9677 319854141466133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9679 66475373 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9689 77513 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9697 2153624024501560301 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9719 63362478063173 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9721 155537 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9733 38933 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9739 26274185731133 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9749 8033177 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9767 78137 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9769 13814065626386858130281 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9781 9254275273521505853 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9791 8890229 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9803 12814050269 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9811 274709 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbc_59 {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ)) (hqa : q ∣ a) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx 9817 5231607543178841633 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9829 39317 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9839 78713 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9851 656705699674887518260361 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9857 78857 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9871 2763881 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9883 4071797 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9887 1737038240675575427844797141 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9929 79433 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9931 8579708693 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9949 3140527389785069 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9967 39869 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa
  · exact hx 9973 140436235613 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_killS {a : ℕ} (hx : ∀ q r : ℕ, q % 2 = 1 → (2 ^ (2 * q) + 1) % r = 0 → r % 3 = 2 → r % 5 ≠ 0 → ¬ q ∣ a) (q : ℕ) (hs : q ∈ ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ)) (hqa : q ∣ a) : False := by
  have hs' : q ∈ ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039] : List ℕ) ++ ([1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153] : List ℕ) ++ ([1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] : List ℕ) ++ ([1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409] : List ℕ) ++ ([1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499] : List ℕ) ++ ([1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] : List ℕ) ++ ([1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783] : List ℕ) ++ ([1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933] : List ℕ) ++ ([1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081] : List ℕ) ++ ([2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207] : List ℕ) ++ ([2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347] : List ℕ) ++ ([2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467] : List ℕ) ++ ([2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647] : List ℕ) ++ ([2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749] : List ℕ) ++ ([2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887] : List ℕ) ++ ([2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037] : List ℕ) ++ ([3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187] : List ℕ) ++ ([3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319] : List ℕ) ++ ([3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467] : List ℕ) ++ ([3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593] : List ℕ) ++ ([3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727] : List ℕ) ++ ([3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889] : List ℕ) ++ ([3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027] : List ℕ) ++ ([4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201] : List ℕ) ++ ([4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337] : List ℕ) ++ ([4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493] : List ℕ) ++ ([4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649] : List ℕ) ++ ([4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789] : List ℕ) ++ ([4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951] : List ℕ) ++ ([4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087] : List ℕ) ++ ([5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237] : List ℕ) ++ ([5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419] : List ℕ) ++ ([5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573] : List ℕ) ++ ([5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711] : List ℕ) ++ ([5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849] : List ℕ) ++ ([5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037] : List ℕ) ++ ([6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163] : List ℕ) ++ ([6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311] : List ℕ) ++ ([6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449] : List ℕ) ++ ([6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619] : List ℕ) ++ ([6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779] : List ℕ) ++ ([6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907] : List ℕ) ++ ([6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027] : List ℕ) ++ ([7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219] : List ℕ) ++ ([7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417] : List ℕ) ++ ([7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549] : List ℕ) ++ ([7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717] : List ℕ) ++ ([7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919] : List ℕ) ++ ([7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089] : List ℕ) ++ ([8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263] : List ℕ) ++ ([8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443] : List ℕ) ++ ([8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641] : List ℕ) ++ ([8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753] : List ℕ) ++ ([8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941] : List ℕ) ++ ([8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109] : List ℕ) ++ ([9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283] : List ℕ) ++ ([9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431] : List ℕ) ++ ([9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643] : List ℕ) ++ ([9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811] : List ℕ) ++ ([9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10) | c11) | c12) | c13) | c14) | c15) | c16) | c17) | c18) | c19) | c20) | c21) | c22) | c23) | c24) | c25) | c26) | c27) | c28) | c29) | c30) | c31) | c32) | c33) | c34) | c35) | c36) | c37) | c38) | c39) | c40) | c41) | c42) | c43) | c44) | c45) | c46) | c47) | c48) | c49) | c50) | c51) | c52) | c53) | c54) | c55) | c56) | c57) | c58) | c59
  · exact gbc_0 hx q c0 hqa
  · exact gbc_1 hx q c1 hqa
  · exact gbc_2 hx q c2 hqa
  · exact gbc_3 hx q c3 hqa
  · exact gbc_4 hx q c4 hqa
  · exact gbc_5 hx q c5 hqa
  · exact gbc_6 hx q c6 hqa
  · exact gbc_7 hx q c7 hqa
  · exact gbc_8 hx q c8 hqa
  · exact gbc_9 hx q c9 hqa
  · exact gbc_10 hx q c10 hqa
  · exact gbc_11 hx q c11 hqa
  · exact gbc_12 hx q c12 hqa
  · exact gbc_13 hx q c13 hqa
  · exact gbc_14 hx q c14 hqa
  · exact gbc_15 hx q c15 hqa
  · exact gbc_16 hx q c16 hqa
  · exact gbc_17 hx q c17 hqa
  · exact gbc_18 hx q c18 hqa
  · exact gbc_19 hx q c19 hqa
  · exact gbc_20 hx q c20 hqa
  · exact gbc_21 hx q c21 hqa
  · exact gbc_22 hx q c22 hqa
  · exact gbc_23 hx q c23 hqa
  · exact gbc_24 hx q c24 hqa
  · exact gbc_25 hx q c25 hqa
  · exact gbc_26 hx q c26 hqa
  · exact gbc_27 hx q c27 hqa
  · exact gbc_28 hx q c28 hqa
  · exact gbc_29 hx q c29 hqa
  · exact gbc_30 hx q c30 hqa
  · exact gbc_31 hx q c31 hqa
  · exact gbc_32 hx q c32 hqa
  · exact gbc_33 hx q c33 hqa
  · exact gbc_34 hx q c34 hqa
  · exact gbc_35 hx q c35 hqa
  · exact gbc_36 hx q c36 hqa
  · exact gbc_37 hx q c37 hqa
  · exact gbc_38 hx q c38 hqa
  · exact gbc_39 hx q c39 hqa
  · exact gbc_40 hx q c40 hqa
  · exact gbc_41 hx q c41 hqa
  · exact gbc_42 hx q c42 hqa
  · exact gbc_43 hx q c43 hqa
  · exact gbc_44 hx q c44 hqa
  · exact gbc_45 hx q c45 hqa
  · exact gbc_46 hx q c46 hqa
  · exact gbc_47 hx q c47 hqa
  · exact gbc_48 hx q c48 hqa
  · exact gbc_49 hx q c49 hqa
  · exact gbc_50 hx q c50 hqa
  · exact gbc_51 hx q c51 hqa
  · exact gbc_52 hx q c52 hqa
  · exact gbc_53 hx q c53 hqa
  · exact gbc_54 hx q c54 hqa
  · exact gbc_55 hx q c55 hqa
  · exact gbc_56 hx q c56 hqa
  · exact gbc_57 hx q c57 hqa
  · exact gbc_58 hx q c58 hqa
  · exact gbc_59 hx q c59 hqa

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbe_0 (q : ℕ) (hs : q ∈ ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547] : List ℕ)) : q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbe_1 (q : ℕ) (hs : q ∈ ([557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677] : List ℕ)) : q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbe_2 (q : ℕ) (hs : q ∈ ([691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853] : List ℕ)) : q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gbe_3 (q : ℕ) (hs : q ∈ ([857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ)) : q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_E (q : ℕ) (hs : q ∈ ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ)) : q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ) := by
  have hs' : q ∈ ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547] : List ℕ) ++ ([557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677] : List ℕ) ++ ([691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853] : List ℕ) ++ ([857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with ((c0 | c1) | c2) | c3
  · exact gbe_0 q c0
  · exact gbe_1 q c1
  · exact gbe_2 q c2
  · exact gbe_3 q c3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_cov {R K E : List ℕ} {lo len F : ℕ}
    (h : (List.range' lo len).all (fun k => (List.range' 2 F).any (fun f => k % f == 0) || R.elem k ||
      K.elem k || E.elem k) = true) :
    ∀ q, q.Prime → F + 2 ≤ q → lo ≤ q → q < lo + len → q ∈ R ∨ q ∈ K ∨ q ∈ E := by
  intro q hq hF h1 h2
  have hk := List.all_eq_true.mp h q (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hk
  rcases hk with ((⟨f, hf, hfz⟩ | h0) | h0) | h0
  · have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hfz) with rfl | rfl <;> omega
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v0 : (List.range' 421 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v1 : (List.range' 821 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v2 : (List.range' 1221 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v3 : (List.range' 1621 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v4 : (List.range' 2021 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v5 : (List.range' 2421 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v6 : (List.range' 2821 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v7 : (List.range' 3221 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v8 : (List.range' 3621 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v9 : (List.range' 4021 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v10 : (List.range' 4421 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v11 : (List.range' 4821 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v12 : (List.range' 5221 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v13 : (List.range' 5621 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v14 : (List.range' 6021 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v15 : (List.range' 6421 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v16 : (List.range' 6821 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v17 : (List.range' 7221 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v18 : (List.range' 7621 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v19 : (List.range' 8021 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v20 : (List.range' 8421 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v21 : (List.range' 8821 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v22 : (List.range' 9221 400).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gb_v23 : (List.range' 9621 380).all (fun k => (List.range' 2 102).any (fun f => k % f == 0) ||
    ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ).elem k || ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ).elem k || ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ).elem k) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hq hex => ?_⟩
  obtain ⟨q, hp, h7, hle, hd⟩ := hex
  by_cases hlo : q ≤ 420
  · exact absurd hd (hsv q hp h7 hlo)
  have hcov : ∀ q, q.Prime → 420 < q → q ≤ 10000 → q ∈ ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761, 7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ) ∨ q ∈ ([601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1699, 1709, 1721, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1889, 1907, 1913, 1933, 1949, 1951, 1973, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2593, 2609, 2617, 2621, 2633, 2647, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3359, 3371, 3373, 3389, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3967, 3989, 4001, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4889, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5333, 5347, 5351, 5381, 5387, 5393, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5483, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5857, 5861, 5867, 5869, 5879, 5881, 5903, 5923, 5927, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6547, 6551, 6553, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7151, 7177, 7187, 7193, 7207, 7213, 7219, 7229, 7237, 7247, 7253, 7283, 7297, 7307, 7309, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7589, 7591, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7699, 7703, 7717, 7723, 7727, 7753, 7757, 7759, 7789, 7793, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8089, 8093, 8101, 8111, 8117, 8161, 8167, 8171, 8179, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8273, 8287, 8291, 8293, 8297, 8311, 8329, 8353, 8363, 8369, 8377, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8521, 8537, 8539, 8563, 8573, 8581, 8597, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8779, 8783, 8807, 8819, 8821, 8831, 8837, 8849, 8861, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209, 9227, 9239, 9241, 9257, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9413, 9419, 9421, 9431, 9437, 9463, 9467, 9491, 9511, 9521, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9749, 9767, 9769, 9781, 9791, 9803, 9811, 9817, 9829, 9839, 9851, 9857, 9871, 9883, 9887, 9929, 9931, 9949, 9967, 9973] : List ℕ) ∨ q ∈ ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013] : List ℕ) := by
    intro q hq hlo hhi
    by_cases b0 : q < 821
    · exact gb_cov gb_v0 q hq (by omega) (by omega) b0
    by_cases b1 : q < 1221
    · exact gb_cov gb_v1 q hq (by omega) (by omega) b1
    by_cases b2 : q < 1621
    · exact gb_cov gb_v2 q hq (by omega) (by omega) b2
    by_cases b3 : q < 2021
    · exact gb_cov gb_v3 q hq (by omega) (by omega) b3
    by_cases b4 : q < 2421
    · exact gb_cov gb_v4 q hq (by omega) (by omega) b4
    by_cases b5 : q < 2821
    · exact gb_cov gb_v5 q hq (by omega) (by omega) b5
    by_cases b6 : q < 3221
    · exact gb_cov gb_v6 q hq (by omega) (by omega) b6
    by_cases b7 : q < 3621
    · exact gb_cov gb_v7 q hq (by omega) (by omega) b7
    by_cases b8 : q < 4021
    · exact gb_cov gb_v8 q hq (by omega) (by omega) b8
    by_cases b9 : q < 4421
    · exact gb_cov gb_v9 q hq (by omega) (by omega) b9
    by_cases b10 : q < 4821
    · exact gb_cov gb_v10 q hq (by omega) (by omega) b10
    by_cases b11 : q < 5221
    · exact gb_cov gb_v11 q hq (by omega) (by omega) b11
    by_cases b12 : q < 5621
    · exact gb_cov gb_v12 q hq (by omega) (by omega) b12
    by_cases b13 : q < 6021
    · exact gb_cov gb_v13 q hq (by omega) (by omega) b13
    by_cases b14 : q < 6421
    · exact gb_cov gb_v14 q hq (by omega) (by omega) b14
    by_cases b15 : q < 6821
    · exact gb_cov gb_v15 q hq (by omega) (by omega) b15
    by_cases b16 : q < 7221
    · exact gb_cov gb_v16 q hq (by omega) (by omega) b16
    by_cases b17 : q < 7621
    · exact gb_cov gb_v17 q hq (by omega) (by omega) b17
    by_cases b18 : q < 8021
    · exact gb_cov gb_v18 q hq (by omega) (by omega) b18
    by_cases b19 : q < 8421
    · exact gb_cov gb_v19 q hq (by omega) (by omega) b19
    by_cases b20 : q < 8821
    · exact gb_cov gb_v20 q hq (by omega) (by omega) b20
    by_cases b21 : q < 9221
    · exact gb_cov gb_v21 q hq (by omega) (by omega) b21
    by_cases b22 : q < 9621
    · exact gb_cov gb_v22 q hq (by omega) (by omega) b22
    exact gb_cov gb_v23 q hq (by omega) (by omega) (by omega)
  rcases hcov q hp (by omega) hle with hr | hk | he'
  · have hr' : q ∈ ([1511, 1637, 1693, 1723, 1733, 1871, 1901, 1931, 1979, 2039, 2251, 2267, 2297, 2441, 2557, 2591, 2657, 2659, 2837, 2927, 3347, 3361, 3391, 3511, 3643, 3761, 3797, 3863, 3947, 4003, 4129, 4153, 4259, 4397, 4463, 4549, 4561, 4877, 4903, 4967, 5021, 5227, 5323, 5399, 5407, 5477, 5479, 5501, 5521, 5851, 5897, 5939, 6199, 6269, 6529, 6563, 6761] : List ℕ) ++ ([7103, 7159, 7211, 7243, 7321, 7517, 7561, 7583, 7603, 7607, 7691, 7741, 7817, 7841, 7873, 7901, 8087, 8123, 8147, 8191, 8269, 8317, 8387, 8389, 8513, 8527, 8543, 8599, 8761, 8803, 8839, 8863, 8951, 9013, 9133, 9199, 9221, 9277, 9403, 9433, 9439, 9461, 9473, 9479, 9497, 9533, 9539, 9661, 9743, 9787, 9833, 9859, 9901, 9907, 9923, 9941] : List ℕ) := hr
    simp only [List.mem_append] at hr'
    rcases hr' with c0 | c1
    · have := g1 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hq ⟨q, c0, hd⟩
      omega
    · have := g2 n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hq ⟨q, c1, hd⟩
      omega
  · exact (gb_killS hq q hk hd).elim
  · exact absurd hd (hns q (gb_E q he'))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1
