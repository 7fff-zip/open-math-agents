import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @CodeWhale44
/-! Every small multiplier of a prime supplying 127, 241, or 967 is supported
on the same short list of primes. We certify its full multiplicative closure
below 43,999, then remove composite prospective suppliers and those that reuse
an odd simple factor twice. This makes all three bounded-supplier cases finite.

The underlying 43,999 prime shortlist is Dolcruz's theorem from the parent
reduction, building on AlfredMelson's factor-chain constraints. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ p∈([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247] : List ℕ)) → (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 241∣p+1 ∧ p∈([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767] : List ℕ)) → (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 967∣p+1 ∧ p∈([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ)) → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    14 ≤ padicValNat 2 n → 127 ∣ n → 223 ∣ n → 241 ∣ n → 967 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 127 ∣ p+1 ∧ 240283 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧ 58321 ≤ p) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 967 ∣ p+1 ∧ 680767 ≤ p) →
    ((∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 5587872 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 241∣p+1 ∧ 10603758 ≤ p) ∨ (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 967∣p+1 ∧ 42547032 ≤ p)) → padicValNat 2 n ≤ A


/-- A positive integer whose prime factors lie in a finite list is reached
from one by repeatedly multiplying by members of that list. -/
theorem cover (primes values : List ℕ) (limit : ℕ) (one : 1 ∈ values)
    (closed : (primes.all fun p => values.all fun j =>
      decide (limit ≤ j*p) || values.contains (j*p)) = true)
    (k : ℕ) (hk : 0 < k) (hlimit : k < limit)
    (allowed : ∀ p, p.Prime → p ∣ k → p ∈ primes) : k ∈ values := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · simpa [h1] using one
    have pf := Nat.minFac_prime h1
    have dvd := Nat.minFac_dvd k
    obtain ⟨j, hj⟩ := dvd
    have jk : j < k := by
      have := pf.two_le
      have jp : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
      nlinarith
    have jpos : 0 < j := by by_contra! h; simp [show j=0 by omega] at hj; omega
    have jdv : j ∣ k := ⟨k.minFac,by simpa [mul_comm] using hj⟩
    have jmem := ih j jk jpos (by omega) (fun p pp d => allowed p pp (d.trans jdv))
    have pmem := allowed _ pf (Nat.minFac_dvd k)
    have hit := List.all_eq_true.mp (List.all_eq_true.mp closed _ pmem) _ jmem
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hit
    have kp : j*k.minFac = k := by simpa [mul_comm] using hj.symm
    rw [kp] at hit
    exact hit.resolve_left (by omega)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem multiplier_mem {k : ℕ} (h0 : 0 < k) (h : k < 43999)
    (a : ∀ t, t.Prime → t ∣ k → t ∈ ([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ)) : k ∈ ([1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1783, 1784, 1849, 1892, 1928, 1933, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3566, 3568, 3698, 3784, 3856, 3866, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7132, 7136, 7396, 7568, 7712, 7732, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14264, 14272, 14641, 14792, 15136, 15367, 15424, 15464, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19613, 19622, 19624, 20339, 20726, 20812, 21208, 21263, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28528, 28544, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30928, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39226, 39244, 39248, 40678, 41452, 41581, 41624, 42416, 42526, 42548, 42584, 42592, 43688] : List ℕ) :=
  cover ([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ) ([1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1783, 1784, 1849, 1892, 1928, 1933, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3566, 3568, 3698, 3784, 3856, 3866, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7132, 7136, 7396, 7568, 7712, 7732, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14264, 14272, 14641, 14792, 15136, 15367, 15424, 15464, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19613, 19622, 19624, 20339, 20726, 20812, 21208, 21263, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28528, 28544, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30928, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39226, 39244, 39248, 40678, 41452, 41581, 41624, 42416, 42526, 42548, 42584, 42592, 43688] : List ℕ) 43999 (by decide) (by decide +kernel) k h0 h a

/-- The paired certificate holds a proper divisor for every rejected product minus one. -/
theorem prime_list (q : ℕ) (answers candidates : List ℕ) (cert : List (ℕ × ℕ))
    (keys : cert.map Prod.fst = candidates)
    (check : cert.all (fun x => answers.contains (q*x.1-1) ||
      decide (1 < x.2 ∧ x.2 < q*x.1-1 ∧ x.2 ∣ q*x.1-1)) = true)
    {k : ℕ} (member : k ∈ candidates) (hp : (q*k-1).Prime) : q*k-1 ∈ answers := by
  rw [← keys, List.mem_map] at member
  obtain ⟨⟨j,w⟩, mem, equal⟩ := member
  change j=k at equal
  subst j
  have ht := List.all_eq_true.mp check _ mem
  change (answers.contains (q*k-1) || decide (1<w ∧ w<q*k-1 ∧ w∣q*k-1)) = true at ht
  simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ht
  rcases ht with h|⟨h,l,d⟩
  · exact h
  · rcases (Nat.dvd_prime hp).mp d with eq|eq <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem small127 {p k : ℕ} (hp : p.Prime) (hk : p+1=127*k) (bound : k<43999)
    (admissible : ∀ t, t.Prime → t∣k → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ)) : p ∈ ([32257, 240283, 516127, 676147, 699007, 979423, 1397761, 1811527, 2064511, 2704591, 5286247] : List ℕ) := by
  have pos : 0<k := by omega
  have kp : 127*k-1=p := by omega
  have val := prime_list 127 ([32257, 240283, 516127, 676147, 699007, 979423, 1397761, 1811527, 2064511, 2704591, 5286247] : List ℕ) ([1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1783, 1784, 1849, 1892, 1928, 1933, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3566, 3568, 3698, 3784, 3856, 3866, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7132, 7136, 7396, 7568, 7712, 7732, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14264, 14272, 14641, 14792, 15136, 15367, 15424, 15464, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19613, 19622, 19624, 20339, 20726, 20812, 21208, 21263, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28528, 28544, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30928, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39226, 39244, 39248, 40678, 41452, 41581, 41624, 42416, 42526, 42548, 42584, 42592, 43688] : List ℕ) [(1, 2), (2, 11), (4, 3), (8, 5), (11, 2), (16, 3), (22, 3), (32, 17), (43, 2), (44, 37), (64, 3), (86, 67), (88, 3), (121, 2), (127, 2), (128, 5), (172, 3), (176, 7), (223, 2), (241, 2), (242, 73), (254, 0), (256, 3), (344, 7), (352, 3), (446, 13), (473, 2), (482, 41), (484, 3), (508, 3), (512, 7), (688, 3), (704, 29), (892, 3), (946, 3), (964, 3), (967, 2), (968, 5), (1016, 7), (1024, 3), (1331, 2), (1376, 37), (1397, 2), (1408, 3), (1783, 2), (1784, 11), (1849, 2), (1892, 0), (1928, 5), (1933, 2), (1934, 23), (1936, 3), (2032, 3), (2048, 5), (2453, 2), (2651, 2), (2662, 3), (2752, 3), (2794, 3), (2816, 43), (3566, 11), (3568, 3), (3698, 5), (3784, 3), (3856, 3), (3866, 23), (3868, 3), (3872, 7), (4064, 0), (4096, 3), (4906, 3), (5203, 2), (5302, 3), (5323, 2), (5324, 0), (5461, 2), (5503, 2), (5504, 0), (5588, 5), (5632, 3), (7132, 3), (7136, 97), (7396, 3), (7568, 5), (7712, 0), (7732, 3), (7736, 7), (7744, 3), (8128, 3), (8191, 2), (8192, 17), (9589, 2), (9811, 2), (9812, 37), (10363, 2), (10406, 31), (10604, 347), (10637, 2), (10646, 1093), (10648, 3), (10922, 37), (11006, 0), (11008, 3), (11176, 3), (11264, 7), (14264, 0), (14272, 3), (14641, 2), (14792, 7), (15136, 3), (15367, 2), (15424, 3), (15464, 7), (15472, 3), (15488, 5), (16129, 2), (16256, 0), (16381, 2), (16382, 71), (16384, 3), (19178, 5), (19613, 2), (19622, 7), (19624, 3), (20339, 2), (20726, 11), (20812, 3), (21208, 3), (21263, 2), (21274, 3), (21292, 3), (21296, 0), (21844, 3), (22012, 3), (22016, 7), (22352, 7), (22528, 3), (26983, 2), (28321, 2), (28528, 3), (28544, 29), (29161, 2), (29282, 7), (29584, 3), (30271, 2), (30272, 571), (30607, 2), (30734, 17), (30848, 5), (30928, 3), (30944, 13), (30976, 3), (32258, 5), (32512, 3), (32762, 113), (32764, 3), (32768, 5), (38356, 3), (39226, 3), (39244, 3), (39248, 5), (40678, 3), (41452, 3), (41581, 2), (41624, 0), (42416, 311), (42526, 3), (42548, 5), (42584, 31), (42592, 3), (43688, 5)]
    (by decide +kernel) (by decide +kernel) (multiplier_mem pos bound admissible) (kp ▸ hp)
  rwa [kp] at val
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem small241 {p k : ℕ} (hp : p.Prime) (hk : p+1=241*k) (bound : k<43999)
    (admissible : ∀ t, t.Prime → t∣k → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ)) : p ∈ ([58321, 82903, 429943, 464647, 493567, 933151, 979423, 1283083, 1326463, 3564871, 3726823, 7295551, 7434367, 7457503, 9458767] : List ℕ) := by
  have pos : 0<k := by omega
  have kp : 241*k-1=p := by omega
  have val := prime_list 241 ([58321, 82903, 429943, 464647, 493567, 933151, 979423, 1283083, 1326463, 3564871, 3726823, 7295551, 7434367, 7457503, 9458767] : List ℕ) ([1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1783, 1784, 1849, 1892, 1928, 1933, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3566, 3568, 3698, 3784, 3856, 3866, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7132, 7136, 7396, 7568, 7712, 7732, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14264, 14272, 14641, 14792, 15136, 15367, 15424, 15464, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19613, 19622, 19624, 20339, 20726, 20812, 21208, 21263, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28528, 28544, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30928, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39226, 39244, 39248, 40678, 41452, 41581, 41624, 42416, 42526, 42548, 42584, 42592, 43688] : List ℕ) [(1, 2), (2, 13), (4, 3), (8, 41), (11, 2), (16, 3), (22, 3), (32, 11), (43, 2), (44, 23), (64, 3), (86, 5), (88, 3), (121, 2), (127, 2), (128, 109), (172, 3), (176, 5), (223, 2), (241, 2), (242, 0), (254, 41), (256, 3), (344, 0), (352, 3), (446, 5), (473, 2), (482, 17), (484, 3), (508, 3), (512, 163), (688, 3), (704, 13), (892, 3), (946, 3), (964, 3), (967, 2), (968, 79), (1016, 5), (1024, 3), (1331, 2), (1376, 5), (1397, 2), (1408, 3), (1783, 2), (1784, 0), (1849, 2), (1892, 211), (1928, 0), (1933, 2), (1934, 89), (1936, 3), (2032, 3), (2048, 0), (2453, 2), (2651, 2), (2662, 3), (2752, 3), (2794, 3), (2816, 5), (3566, 5), (3568, 3), (3698, 41), (3784, 3), (3856, 3), (3866, 5), (3868, 3), (3872, 0), (4064, 0), (4096, 3), (4906, 3), (5203, 2), (5302, 3), (5323, 2), (5324, 0), (5461, 2), (5503, 2), (5504, 0), (5588, 347), (5632, 3), (7132, 3), (7136, 5), (7396, 3), (7568, 13), (7712, 7), (7732, 3), (7736, 5), (7744, 3), (8128, 3), (8191, 2), (8192, 13), (9589, 2), (9811, 2), (9812, 7), (10363, 2), (10406, 5), (10604, 1021), (10637, 2), (10646, 5), (10648, 3), (10922, 11), (11006, 5), (11008, 3), (11176, 3), (11264, 1031), (14264, 7), (14272, 3), (14641, 2), (14792, 0), (15136, 3), (15367, 2), (15424, 3), (15464, 0), (15472, 3), (15488, 19), (16129, 2), (16256, 5), (16381, 2), (16382, 13), (16384, 3), (19178, 7), (19613, 2), (19622, 383), (19624, 3), (20339, 2), (20726, 5), (20812, 3), (21208, 3), (21263, 2), (21274, 3), (21292, 3), (21296, 5), (21844, 3), (22012, 3), (22016, 5), (22352, 311), (22528, 3), (26983, 2), (28321, 2), (28528, 3), (28544, 7), (29161, 2), (29282, 19), (29584, 3), (30271, 2), (30272, 0), (30607, 2), (30734, 13), (30848, 0), (30928, 3), (30944, 0), (30976, 3), (32258, 271), (32512, 3), (32762, 13), (32764, 3), (32768, 11), (38356, 3), (39226, 3), (39244, 3), (39248, 0), (40678, 3), (41452, 3), (41581, 2), (41624, 31), (42416, 5), (42526, 3), (42548, 23), (42584, 127), (42592, 3), (43688, 1223)]
    (by decide +kernel) (by decide +kernel) (multiplier_mem pos bound admissible) (kp ▸ hp)
  rwa [kp] at val
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem small967 {p k : ℕ} (hp : p.Prime) (hk : p+1=967*k) (bound : k<43999)
    (admissible : ∀ t, t.Prime → t∣k → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ)) : p ∈ ([1933, 680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ) := by
  have pos : 0<k := by omega
  have kp : 967*k-1=p := by omega
  have val := prime_list 967 ([1933, 680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ) ([1, 2, 4, 8, 11, 16, 22, 32, 43, 44, 64, 86, 88, 121, 127, 128, 172, 176, 223, 241, 242, 254, 256, 344, 352, 446, 473, 482, 484, 508, 512, 688, 704, 892, 946, 964, 967, 968, 1016, 1024, 1331, 1376, 1397, 1408, 1783, 1784, 1849, 1892, 1928, 1933, 1934, 1936, 2032, 2048, 2453, 2651, 2662, 2752, 2794, 2816, 3566, 3568, 3698, 3784, 3856, 3866, 3868, 3872, 4064, 4096, 4906, 5203, 5302, 5323, 5324, 5461, 5503, 5504, 5588, 5632, 7132, 7136, 7396, 7568, 7712, 7732, 7736, 7744, 8128, 8191, 8192, 9589, 9811, 9812, 10363, 10406, 10604, 10637, 10646, 10648, 10922, 11006, 11008, 11176, 11264, 14264, 14272, 14641, 14792, 15136, 15367, 15424, 15464, 15472, 15488, 16129, 16256, 16381, 16382, 16384, 19178, 19613, 19622, 19624, 20339, 20726, 20812, 21208, 21263, 21274, 21292, 21296, 21844, 22012, 22016, 22352, 22528, 26983, 28321, 28528, 28544, 29161, 29282, 29584, 30271, 30272, 30607, 30734, 30848, 30928, 30944, 30976, 32258, 32512, 32762, 32764, 32768, 38356, 39226, 39244, 39248, 40678, 41452, 41581, 41624, 42416, 42526, 42548, 42584, 42592, 43688] : List ℕ) [(1, 2), (2, 0), (4, 3), (8, 5), (11, 2), (16, 3), (22, 3), (32, 11), (43, 2), (44, 157), (64, 3), (86, 13), (88, 3), (121, 2), (127, 2), (128, 5), (172, 3), (176, 7), (223, 2), (241, 2), (242, 13), (254, 23), (256, 3), (344, 7), (352, 3), (446, 19), (473, 2), (482, 89), (484, 3), (508, 3), (512, 7), (688, 3), (704, 0), (892, 3), (946, 3), (964, 3), (967, 2), (968, 5), (1016, 7), (1024, 3), (1331, 2), (1376, 859), (1397, 2), (1408, 3), (1783, 2), (1784, 0), (1849, 2), (1892, 0), (1928, 5), (1933, 2), (1934, 47), (1936, 3), (2032, 3), (2048, 5), (2453, 2), (2651, 2), (2662, 3), (2752, 3), (2794, 3), (2816, 13), (3566, 23), (3568, 3), (3698, 5), (3784, 3), (3856, 3), (3866, 19), (3868, 3), (3872, 7), (4064, 13), (4096, 3), (4906, 3), (5203, 2), (5302, 3), (5323, 2), (5324, 173), (5461, 2), (5503, 2), (5504, 727), (5588, 5), (5632, 3), (7132, 3), (7136, 43), (7396, 3), (7568, 5), (7712, 0), (7732, 3), (7736, 7), (7744, 3), (8128, 3), (8191, 2), (8192, 37), (9589, 2), (9811, 2), (9812, 59), (10363, 2), (10406, 107), (10604, 23), (10637, 2), (10646, 29), (10648, 3), (10922, 11), (11006, 13), (11008, 3), (11176, 3), (11264, 7), (14264, 199), (14272, 3), (14641, 2), (14792, 7), (15136, 3), (15367, 2), (15424, 3), (15464, 7), (15472, 3), (15488, 5), (16129, 2), (16256, 103), (16381, 2), (16382, 0), (16384, 3), (19178, 5), (19613, 2), (19622, 7), (19624, 3), (20339, 2), (20726, 0), (20812, 3), (21208, 3), (21263, 2), (21274, 3), (21292, 3), (21296, 499), (21844, 3), (22012, 3), (22016, 7), (22352, 7), (22528, 3), (26983, 2), (28321, 2), (28528, 3), (28544, 11), (29161, 2), (29282, 7), (29584, 3), (30271, 2), (30272, 13), (30607, 2), (30734, 0), (30848, 5), (30928, 3), (30944, 281), (30976, 3), (32258, 5), (32512, 3), (32762, 31), (32764, 3), (32768, 5), (38356, 3), (39226, 3), (39244, 3), (39248, 5), (40678, 3), (41452, 3), (41581, 2), (41624, 17), (42416, 5231), (42526, 3), (42548, 5), (42584, 0), (42592, 3), (43688, 5)]
    (by decide +kernel) (by decide +kernel) (multiplier_mem pos bound admissible) (kp ▸ hp)
  rwa [kp] at val

set_option maxRecDepth 12000 in
theorem trim127 {p : ℕ} (mem : p ∈ ([32257, 240283, 516127, 676147, 699007, 979423, 1397761, 1811527, 2064511, 2704591, 5286247] : List ℕ)) (lo : 240283 ≤ p)
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p ∈ ([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247] : List ℕ) := by
  have cert : ([32257, 240283, 516127, 676147, 699007, 979423, 1397761, 1811527, 2064511, 2704591, 5286247] : List ℕ).all (fun x => decide (x<240283) || ([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247] : List ℕ).contains x ||
      ([127] : List ℕ).any (fun t => decide (t*t ∣ x+1))) = true := by decide +kernel
  have result := List.all_eq_true.mp cert p mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at result
  rcases result with (h|h)|⟨t,ht,hd⟩
  · omega
  · exact h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    all_goals exact (valid _ (by norm_num) (by decide) (by decide) hd).elim

set_option maxRecDepth 12000 in
theorem trim241 {p : ℕ} (mem : p ∈ ([58321, 82903, 429943, 464647, 493567, 933151, 979423, 1283083, 1326463, 3564871, 3726823, 7295551, 7434367, 7457503, 9458767] : List ℕ)) (lo : 58321 ≤ p)
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p ∈ ([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767] : List ℕ) := by
  have cert : ([58321, 82903, 429943, 464647, 493567, 933151, 979423, 1283083, 1326463, 3564871, 3726823, 7295551, 7434367, 7457503, 9458767] : List ℕ).all (fun x => decide (x<58321) || ([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767] : List ℕ).contains x ||
      ([43, 241] : List ℕ).any (fun t => decide (t*t ∣ x+1))) = true := by decide +kernel
  have result := List.all_eq_true.mp cert p mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at result
  rcases result with (h|h)|⟨t,ht,hd⟩
  · omega
  · exact h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    all_goals exact (valid _ (by norm_num) (by decide) (by decide) hd).elim

set_option maxRecDepth 12000 in
theorem trim967 {p : ℕ} (mem : p ∈ ([1933, 680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ)) (lo : 680767 ≤ p)
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p ∈ ([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ) := by
  have cert : ([1933, 680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ).all (fun x => decide (x<680767) || ([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ).contains x ||
      ([] : List ℕ).any (fun t => decide (t*t ∣ x+1))) = true := by decide +kernel
  have result := List.all_eq_true.mp cert p mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at result
  rcases result with (h|h)|⟨t,ht,hd⟩
  · omega
  · exact h
  · simp at ht

theorem donors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ t, t.Prime ∧ t≠2 ∧ t^2∣n ↔ t=11)
    (e6 : 6 ≤ n.factorization 11) (er : n.factorization 11 % 4 = 2)
    (ar : padicValNat 2 n % 4 = 2) (a14 : 14 ≤ padicValNat 2 n)
    (d13 : ¬13∣n) (d223 : 223∣n) (p : ℕ) (hp : p.Prime) (pd : p∣n) (plarge : 223<p) :
    (∀ t, t.Prime → t∣p+1 → t<43999 → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ)) ∧
    (∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({11}:Finset ℕ))
  have dz : 11∣n := (dvd_pow_self 11 two_ne_zero).trans ((repeated 11).mpr rfl).2.2
  have zf := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 11), dz, hn.2.ne'⟩
  have simple : ∀ t ∈ n.primeFactors, t≠2 → t≠11 → n.factorization t=1 := by
    intro t ht h2 hz
    have prime := Nat.prime_of_mem_primeFactors ht
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors ht)
    by_contra h
    have d := (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization t by omega)
    exact hz ((repeated t).mp ⟨prime,h2,d⟩)
  obtain ⟨pr,bal⟩ := kernel_balance_one hn zf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^(padicValNat 2 n)+1)*(1+11^n.factorization 11)*∏ t∈P,(t+1) =
    2^(padicValNat 2 n+1)*11^n.factorization 11*∏ t∈P,t at bal
  change ∀ t ∈ P, t.Prime ∧ t≠2 at pr
  have put {t : ℕ} (tpr : t.Prime) (d : t∣n) (h2:t≠2) (h11:t≠11) : t∈P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨tpr,d,hn.2.ne'⟩⟩,by simpa using h11⟩
  have no11 : 11∉P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self _)
  have no13 : 13∉P := fun h => d13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  have inP := put hp pd (by omega) (by omega)
  have present := put (by norm_num : Nat.Prime 223) d223 (by decide) (by decide)
  have short := shortlist pr no11 no13 a14 e6 ar er present bal
  have rules := source_rules pr bal ar er p inP
  obtain ⟨_,_,unique,_⟩ := facts pr (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) bal
  constructor
  · intro t pt dv cap
    by_cases h2 : t=2
    · subst t; decide
    by_cases h11 : t=11
    · subst t; decide
    have r := rules t pt h2 h11 dv
    have no3 : t≠3 := fun h => by have := r.2.1.1 h; omega
    have no31 : t≠31 := fun h => by have := r.2.1.2.1 h; omega
    have no7 : t≠7 := by
      rintro rfl
      have := unique 7 (by decide) (by decide) (by decide) p inP 223 present dv (by decide)
      omega
    have no5 := r.2.1.2.2.1
    have no61 := r.2.1.2.2.2
    have mem := short t r.1 cap
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | contradiction
  · intro t pt h2 h11 sq
    exact (rules t pt h2 h11 ((dvd_mul_right t t).trans sq)).2.2 sq

theorem dichotomy127 {p : ℕ} (hp:p.Prime) (d:127∣p+1) (lo:240283≤p)
    (allow : ∀ t, t.Prime → t∣p+1 → t<43999 → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ))
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p∈([240283, 676147, 699007, 979423, 1397761, 1811527, 2704591, 5286247] : List ℕ) ∨ 5587872≤p := by
  obtain ⟨k,hk⟩ := d
  by_cases h : k<43999
  · have kp : 0<k := by omega
    refine Or.inl (trim127 (small127 hp hk h ?_) lo valid)
    intro t prime div
    have tk := Nat.le_of_dvd kp div
    exact allow t prime (hk ▸ div.trans (dvd_mul_left k 127)) (by omega)
  · right; omega

theorem dichotomy241 {p : ℕ} (hp:p.Prime) (d:241∣p+1) (lo:58321≤p)
    (allow : ∀ t, t.Prime → t∣p+1 → t<43999 → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ))
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p∈([58321, 82903, 429943, 493567, 933151, 979423, 1283083, 1326463, 3726823, 7295551, 7457503, 9458767] : List ℕ) ∨ 10603758≤p := by
  obtain ⟨k,hk⟩ := d
  by_cases h : k<43999
  · have kp : 0<k := by omega
    refine Or.inl (trim241 (small241 hp hk h ?_) lo valid)
    intro t prime div
    have tk := Nat.le_of_dvd kp div
    exact allow t prime (hk ▸ div.trans (dvd_mul_left k 241)) (by omega)
  · right; omega

theorem dichotomy967 {p : ℕ} (hp:p.Prime) (d:967∣p+1) (lo:680767≤p)
    (allow : ∀ t, t.Prime → t∣p+1 → t<43999 → t∈([2, 11, 43, 127, 223, 241, 967, 1783, 1933, 5323, 5503, 8191, 9811, 16381, 30271] : List ℕ))
    (valid : ∀ t : ℕ, t.Prime → t≠2 → t≠11 → ¬t*t ∣ p+1) :
    p∈([680767, 1725127, 1829563, 7457503, 15841393, 20042041, 29719777, 41178727] : List ℕ) ∨ 42547032≤p := by
  obtain ⟨k,hk⟩ := d
  by_cases h : k<43999
  · have kp : 0<k := by omega
    refine Or.inl (trim967 (small967 hp hk h ?_) lo valid)
    intro t prime div
    have tk := Nat.le_of_dvd kp div
    exact allow t prime (hk ▸ div.trans (dvd_mul_left k 967)) (by omega)
  · right; omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A, small⟩ ⟨B, large⟩
  refine ⟨max A B, ?_⟩
  intro n hn repeated e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967 s127 s241 s967
  have sm := small n hn repeated e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967
  have lg := large n hn repeated e6 er ar a20 a28 d7 d13 a14 d127 d223 d241 d967 s127 s241 s967
  have policy := donors hn repeated e6 er ar a14 d13 d223
  obtain ⟨p0,pr0,pd0,v0,d0,lo0⟩ := s127
  have c0 := policy p0 pr0 pd0 (lt_of_lt_of_le (by decide : 223 < 240283) lo0)
  rcases dichotomy127 pr0 d0 lo0 c0.1 c0.2 with sm0 | lg0
  swap
  · exact (lg (Or.inl ⟨p0,pr0,pd0,v0,d0,lg0⟩)).trans (le_max_right A B)
  obtain ⟨p1,pr1,pd1,v1,d1,lo1⟩ := s241
  have c1 := policy p1 pr1 pd1 (lt_of_lt_of_le (by decide : 223 < 58321) lo1)
  rcases dichotomy241 pr1 d1 lo1 c1.1 c1.2 with sm1 | lg1
  swap
  · exact (lg (Or.inr (Or.inl ⟨p1,pr1,pd1,v1,d1,lg1⟩))).trans (le_max_right A B)
  obtain ⟨p2,pr2,pd2,v2,d2,lo2⟩ := s967
  have c2 := policy p2 pr2 pd2 (lt_of_lt_of_le (by decide : 223 < 680767) lo2)
  rcases dichotomy967 pr2 d2 lo2 c2.1 c2.2 with sm2 | lg2
  swap
  · exact (lg (Or.inr (Or.inr ⟨p2,pr2,pd2,v2,d2,lg2⟩))).trans (le_max_right A B)
  exact (sm ⟨p0,pr0,pd0,v0,d0,sm0⟩ ⟨p1,pr1,pd1,v1,d1,sm1⟩ ⟨p2,pr2,pd2,v2,d2,sm2⟩).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R1_H2_R1
