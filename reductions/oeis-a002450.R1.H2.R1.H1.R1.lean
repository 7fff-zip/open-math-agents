import OMAReductions.R_oeis_a002450_R1_H2_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H1.R1 of step oeis-a002450.R1.H2.R1.H1.

Each of the sixteen classes mod 1024 of this step lifts to sixteen classes mod 16384.  For
84 of the 256 lifts the plain Collatz orbit of 16384 t + s is affine in t long enough to
drop below its start (uniform chains of at most 21 steps); these are proved here.  The
remaining 172 lifts are split into H1 to H4.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H1_R1

open OMA.S_oeis_a002450

/-- Remaining lifts mod 16384, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([27, 31, 47, 63, 71, 283, 319, 327, 559, 795, 831, 839, 1051, 1055, 1095, 1307, 1343, 1351, 1583, 1819, 1863, 2111, 2119, 2367, 2375, 2843, 2847, 2879, 2887, 3099, 3103, 3355, 3375, 3391, 3399, 3611, 3615, 3631, 3867, 3871, 4123, 4127, 4143] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 16384, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([4167, 4379, 4399, 4415, 4423, 4635, 4639, 4655, 4891, 4895, 4935, 5147, 5151, 5167, 5403, 5423, 5447, 5659, 5663, 5679, 5915, 6171, 6175, 6191, 6207, 6427, 6463, 6471, 6703, 6939, 6943, 6975, 7195, 7199, 7231, 7451, 7471, 7487, 7707, 7711, 7727, 7963, 7999] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 16384, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([8219, 8223, 8239, 8255, 8263, 8475, 8511, 8519, 8751, 8987, 9023, 9031, 9243, 9247, 9287, 9499, 9535, 9543, 9775, 10011, 10055, 10303, 10311, 10559, 10567, 11035, 11039, 11071, 11079, 11291, 11295, 11547, 11567, 11583, 11591, 11803, 11807, 11823, 12059, 12063, 12315, 12319, 12335] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

/-- Remaining lifts mod 16384, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 2 = 1 → n % 16384 ∈ ([12359, 12571, 12591, 12607, 12615, 12827, 12831, 12847, 13083, 13087, 13127, 13339, 13343, 13359, 13595, 13615, 13639, 13851, 13855, 13871, 14107, 14363, 14367, 14383, 14399, 14619, 14655, 14663, 14895, 15131, 15135, 15167, 15387, 15391, 15423, 15643, 15663, 15679, 15899, 15903, 15919, 16155, 16191] : List ℕ) →
    ∃ t : ℕ, collatz^[t] n < n

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatz y = v := by
  unfold collatz
  split_ifs <;> omega

lemma desc_303 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 303) < 16384 * t + 303 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 303) (49152 * t + 910) (by omega),
    s_val (49152 * t + 910) (24576 * t + 455) (by omega),
    s_val (24576 * t + 455) (73728 * t + 1366) (by omega),
    s_val (73728 * t + 1366) (36864 * t + 683) (by omega),
    s_val (36864 * t + 683) (110592 * t + 2050) (by omega),
    s_val (110592 * t + 2050) (55296 * t + 1025) (by omega),
    s_val (55296 * t + 1025) (165888 * t + 3076) (by omega),
    s_val (165888 * t + 3076) (82944 * t + 1538) (by omega),
    s_val (82944 * t + 1538) (41472 * t + 769) (by omega),
    s_val (41472 * t + 769) (124416 * t + 2308) (by omega),
    s_val (124416 * t + 2308) (62208 * t + 1154) (by omega),
    s_val (62208 * t + 1154) (31104 * t + 577) (by omega),
    s_val (31104 * t + 577) (93312 * t + 1732) (by omega),
    s_val (93312 * t + 1732) (46656 * t + 866) (by omega),
    s_val (46656 * t + 866) (23328 * t + 433) (by omega),
    s_val (23328 * t + 433) (69984 * t + 1300) (by omega),
    s_val (69984 * t + 1300) (34992 * t + 650) (by omega),
    s_val (34992 * t + 650) (17496 * t + 325) (by omega),
    s_val (17496 * t + 325) (52488 * t + 976) (by omega),
    s_val (52488 * t + 976) (26244 * t + 488) (by omega),
    s_val (26244 * t + 488) (13122 * t + 244) (by omega)]
  omega

lemma desc_539 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 539) < 16384 * t + 539 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 539) (49152 * t + 1618) (by omega),
    s_val (49152 * t + 1618) (24576 * t + 809) (by omega),
    s_val (24576 * t + 809) (73728 * t + 2428) (by omega),
    s_val (73728 * t + 2428) (36864 * t + 1214) (by omega),
    s_val (36864 * t + 1214) (18432 * t + 607) (by omega),
    s_val (18432 * t + 607) (55296 * t + 1822) (by omega),
    s_val (55296 * t + 1822) (27648 * t + 911) (by omega),
    s_val (27648 * t + 911) (82944 * t + 2734) (by omega),
    s_val (82944 * t + 2734) (41472 * t + 1367) (by omega),
    s_val (41472 * t + 1367) (124416 * t + 4102) (by omega),
    s_val (124416 * t + 4102) (62208 * t + 2051) (by omega),
    s_val (62208 * t + 2051) (186624 * t + 6154) (by omega),
    s_val (186624 * t + 6154) (93312 * t + 3077) (by omega),
    s_val (93312 * t + 3077) (279936 * t + 9232) (by omega),
    s_val (279936 * t + 9232) (139968 * t + 4616) (by omega),
    s_val (139968 * t + 4616) (69984 * t + 2308) (by omega),
    s_val (69984 * t + 2308) (34992 * t + 1154) (by omega),
    s_val (34992 * t + 1154) (17496 * t + 577) (by omega),
    s_val (17496 * t + 577) (52488 * t + 1732) (by omega),
    s_val (52488 * t + 1732) (26244 * t + 866) (by omega),
    s_val (26244 * t + 866) (13122 * t + 433) (by omega)]
  omega

lemma desc_543 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 543) < 16384 * t + 543 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 543) (49152 * t + 1630) (by omega),
    s_val (49152 * t + 1630) (24576 * t + 815) (by omega),
    s_val (24576 * t + 815) (73728 * t + 2446) (by omega),
    s_val (73728 * t + 2446) (36864 * t + 1223) (by omega),
    s_val (36864 * t + 1223) (110592 * t + 3670) (by omega),
    s_val (110592 * t + 3670) (55296 * t + 1835) (by omega),
    s_val (55296 * t + 1835) (165888 * t + 5506) (by omega),
    s_val (165888 * t + 5506) (82944 * t + 2753) (by omega),
    s_val (82944 * t + 2753) (248832 * t + 8260) (by omega),
    s_val (248832 * t + 8260) (124416 * t + 4130) (by omega),
    s_val (124416 * t + 4130) (62208 * t + 2065) (by omega),
    s_val (62208 * t + 2065) (186624 * t + 6196) (by omega),
    s_val (186624 * t + 6196) (93312 * t + 3098) (by omega),
    s_val (93312 * t + 3098) (46656 * t + 1549) (by omega),
    s_val (46656 * t + 1549) (139968 * t + 4648) (by omega),
    s_val (139968 * t + 4648) (69984 * t + 2324) (by omega),
    s_val (69984 * t + 2324) (34992 * t + 1162) (by omega),
    s_val (34992 * t + 1162) (17496 * t + 581) (by omega),
    s_val (17496 * t + 581) (52488 * t + 1744) (by omega),
    s_val (52488 * t + 1744) (26244 * t + 872) (by omega),
    s_val (26244 * t + 872) (13122 * t + 436) (by omega)]
  omega

lemma desc_799 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 799) < 16384 * t + 799 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 799) (49152 * t + 2398) (by omega),
    s_val (49152 * t + 2398) (24576 * t + 1199) (by omega),
    s_val (24576 * t + 1199) (73728 * t + 3598) (by omega),
    s_val (73728 * t + 3598) (36864 * t + 1799) (by omega),
    s_val (36864 * t + 1799) (110592 * t + 5398) (by omega),
    s_val (110592 * t + 5398) (55296 * t + 2699) (by omega),
    s_val (55296 * t + 2699) (165888 * t + 8098) (by omega),
    s_val (165888 * t + 8098) (82944 * t + 4049) (by omega),
    s_val (82944 * t + 4049) (248832 * t + 12148) (by omega),
    s_val (248832 * t + 12148) (124416 * t + 6074) (by omega),
    s_val (124416 * t + 6074) (62208 * t + 3037) (by omega),
    s_val (62208 * t + 3037) (186624 * t + 9112) (by omega),
    s_val (186624 * t + 9112) (93312 * t + 4556) (by omega),
    s_val (93312 * t + 4556) (46656 * t + 2278) (by omega),
    s_val (46656 * t + 2278) (23328 * t + 1139) (by omega),
    s_val (23328 * t + 1139) (69984 * t + 3418) (by omega),
    s_val (69984 * t + 3418) (34992 * t + 1709) (by omega),
    s_val (34992 * t + 1709) (104976 * t + 5128) (by omega),
    s_val (104976 * t + 5128) (52488 * t + 2564) (by omega),
    s_val (52488 * t + 2564) (26244 * t + 1282) (by omega),
    s_val (26244 * t + 1282) (13122 * t + 641) (by omega)]
  omega

lemma desc_1071 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1071) < 16384 * t + 1071 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1071) (49152 * t + 3214) (by omega),
    s_val (49152 * t + 3214) (24576 * t + 1607) (by omega),
    s_val (24576 * t + 1607) (73728 * t + 4822) (by omega),
    s_val (73728 * t + 4822) (36864 * t + 2411) (by omega),
    s_val (36864 * t + 2411) (110592 * t + 7234) (by omega),
    s_val (110592 * t + 7234) (55296 * t + 3617) (by omega),
    s_val (55296 * t + 3617) (165888 * t + 10852) (by omega),
    s_val (165888 * t + 10852) (82944 * t + 5426) (by omega),
    s_val (82944 * t + 5426) (41472 * t + 2713) (by omega),
    s_val (41472 * t + 2713) (124416 * t + 8140) (by omega),
    s_val (124416 * t + 8140) (62208 * t + 4070) (by omega),
    s_val (62208 * t + 4070) (31104 * t + 2035) (by omega),
    s_val (31104 * t + 2035) (93312 * t + 6106) (by omega),
    s_val (93312 * t + 6106) (46656 * t + 3053) (by omega),
    s_val (46656 * t + 3053) (139968 * t + 9160) (by omega),
    s_val (139968 * t + 9160) (69984 * t + 4580) (by omega),
    s_val (69984 * t + 4580) (34992 * t + 2290) (by omega),
    s_val (34992 * t + 2290) (17496 * t + 1145) (by omega),
    s_val (17496 * t + 1145) (52488 * t + 3436) (by omega),
    s_val (52488 * t + 3436) (26244 * t + 1718) (by omega),
    s_val (26244 * t + 1718) (13122 * t + 859) (by omega)]
  omega

lemma desc_1087 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1087) < 16384 * t + 1087 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1087) (49152 * t + 3262) (by omega),
    s_val (49152 * t + 3262) (24576 * t + 1631) (by omega),
    s_val (24576 * t + 1631) (73728 * t + 4894) (by omega),
    s_val (73728 * t + 4894) (36864 * t + 2447) (by omega),
    s_val (36864 * t + 2447) (110592 * t + 7342) (by omega),
    s_val (110592 * t + 7342) (55296 * t + 3671) (by omega),
    s_val (55296 * t + 3671) (165888 * t + 11014) (by omega),
    s_val (165888 * t + 11014) (82944 * t + 5507) (by omega),
    s_val (82944 * t + 5507) (248832 * t + 16522) (by omega),
    s_val (248832 * t + 16522) (124416 * t + 8261) (by omega),
    s_val (124416 * t + 8261) (373248 * t + 24784) (by omega),
    s_val (373248 * t + 24784) (186624 * t + 12392) (by omega),
    s_val (186624 * t + 12392) (93312 * t + 6196) (by omega),
    s_val (93312 * t + 6196) (46656 * t + 3098) (by omega),
    s_val (46656 * t + 3098) (23328 * t + 1549) (by omega),
    s_val (23328 * t + 1549) (69984 * t + 4648) (by omega),
    s_val (69984 * t + 4648) (34992 * t + 2324) (by omega),
    s_val (34992 * t + 2324) (17496 * t + 1162) (by omega),
    s_val (17496 * t + 1162) (8748 * t + 581) (by omega)]
  omega

lemma desc_1327 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1327) < 16384 * t + 1327 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1327) (49152 * t + 3982) (by omega),
    s_val (49152 * t + 3982) (24576 * t + 1991) (by omega),
    s_val (24576 * t + 1991) (73728 * t + 5974) (by omega),
    s_val (73728 * t + 5974) (36864 * t + 2987) (by omega),
    s_val (36864 * t + 2987) (110592 * t + 8962) (by omega),
    s_val (110592 * t + 8962) (55296 * t + 4481) (by omega),
    s_val (55296 * t + 4481) (165888 * t + 13444) (by omega),
    s_val (165888 * t + 13444) (82944 * t + 6722) (by omega),
    s_val (82944 * t + 6722) (41472 * t + 3361) (by omega),
    s_val (41472 * t + 3361) (124416 * t + 10084) (by omega),
    s_val (124416 * t + 10084) (62208 * t + 5042) (by omega),
    s_val (62208 * t + 5042) (31104 * t + 2521) (by omega),
    s_val (31104 * t + 2521) (93312 * t + 7564) (by omega),
    s_val (93312 * t + 7564) (46656 * t + 3782) (by omega),
    s_val (46656 * t + 3782) (23328 * t + 1891) (by omega),
    s_val (23328 * t + 1891) (69984 * t + 5674) (by omega),
    s_val (69984 * t + 5674) (34992 * t + 2837) (by omega),
    s_val (34992 * t + 2837) (104976 * t + 8512) (by omega),
    s_val (104976 * t + 8512) (52488 * t + 4256) (by omega),
    s_val (52488 * t + 4256) (26244 * t + 2128) (by omega),
    s_val (26244 * t + 2128) (13122 * t + 1064) (by omega)]
  omega

lemma desc_1563 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1563) < 16384 * t + 1563 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1563) (49152 * t + 4690) (by omega),
    s_val (49152 * t + 4690) (24576 * t + 2345) (by omega),
    s_val (24576 * t + 2345) (73728 * t + 7036) (by omega),
    s_val (73728 * t + 7036) (36864 * t + 3518) (by omega),
    s_val (36864 * t + 3518) (18432 * t + 1759) (by omega),
    s_val (18432 * t + 1759) (55296 * t + 5278) (by omega),
    s_val (55296 * t + 5278) (27648 * t + 2639) (by omega),
    s_val (27648 * t + 2639) (82944 * t + 7918) (by omega),
    s_val (82944 * t + 7918) (41472 * t + 3959) (by omega),
    s_val (41472 * t + 3959) (124416 * t + 11878) (by omega),
    s_val (124416 * t + 11878) (62208 * t + 5939) (by omega),
    s_val (62208 * t + 5939) (186624 * t + 17818) (by omega),
    s_val (186624 * t + 17818) (93312 * t + 8909) (by omega),
    s_val (93312 * t + 8909) (279936 * t + 26728) (by omega),
    s_val (279936 * t + 26728) (139968 * t + 13364) (by omega),
    s_val (139968 * t + 13364) (69984 * t + 6682) (by omega),
    s_val (69984 * t + 6682) (34992 * t + 3341) (by omega),
    s_val (34992 * t + 3341) (104976 * t + 10024) (by omega),
    s_val (104976 * t + 10024) (52488 * t + 5012) (by omega),
    s_val (52488 * t + 5012) (26244 * t + 2506) (by omega),
    s_val (26244 * t + 2506) (13122 * t + 1253) (by omega)]
  omega

lemma desc_1567 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1567) < 16384 * t + 1567 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1567) (49152 * t + 4702) (by omega),
    s_val (49152 * t + 4702) (24576 * t + 2351) (by omega),
    s_val (24576 * t + 2351) (73728 * t + 7054) (by omega),
    s_val (73728 * t + 7054) (36864 * t + 3527) (by omega),
    s_val (36864 * t + 3527) (110592 * t + 10582) (by omega),
    s_val (110592 * t + 10582) (55296 * t + 5291) (by omega),
    s_val (55296 * t + 5291) (165888 * t + 15874) (by omega),
    s_val (165888 * t + 15874) (82944 * t + 7937) (by omega),
    s_val (82944 * t + 7937) (248832 * t + 23812) (by omega),
    s_val (248832 * t + 23812) (124416 * t + 11906) (by omega),
    s_val (124416 * t + 11906) (62208 * t + 5953) (by omega),
    s_val (62208 * t + 5953) (186624 * t + 17860) (by omega),
    s_val (186624 * t + 17860) (93312 * t + 8930) (by omega),
    s_val (93312 * t + 8930) (46656 * t + 4465) (by omega),
    s_val (46656 * t + 4465) (139968 * t + 13396) (by omega),
    s_val (139968 * t + 13396) (69984 * t + 6698) (by omega),
    s_val (69984 * t + 6698) (34992 * t + 3349) (by omega),
    s_val (34992 * t + 3349) (104976 * t + 10048) (by omega),
    s_val (104976 * t + 10048) (52488 * t + 5024) (by omega),
    s_val (52488 * t + 5024) (26244 * t + 2512) (by omega),
    s_val (26244 * t + 2512) (13122 * t + 1256) (by omega)]
  omega

lemma desc_1823 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1823) < 16384 * t + 1823 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1823) (49152 * t + 5470) (by omega),
    s_val (49152 * t + 5470) (24576 * t + 2735) (by omega),
    s_val (24576 * t + 2735) (73728 * t + 8206) (by omega),
    s_val (73728 * t + 8206) (36864 * t + 4103) (by omega),
    s_val (36864 * t + 4103) (110592 * t + 12310) (by omega),
    s_val (110592 * t + 12310) (55296 * t + 6155) (by omega),
    s_val (55296 * t + 6155) (165888 * t + 18466) (by omega),
    s_val (165888 * t + 18466) (82944 * t + 9233) (by omega),
    s_val (82944 * t + 9233) (248832 * t + 27700) (by omega),
    s_val (248832 * t + 27700) (124416 * t + 13850) (by omega),
    s_val (124416 * t + 13850) (62208 * t + 6925) (by omega),
    s_val (62208 * t + 6925) (186624 * t + 20776) (by omega),
    s_val (186624 * t + 20776) (93312 * t + 10388) (by omega),
    s_val (93312 * t + 10388) (46656 * t + 5194) (by omega),
    s_val (46656 * t + 5194) (23328 * t + 2597) (by omega),
    s_val (23328 * t + 2597) (69984 * t + 7792) (by omega),
    s_val (69984 * t + 7792) (34992 * t + 3896) (by omega),
    s_val (34992 * t + 3896) (17496 * t + 1948) (by omega),
    s_val (17496 * t + 1948) (8748 * t + 974) (by omega)]
  omega

lemma desc_1855 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 1855) < 16384 * t + 1855 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 1855) (49152 * t + 5566) (by omega),
    s_val (49152 * t + 5566) (24576 * t + 2783) (by omega),
    s_val (24576 * t + 2783) (73728 * t + 8350) (by omega),
    s_val (73728 * t + 8350) (36864 * t + 4175) (by omega),
    s_val (36864 * t + 4175) (110592 * t + 12526) (by omega),
    s_val (110592 * t + 12526) (55296 * t + 6263) (by omega),
    s_val (55296 * t + 6263) (165888 * t + 18790) (by omega),
    s_val (165888 * t + 18790) (82944 * t + 9395) (by omega),
    s_val (82944 * t + 9395) (248832 * t + 28186) (by omega),
    s_val (248832 * t + 28186) (124416 * t + 14093) (by omega),
    s_val (124416 * t + 14093) (373248 * t + 42280) (by omega),
    s_val (373248 * t + 42280) (186624 * t + 21140) (by omega),
    s_val (186624 * t + 21140) (93312 * t + 10570) (by omega),
    s_val (93312 * t + 10570) (46656 * t + 5285) (by omega),
    s_val (46656 * t + 5285) (139968 * t + 15856) (by omega),
    s_val (139968 * t + 15856) (69984 * t + 7928) (by omega),
    s_val (69984 * t + 7928) (34992 * t + 3964) (by omega),
    s_val (34992 * t + 3964) (17496 * t + 1982) (by omega),
    s_val (17496 * t + 1982) (8748 * t + 991) (by omega)]
  omega

lemma desc_2075 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2075) < 16384 * t + 2075 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2075) (49152 * t + 6226) (by omega),
    s_val (49152 * t + 6226) (24576 * t + 3113) (by omega),
    s_val (24576 * t + 3113) (73728 * t + 9340) (by omega),
    s_val (73728 * t + 9340) (36864 * t + 4670) (by omega),
    s_val (36864 * t + 4670) (18432 * t + 2335) (by omega),
    s_val (18432 * t + 2335) (55296 * t + 7006) (by omega),
    s_val (55296 * t + 7006) (27648 * t + 3503) (by omega),
    s_val (27648 * t + 3503) (82944 * t + 10510) (by omega),
    s_val (82944 * t + 10510) (41472 * t + 5255) (by omega),
    s_val (41472 * t + 5255) (124416 * t + 15766) (by omega),
    s_val (124416 * t + 15766) (62208 * t + 7883) (by omega),
    s_val (62208 * t + 7883) (186624 * t + 23650) (by omega),
    s_val (186624 * t + 23650) (93312 * t + 11825) (by omega),
    s_val (93312 * t + 11825) (279936 * t + 35476) (by omega),
    s_val (279936 * t + 35476) (139968 * t + 17738) (by omega),
    s_val (139968 * t + 17738) (69984 * t + 8869) (by omega),
    s_val (69984 * t + 8869) (209952 * t + 26608) (by omega),
    s_val (209952 * t + 26608) (104976 * t + 13304) (by omega),
    s_val (104976 * t + 13304) (52488 * t + 6652) (by omega),
    s_val (52488 * t + 6652) (26244 * t + 3326) (by omega),
    s_val (26244 * t + 3326) (13122 * t + 1663) (by omega)]
  omega

lemma desc_2079 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2079) < 16384 * t + 2079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2079) (49152 * t + 6238) (by omega),
    s_val (49152 * t + 6238) (24576 * t + 3119) (by omega),
    s_val (24576 * t + 3119) (73728 * t + 9358) (by omega),
    s_val (73728 * t + 9358) (36864 * t + 4679) (by omega),
    s_val (36864 * t + 4679) (110592 * t + 14038) (by omega),
    s_val (110592 * t + 14038) (55296 * t + 7019) (by omega),
    s_val (55296 * t + 7019) (165888 * t + 21058) (by omega),
    s_val (165888 * t + 21058) (82944 * t + 10529) (by omega),
    s_val (82944 * t + 10529) (248832 * t + 31588) (by omega),
    s_val (248832 * t + 31588) (124416 * t + 15794) (by omega),
    s_val (124416 * t + 15794) (62208 * t + 7897) (by omega),
    s_val (62208 * t + 7897) (186624 * t + 23692) (by omega),
    s_val (186624 * t + 23692) (93312 * t + 11846) (by omega),
    s_val (93312 * t + 11846) (46656 * t + 5923) (by omega),
    s_val (46656 * t + 5923) (139968 * t + 17770) (by omega),
    s_val (139968 * t + 17770) (69984 * t + 8885) (by omega),
    s_val (69984 * t + 8885) (209952 * t + 26656) (by omega),
    s_val (209952 * t + 26656) (104976 * t + 13328) (by omega),
    s_val (104976 * t + 13328) (52488 * t + 6664) (by omega),
    s_val (52488 * t + 6664) (26244 * t + 3332) (by omega),
    s_val (26244 * t + 3332) (13122 * t + 1666) (by omega)]
  omega

lemma desc_2095 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2095) < 16384 * t + 2095 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2095) (49152 * t + 6286) (by omega),
    s_val (49152 * t + 6286) (24576 * t + 3143) (by omega),
    s_val (24576 * t + 3143) (73728 * t + 9430) (by omega),
    s_val (73728 * t + 9430) (36864 * t + 4715) (by omega),
    s_val (36864 * t + 4715) (110592 * t + 14146) (by omega),
    s_val (110592 * t + 14146) (55296 * t + 7073) (by omega),
    s_val (55296 * t + 7073) (165888 * t + 21220) (by omega),
    s_val (165888 * t + 21220) (82944 * t + 10610) (by omega),
    s_val (82944 * t + 10610) (41472 * t + 5305) (by omega),
    s_val (41472 * t + 5305) (124416 * t + 15916) (by omega),
    s_val (124416 * t + 15916) (62208 * t + 7958) (by omega),
    s_val (62208 * t + 7958) (31104 * t + 3979) (by omega),
    s_val (31104 * t + 3979) (93312 * t + 11938) (by omega),
    s_val (93312 * t + 11938) (46656 * t + 5969) (by omega),
    s_val (46656 * t + 5969) (139968 * t + 17908) (by omega),
    s_val (139968 * t + 17908) (69984 * t + 8954) (by omega),
    s_val (69984 * t + 8954) (34992 * t + 4477) (by omega),
    s_val (34992 * t + 4477) (104976 * t + 13432) (by omega),
    s_val (104976 * t + 13432) (52488 * t + 6716) (by omega),
    s_val (52488 * t + 6716) (26244 * t + 3358) (by omega),
    s_val (26244 * t + 3358) (13122 * t + 1679) (by omega)]
  omega

lemma desc_2331 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2331) < 16384 * t + 2331 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2331) (49152 * t + 6994) (by omega),
    s_val (49152 * t + 6994) (24576 * t + 3497) (by omega),
    s_val (24576 * t + 3497) (73728 * t + 10492) (by omega),
    s_val (73728 * t + 10492) (36864 * t + 5246) (by omega),
    s_val (36864 * t + 5246) (18432 * t + 2623) (by omega),
    s_val (18432 * t + 2623) (55296 * t + 7870) (by omega),
    s_val (55296 * t + 7870) (27648 * t + 3935) (by omega),
    s_val (27648 * t + 3935) (82944 * t + 11806) (by omega),
    s_val (82944 * t + 11806) (41472 * t + 5903) (by omega),
    s_val (41472 * t + 5903) (124416 * t + 17710) (by omega),
    s_val (124416 * t + 17710) (62208 * t + 8855) (by omega),
    s_val (62208 * t + 8855) (186624 * t + 26566) (by omega),
    s_val (186624 * t + 26566) (93312 * t + 13283) (by omega),
    s_val (93312 * t + 13283) (279936 * t + 39850) (by omega),
    s_val (279936 * t + 39850) (139968 * t + 19925) (by omega),
    s_val (139968 * t + 19925) (419904 * t + 59776) (by omega),
    s_val (419904 * t + 59776) (209952 * t + 29888) (by omega),
    s_val (209952 * t + 29888) (104976 * t + 14944) (by omega),
    s_val (104976 * t + 14944) (52488 * t + 7472) (by omega),
    s_val (52488 * t + 7472) (26244 * t + 3736) (by omega),
    s_val (26244 * t + 3736) (13122 * t + 1868) (by omega)]
  omega

lemma desc_2351 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2351) < 16384 * t + 2351 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2351) (49152 * t + 7054) (by omega),
    s_val (49152 * t + 7054) (24576 * t + 3527) (by omega),
    s_val (24576 * t + 3527) (73728 * t + 10582) (by omega),
    s_val (73728 * t + 10582) (36864 * t + 5291) (by omega),
    s_val (36864 * t + 5291) (110592 * t + 15874) (by omega),
    s_val (110592 * t + 15874) (55296 * t + 7937) (by omega),
    s_val (55296 * t + 7937) (165888 * t + 23812) (by omega),
    s_val (165888 * t + 23812) (82944 * t + 11906) (by omega),
    s_val (82944 * t + 11906) (41472 * t + 5953) (by omega),
    s_val (41472 * t + 5953) (124416 * t + 17860) (by omega),
    s_val (124416 * t + 17860) (62208 * t + 8930) (by omega),
    s_val (62208 * t + 8930) (31104 * t + 4465) (by omega),
    s_val (31104 * t + 4465) (93312 * t + 13396) (by omega),
    s_val (93312 * t + 13396) (46656 * t + 6698) (by omega),
    s_val (46656 * t + 6698) (23328 * t + 3349) (by omega),
    s_val (23328 * t + 3349) (69984 * t + 10048) (by omega),
    s_val (69984 * t + 10048) (34992 * t + 5024) (by omega),
    s_val (34992 * t + 5024) (17496 * t + 2512) (by omega),
    s_val (17496 * t + 2512) (8748 * t + 1256) (by omega)]
  omega

lemma desc_2587 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2587) < 16384 * t + 2587 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2587) (49152 * t + 7762) (by omega),
    s_val (49152 * t + 7762) (24576 * t + 3881) (by omega),
    s_val (24576 * t + 3881) (73728 * t + 11644) (by omega),
    s_val (73728 * t + 11644) (36864 * t + 5822) (by omega),
    s_val (36864 * t + 5822) (18432 * t + 2911) (by omega),
    s_val (18432 * t + 2911) (55296 * t + 8734) (by omega),
    s_val (55296 * t + 8734) (27648 * t + 4367) (by omega),
    s_val (27648 * t + 4367) (82944 * t + 13102) (by omega),
    s_val (82944 * t + 13102) (41472 * t + 6551) (by omega),
    s_val (41472 * t + 6551) (124416 * t + 19654) (by omega),
    s_val (124416 * t + 19654) (62208 * t + 9827) (by omega),
    s_val (62208 * t + 9827) (186624 * t + 29482) (by omega),
    s_val (186624 * t + 29482) (93312 * t + 14741) (by omega),
    s_val (93312 * t + 14741) (279936 * t + 44224) (by omega),
    s_val (279936 * t + 44224) (139968 * t + 22112) (by omega),
    s_val (139968 * t + 22112) (69984 * t + 11056) (by omega),
    s_val (69984 * t + 11056) (34992 * t + 5528) (by omega),
    s_val (34992 * t + 5528) (17496 * t + 2764) (by omega),
    s_val (17496 * t + 2764) (8748 * t + 1382) (by omega)]
  omega

lemma desc_2591 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2591) < 16384 * t + 2591 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2591) (49152 * t + 7774) (by omega),
    s_val (49152 * t + 7774) (24576 * t + 3887) (by omega),
    s_val (24576 * t + 3887) (73728 * t + 11662) (by omega),
    s_val (73728 * t + 11662) (36864 * t + 5831) (by omega),
    s_val (36864 * t + 5831) (110592 * t + 17494) (by omega),
    s_val (110592 * t + 17494) (55296 * t + 8747) (by omega),
    s_val (55296 * t + 8747) (165888 * t + 26242) (by omega),
    s_val (165888 * t + 26242) (82944 * t + 13121) (by omega),
    s_val (82944 * t + 13121) (248832 * t + 39364) (by omega),
    s_val (248832 * t + 39364) (124416 * t + 19682) (by omega),
    s_val (124416 * t + 19682) (62208 * t + 9841) (by omega),
    s_val (62208 * t + 9841) (186624 * t + 29524) (by omega),
    s_val (186624 * t + 29524) (93312 * t + 14762) (by omega),
    s_val (93312 * t + 14762) (46656 * t + 7381) (by omega),
    s_val (46656 * t + 7381) (139968 * t + 22144) (by omega),
    s_val (139968 * t + 22144) (69984 * t + 11072) (by omega),
    s_val (69984 * t + 11072) (34992 * t + 5536) (by omega),
    s_val (34992 * t + 5536) (17496 * t + 2768) (by omega),
    s_val (17496 * t + 2768) (8748 * t + 1384) (by omega)]
  omega

lemma desc_2607 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 2607) < 16384 * t + 2607 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 2607) (49152 * t + 7822) (by omega),
    s_val (49152 * t + 7822) (24576 * t + 3911) (by omega),
    s_val (24576 * t + 3911) (73728 * t + 11734) (by omega),
    s_val (73728 * t + 11734) (36864 * t + 5867) (by omega),
    s_val (36864 * t + 5867) (110592 * t + 17602) (by omega),
    s_val (110592 * t + 17602) (55296 * t + 8801) (by omega),
    s_val (55296 * t + 8801) (165888 * t + 26404) (by omega),
    s_val (165888 * t + 26404) (82944 * t + 13202) (by omega),
    s_val (82944 * t + 13202) (41472 * t + 6601) (by omega),
    s_val (41472 * t + 6601) (124416 * t + 19804) (by omega),
    s_val (124416 * t + 19804) (62208 * t + 9902) (by omega),
    s_val (62208 * t + 9902) (31104 * t + 4951) (by omega),
    s_val (31104 * t + 4951) (93312 * t + 14854) (by omega),
    s_val (93312 * t + 14854) (46656 * t + 7427) (by omega),
    s_val (46656 * t + 7427) (139968 * t + 22282) (by omega),
    s_val (139968 * t + 22282) (69984 * t + 11141) (by omega),
    s_val (69984 * t + 11141) (209952 * t + 33424) (by omega),
    s_val (209952 * t + 33424) (104976 * t + 16712) (by omega),
    s_val (104976 * t + 16712) (52488 * t + 8356) (by omega),
    s_val (52488 * t + 8356) (26244 * t + 4178) (by omega),
    s_val (26244 * t + 4178) (13122 * t + 2089) (by omega)]
  omega

lemma desc_3119 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 3119) < 16384 * t + 3119 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3119) (49152 * t + 9358) (by omega),
    s_val (49152 * t + 9358) (24576 * t + 4679) (by omega),
    s_val (24576 * t + 4679) (73728 * t + 14038) (by omega),
    s_val (73728 * t + 14038) (36864 * t + 7019) (by omega),
    s_val (36864 * t + 7019) (110592 * t + 21058) (by omega),
    s_val (110592 * t + 21058) (55296 * t + 10529) (by omega),
    s_val (55296 * t + 10529) (165888 * t + 31588) (by omega),
    s_val (165888 * t + 31588) (82944 * t + 15794) (by omega),
    s_val (82944 * t + 15794) (41472 * t + 7897) (by omega),
    s_val (41472 * t + 7897) (124416 * t + 23692) (by omega),
    s_val (124416 * t + 23692) (62208 * t + 11846) (by omega),
    s_val (62208 * t + 11846) (31104 * t + 5923) (by omega),
    s_val (31104 * t + 5923) (93312 * t + 17770) (by omega),
    s_val (93312 * t + 17770) (46656 * t + 8885) (by omega),
    s_val (46656 * t + 8885) (139968 * t + 26656) (by omega),
    s_val (139968 * t + 26656) (69984 * t + 13328) (by omega),
    s_val (69984 * t + 13328) (34992 * t + 6664) (by omega),
    s_val (34992 * t + 6664) (17496 * t + 3332) (by omega),
    s_val (17496 * t + 3332) (8748 * t + 1666) (by omega)]
  omega

lemma desc_3135 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 3135) < 16384 * t + 3135 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3135) (49152 * t + 9406) (by omega),
    s_val (49152 * t + 9406) (24576 * t + 4703) (by omega),
    s_val (24576 * t + 4703) (73728 * t + 14110) (by omega),
    s_val (73728 * t + 14110) (36864 * t + 7055) (by omega),
    s_val (36864 * t + 7055) (110592 * t + 21166) (by omega),
    s_val (110592 * t + 21166) (55296 * t + 10583) (by omega),
    s_val (55296 * t + 10583) (165888 * t + 31750) (by omega),
    s_val (165888 * t + 31750) (82944 * t + 15875) (by omega),
    s_val (82944 * t + 15875) (248832 * t + 47626) (by omega),
    s_val (248832 * t + 47626) (124416 * t + 23813) (by omega),
    s_val (124416 * t + 23813) (373248 * t + 71440) (by omega),
    s_val (373248 * t + 71440) (186624 * t + 35720) (by omega),
    s_val (186624 * t + 35720) (93312 * t + 17860) (by omega),
    s_val (93312 * t + 17860) (46656 * t + 8930) (by omega),
    s_val (46656 * t + 8930) (23328 * t + 4465) (by omega),
    s_val (23328 * t + 4465) (69984 * t + 13396) (by omega),
    s_val (69984 * t + 13396) (34992 * t + 6698) (by omega),
    s_val (34992 * t + 6698) (17496 * t + 3349) (by omega),
    s_val (17496 * t + 3349) (52488 * t + 10048) (by omega),
    s_val (52488 * t + 10048) (26244 * t + 5024) (by omega),
    s_val (26244 * t + 5024) (13122 * t + 2512) (by omega)]
  omega

lemma desc_3143 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 3143) < 16384 * t + 3143 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3143) (49152 * t + 9430) (by omega),
    s_val (49152 * t + 9430) (24576 * t + 4715) (by omega),
    s_val (24576 * t + 4715) (73728 * t + 14146) (by omega),
    s_val (73728 * t + 14146) (36864 * t + 7073) (by omega),
    s_val (36864 * t + 7073) (110592 * t + 21220) (by omega),
    s_val (110592 * t + 21220) (55296 * t + 10610) (by omega),
    s_val (55296 * t + 10610) (27648 * t + 5305) (by omega),
    s_val (27648 * t + 5305) (82944 * t + 15916) (by omega),
    s_val (82944 * t + 15916) (41472 * t + 7958) (by omega),
    s_val (41472 * t + 7958) (20736 * t + 3979) (by omega),
    s_val (20736 * t + 3979) (62208 * t + 11938) (by omega),
    s_val (62208 * t + 11938) (31104 * t + 5969) (by omega),
    s_val (31104 * t + 5969) (93312 * t + 17908) (by omega),
    s_val (93312 * t + 17908) (46656 * t + 8954) (by omega),
    s_val (46656 * t + 8954) (23328 * t + 4477) (by omega),
    s_val (23328 * t + 4477) (69984 * t + 13432) (by omega),
    s_val (69984 * t + 13432) (34992 * t + 6716) (by omega),
    s_val (34992 * t + 6716) (17496 * t + 3358) (by omega),
    s_val (17496 * t + 3358) (8748 * t + 1679) (by omega)]
  omega

lemma desc_3903 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 3903) < 16384 * t + 3903 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3903) (49152 * t + 11710) (by omega),
    s_val (49152 * t + 11710) (24576 * t + 5855) (by omega),
    s_val (24576 * t + 5855) (73728 * t + 17566) (by omega),
    s_val (73728 * t + 17566) (36864 * t + 8783) (by omega),
    s_val (36864 * t + 8783) (110592 * t + 26350) (by omega),
    s_val (110592 * t + 26350) (55296 * t + 13175) (by omega),
    s_val (55296 * t + 13175) (165888 * t + 39526) (by omega),
    s_val (165888 * t + 39526) (82944 * t + 19763) (by omega),
    s_val (82944 * t + 19763) (248832 * t + 59290) (by omega),
    s_val (248832 * t + 59290) (124416 * t + 29645) (by omega),
    s_val (124416 * t + 29645) (373248 * t + 88936) (by omega),
    s_val (373248 * t + 88936) (186624 * t + 44468) (by omega),
    s_val (186624 * t + 44468) (93312 * t + 22234) (by omega),
    s_val (93312 * t + 22234) (46656 * t + 11117) (by omega),
    s_val (46656 * t + 11117) (139968 * t + 33352) (by omega),
    s_val (139968 * t + 33352) (69984 * t + 16676) (by omega),
    s_val (69984 * t + 16676) (34992 * t + 8338) (by omega),
    s_val (34992 * t + 8338) (17496 * t + 4169) (by omega),
    s_val (17496 * t + 4169) (52488 * t + 12508) (by omega),
    s_val (52488 * t + 12508) (26244 * t + 6254) (by omega),
    s_val (26244 * t + 6254) (13122 * t + 3127) (by omega)]
  omega

lemma desc_3911 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 3911) < 16384 * t + 3911 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 3911) (49152 * t + 11734) (by omega),
    s_val (49152 * t + 11734) (24576 * t + 5867) (by omega),
    s_val (24576 * t + 5867) (73728 * t + 17602) (by omega),
    s_val (73728 * t + 17602) (36864 * t + 8801) (by omega),
    s_val (36864 * t + 8801) (110592 * t + 26404) (by omega),
    s_val (110592 * t + 26404) (55296 * t + 13202) (by omega),
    s_val (55296 * t + 13202) (27648 * t + 6601) (by omega),
    s_val (27648 * t + 6601) (82944 * t + 19804) (by omega),
    s_val (82944 * t + 19804) (41472 * t + 9902) (by omega),
    s_val (41472 * t + 9902) (20736 * t + 4951) (by omega),
    s_val (20736 * t + 4951) (62208 * t + 14854) (by omega),
    s_val (62208 * t + 14854) (31104 * t + 7427) (by omega),
    s_val (31104 * t + 7427) (93312 * t + 22282) (by omega),
    s_val (93312 * t + 22282) (46656 * t + 11141) (by omega),
    s_val (46656 * t + 11141) (139968 * t + 33424) (by omega),
    s_val (139968 * t + 33424) (69984 * t + 16712) (by omega),
    s_val (69984 * t + 16712) (34992 * t + 8356) (by omega),
    s_val (34992 * t + 8356) (17496 * t + 4178) (by omega),
    s_val (17496 * t + 4178) (8748 * t + 2089) (by omega)]
  omega

lemma desc_4159 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 4159) < 16384 * t + 4159 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4159) (49152 * t + 12478) (by omega),
    s_val (49152 * t + 12478) (24576 * t + 6239) (by omega),
    s_val (24576 * t + 6239) (73728 * t + 18718) (by omega),
    s_val (73728 * t + 18718) (36864 * t + 9359) (by omega),
    s_val (36864 * t + 9359) (110592 * t + 28078) (by omega),
    s_val (110592 * t + 28078) (55296 * t + 14039) (by omega),
    s_val (55296 * t + 14039) (165888 * t + 42118) (by omega),
    s_val (165888 * t + 42118) (82944 * t + 21059) (by omega),
    s_val (82944 * t + 21059) (248832 * t + 63178) (by omega),
    s_val (248832 * t + 63178) (124416 * t + 31589) (by omega),
    s_val (124416 * t + 31589) (373248 * t + 94768) (by omega),
    s_val (373248 * t + 94768) (186624 * t + 47384) (by omega),
    s_val (186624 * t + 47384) (93312 * t + 23692) (by omega),
    s_val (93312 * t + 23692) (46656 * t + 11846) (by omega),
    s_val (46656 * t + 11846) (23328 * t + 5923) (by omega),
    s_val (23328 * t + 5923) (69984 * t + 17770) (by omega),
    s_val (69984 * t + 17770) (34992 * t + 8885) (by omega),
    s_val (34992 * t + 8885) (104976 * t + 26656) (by omega),
    s_val (104976 * t + 26656) (52488 * t + 13328) (by omega),
    s_val (52488 * t + 13328) (26244 * t + 6664) (by omega),
    s_val (26244 * t + 6664) (13122 * t + 3332) (by omega)]
  omega

lemma desc_4927 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 4927) < 16384 * t + 4927 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 4927) (49152 * t + 14782) (by omega),
    s_val (49152 * t + 14782) (24576 * t + 7391) (by omega),
    s_val (24576 * t + 7391) (73728 * t + 22174) (by omega),
    s_val (73728 * t + 22174) (36864 * t + 11087) (by omega),
    s_val (36864 * t + 11087) (110592 * t + 33262) (by omega),
    s_val (110592 * t + 33262) (55296 * t + 16631) (by omega),
    s_val (55296 * t + 16631) (165888 * t + 49894) (by omega),
    s_val (165888 * t + 49894) (82944 * t + 24947) (by omega),
    s_val (82944 * t + 24947) (248832 * t + 74842) (by omega),
    s_val (248832 * t + 74842) (124416 * t + 37421) (by omega),
    s_val (124416 * t + 37421) (373248 * t + 112264) (by omega),
    s_val (373248 * t + 112264) (186624 * t + 56132) (by omega),
    s_val (186624 * t + 56132) (93312 * t + 28066) (by omega),
    s_val (93312 * t + 28066) (46656 * t + 14033) (by omega),
    s_val (46656 * t + 14033) (139968 * t + 42100) (by omega),
    s_val (139968 * t + 42100) (69984 * t + 21050) (by omega),
    s_val (69984 * t + 21050) (34992 * t + 10525) (by omega),
    s_val (34992 * t + 10525) (104976 * t + 31576) (by omega),
    s_val (104976 * t + 31576) (52488 * t + 15788) (by omega),
    s_val (52488 * t + 15788) (26244 * t + 7894) (by omega),
    s_val (26244 * t + 7894) (13122 * t + 3947) (by omega)]
  omega

lemma desc_5183 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5183) < 16384 * t + 5183 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5183) (49152 * t + 15550) (by omega),
    s_val (49152 * t + 15550) (24576 * t + 7775) (by omega),
    s_val (24576 * t + 7775) (73728 * t + 23326) (by omega),
    s_val (73728 * t + 23326) (36864 * t + 11663) (by omega),
    s_val (36864 * t + 11663) (110592 * t + 34990) (by omega),
    s_val (110592 * t + 34990) (55296 * t + 17495) (by omega),
    s_val (55296 * t + 17495) (165888 * t + 52486) (by omega),
    s_val (165888 * t + 52486) (82944 * t + 26243) (by omega),
    s_val (82944 * t + 26243) (248832 * t + 78730) (by omega),
    s_val (248832 * t + 78730) (124416 * t + 39365) (by omega),
    s_val (124416 * t + 39365) (373248 * t + 118096) (by omega),
    s_val (373248 * t + 118096) (186624 * t + 59048) (by omega),
    s_val (186624 * t + 59048) (93312 * t + 29524) (by omega),
    s_val (93312 * t + 29524) (46656 * t + 14762) (by omega),
    s_val (46656 * t + 14762) (23328 * t + 7381) (by omega),
    s_val (23328 * t + 7381) (69984 * t + 22144) (by omega),
    s_val (69984 * t + 22144) (34992 * t + 11072) (by omega),
    s_val (34992 * t + 11072) (17496 * t + 5536) (by omega),
    s_val (17496 * t + 5536) (8748 * t + 2768) (by omega)]
  omega

lemma desc_5191 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5191) < 16384 * t + 5191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5191) (49152 * t + 15574) (by omega),
    s_val (49152 * t + 15574) (24576 * t + 7787) (by omega),
    s_val (24576 * t + 7787) (73728 * t + 23362) (by omega),
    s_val (73728 * t + 23362) (36864 * t + 11681) (by omega),
    s_val (36864 * t + 11681) (110592 * t + 35044) (by omega),
    s_val (110592 * t + 35044) (55296 * t + 17522) (by omega),
    s_val (55296 * t + 17522) (27648 * t + 8761) (by omega),
    s_val (27648 * t + 8761) (82944 * t + 26284) (by omega),
    s_val (82944 * t + 26284) (41472 * t + 13142) (by omega),
    s_val (41472 * t + 13142) (20736 * t + 6571) (by omega),
    s_val (20736 * t + 6571) (62208 * t + 19714) (by omega),
    s_val (62208 * t + 19714) (31104 * t + 9857) (by omega),
    s_val (31104 * t + 9857) (93312 * t + 29572) (by omega),
    s_val (93312 * t + 29572) (46656 * t + 14786) (by omega),
    s_val (46656 * t + 14786) (23328 * t + 7393) (by omega),
    s_val (23328 * t + 7393) (69984 * t + 22180) (by omega),
    s_val (69984 * t + 22180) (34992 * t + 11090) (by omega),
    s_val (34992 * t + 11090) (17496 * t + 5545) (by omega),
    s_val (17496 * t + 5545) (52488 * t + 16636) (by omega),
    s_val (52488 * t + 16636) (26244 * t + 8318) (by omega),
    s_val (26244 * t + 8318) (13122 * t + 4159) (by omega)]
  omega

lemma desc_5439 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5439) < 16384 * t + 5439 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5439) (49152 * t + 16318) (by omega),
    s_val (49152 * t + 16318) (24576 * t + 8159) (by omega),
    s_val (24576 * t + 8159) (73728 * t + 24478) (by omega),
    s_val (73728 * t + 24478) (36864 * t + 12239) (by omega),
    s_val (36864 * t + 12239) (110592 * t + 36718) (by omega),
    s_val (110592 * t + 36718) (55296 * t + 18359) (by omega),
    s_val (55296 * t + 18359) (165888 * t + 55078) (by omega),
    s_val (165888 * t + 55078) (82944 * t + 27539) (by omega),
    s_val (82944 * t + 27539) (248832 * t + 82618) (by omega),
    s_val (248832 * t + 82618) (124416 * t + 41309) (by omega),
    s_val (124416 * t + 41309) (373248 * t + 123928) (by omega),
    s_val (373248 * t + 123928) (186624 * t + 61964) (by omega),
    s_val (186624 * t + 61964) (93312 * t + 30982) (by omega),
    s_val (93312 * t + 30982) (46656 * t + 15491) (by omega),
    s_val (46656 * t + 15491) (139968 * t + 46474) (by omega),
    s_val (139968 * t + 46474) (69984 * t + 23237) (by omega),
    s_val (69984 * t + 23237) (209952 * t + 69712) (by omega),
    s_val (209952 * t + 69712) (104976 * t + 34856) (by omega),
    s_val (104976 * t + 34856) (52488 * t + 17428) (by omega),
    s_val (52488 * t + 17428) (26244 * t + 8714) (by omega),
    s_val (26244 * t + 8714) (13122 * t + 4357) (by omega)]
  omega

lemma desc_5919 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5919) < 16384 * t + 5919 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5919) (49152 * t + 17758) (by omega),
    s_val (49152 * t + 17758) (24576 * t + 8879) (by omega),
    s_val (24576 * t + 8879) (73728 * t + 26638) (by omega),
    s_val (73728 * t + 26638) (36864 * t + 13319) (by omega),
    s_val (36864 * t + 13319) (110592 * t + 39958) (by omega),
    s_val (110592 * t + 39958) (55296 * t + 19979) (by omega),
    s_val (55296 * t + 19979) (165888 * t + 59938) (by omega),
    s_val (165888 * t + 59938) (82944 * t + 29969) (by omega),
    s_val (82944 * t + 29969) (248832 * t + 89908) (by omega),
    s_val (248832 * t + 89908) (124416 * t + 44954) (by omega),
    s_val (124416 * t + 44954) (62208 * t + 22477) (by omega),
    s_val (62208 * t + 22477) (186624 * t + 67432) (by omega),
    s_val (186624 * t + 67432) (93312 * t + 33716) (by omega),
    s_val (93312 * t + 33716) (46656 * t + 16858) (by omega),
    s_val (46656 * t + 16858) (23328 * t + 8429) (by omega),
    s_val (23328 * t + 8429) (69984 * t + 25288) (by omega),
    s_val (69984 * t + 25288) (34992 * t + 12644) (by omega),
    s_val (34992 * t + 12644) (17496 * t + 6322) (by omega),
    s_val (17496 * t + 6322) (8748 * t + 3161) (by omega)]
  omega

lemma desc_5951 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5951) < 16384 * t + 5951 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5951) (49152 * t + 17854) (by omega),
    s_val (49152 * t + 17854) (24576 * t + 8927) (by omega),
    s_val (24576 * t + 8927) (73728 * t + 26782) (by omega),
    s_val (73728 * t + 26782) (36864 * t + 13391) (by omega),
    s_val (36864 * t + 13391) (110592 * t + 40174) (by omega),
    s_val (110592 * t + 40174) (55296 * t + 20087) (by omega),
    s_val (55296 * t + 20087) (165888 * t + 60262) (by omega),
    s_val (165888 * t + 60262) (82944 * t + 30131) (by omega),
    s_val (82944 * t + 30131) (248832 * t + 90394) (by omega),
    s_val (248832 * t + 90394) (124416 * t + 45197) (by omega),
    s_val (124416 * t + 45197) (373248 * t + 135592) (by omega),
    s_val (373248 * t + 135592) (186624 * t + 67796) (by omega),
    s_val (186624 * t + 67796) (93312 * t + 33898) (by omega),
    s_val (93312 * t + 33898) (46656 * t + 16949) (by omega),
    s_val (46656 * t + 16949) (139968 * t + 50848) (by omega),
    s_val (139968 * t + 50848) (69984 * t + 25424) (by omega),
    s_val (69984 * t + 25424) (34992 * t + 12712) (by omega),
    s_val (34992 * t + 12712) (17496 * t + 6356) (by omega),
    s_val (17496 * t + 6356) (8748 * t + 3178) (by omega)]
  omega

lemma desc_5959 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 5959) < 16384 * t + 5959 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 5959) (49152 * t + 17878) (by omega),
    s_val (49152 * t + 17878) (24576 * t + 8939) (by omega),
    s_val (24576 * t + 8939) (73728 * t + 26818) (by omega),
    s_val (73728 * t + 26818) (36864 * t + 13409) (by omega),
    s_val (36864 * t + 13409) (110592 * t + 40228) (by omega),
    s_val (110592 * t + 40228) (55296 * t + 20114) (by omega),
    s_val (55296 * t + 20114) (27648 * t + 10057) (by omega),
    s_val (27648 * t + 10057) (82944 * t + 30172) (by omega),
    s_val (82944 * t + 30172) (41472 * t + 15086) (by omega),
    s_val (41472 * t + 15086) (20736 * t + 7543) (by omega),
    s_val (20736 * t + 7543) (62208 * t + 22630) (by omega),
    s_val (62208 * t + 22630) (31104 * t + 11315) (by omega),
    s_val (31104 * t + 11315) (93312 * t + 33946) (by omega),
    s_val (93312 * t + 33946) (46656 * t + 16973) (by omega),
    s_val (46656 * t + 16973) (139968 * t + 50920) (by omega),
    s_val (139968 * t + 50920) (69984 * t + 25460) (by omega),
    s_val (69984 * t + 25460) (34992 * t + 12730) (by omega),
    s_val (34992 * t + 12730) (17496 * t + 6365) (by omega),
    s_val (17496 * t + 6365) (52488 * t + 19096) (by omega),
    s_val (52488 * t + 19096) (26244 * t + 9548) (by omega),
    s_val (26244 * t + 9548) (13122 * t + 4774) (by omega)]
  omega

lemma desc_6215 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 6215) < 16384 * t + 6215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6215) (49152 * t + 18646) (by omega),
    s_val (49152 * t + 18646) (24576 * t + 9323) (by omega),
    s_val (24576 * t + 9323) (73728 * t + 27970) (by omega),
    s_val (73728 * t + 27970) (36864 * t + 13985) (by omega),
    s_val (36864 * t + 13985) (110592 * t + 41956) (by omega),
    s_val (110592 * t + 41956) (55296 * t + 20978) (by omega),
    s_val (55296 * t + 20978) (27648 * t + 10489) (by omega),
    s_val (27648 * t + 10489) (82944 * t + 31468) (by omega),
    s_val (82944 * t + 31468) (41472 * t + 15734) (by omega),
    s_val (41472 * t + 15734) (20736 * t + 7867) (by omega),
    s_val (20736 * t + 7867) (62208 * t + 23602) (by omega),
    s_val (62208 * t + 23602) (31104 * t + 11801) (by omega),
    s_val (31104 * t + 11801) (93312 * t + 35404) (by omega),
    s_val (93312 * t + 35404) (46656 * t + 17702) (by omega),
    s_val (46656 * t + 17702) (23328 * t + 8851) (by omega),
    s_val (23328 * t + 8851) (69984 * t + 26554) (by omega),
    s_val (69984 * t + 26554) (34992 * t + 13277) (by omega),
    s_val (34992 * t + 13277) (104976 * t + 39832) (by omega),
    s_val (104976 * t + 39832) (52488 * t + 19916) (by omega),
    s_val (52488 * t + 19916) (26244 * t + 9958) (by omega),
    s_val (26244 * t + 9958) (13122 * t + 4979) (by omega)]
  omega

lemma desc_6447 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 6447) < 16384 * t + 6447 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6447) (49152 * t + 19342) (by omega),
    s_val (49152 * t + 19342) (24576 * t + 9671) (by omega),
    s_val (24576 * t + 9671) (73728 * t + 29014) (by omega),
    s_val (73728 * t + 29014) (36864 * t + 14507) (by omega),
    s_val (36864 * t + 14507) (110592 * t + 43522) (by omega),
    s_val (110592 * t + 43522) (55296 * t + 21761) (by omega),
    s_val (55296 * t + 21761) (165888 * t + 65284) (by omega),
    s_val (165888 * t + 65284) (82944 * t + 32642) (by omega),
    s_val (82944 * t + 32642) (41472 * t + 16321) (by omega),
    s_val (41472 * t + 16321) (124416 * t + 48964) (by omega),
    s_val (124416 * t + 48964) (62208 * t + 24482) (by omega),
    s_val (62208 * t + 24482) (31104 * t + 12241) (by omega),
    s_val (31104 * t + 12241) (93312 * t + 36724) (by omega),
    s_val (93312 * t + 36724) (46656 * t + 18362) (by omega),
    s_val (46656 * t + 18362) (23328 * t + 9181) (by omega),
    s_val (23328 * t + 9181) (69984 * t + 27544) (by omega),
    s_val (69984 * t + 27544) (34992 * t + 13772) (by omega),
    s_val (34992 * t + 13772) (17496 * t + 6886) (by omega),
    s_val (17496 * t + 6886) (8748 * t + 3443) (by omega)]
  omega

lemma desc_6683 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 6683) < 16384 * t + 6683 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6683) (49152 * t + 20050) (by omega),
    s_val (49152 * t + 20050) (24576 * t + 10025) (by omega),
    s_val (24576 * t + 10025) (73728 * t + 30076) (by omega),
    s_val (73728 * t + 30076) (36864 * t + 15038) (by omega),
    s_val (36864 * t + 15038) (18432 * t + 7519) (by omega),
    s_val (18432 * t + 7519) (55296 * t + 22558) (by omega),
    s_val (55296 * t + 22558) (27648 * t + 11279) (by omega),
    s_val (27648 * t + 11279) (82944 * t + 33838) (by omega),
    s_val (82944 * t + 33838) (41472 * t + 16919) (by omega),
    s_val (41472 * t + 16919) (124416 * t + 50758) (by omega),
    s_val (124416 * t + 50758) (62208 * t + 25379) (by omega),
    s_val (62208 * t + 25379) (186624 * t + 76138) (by omega),
    s_val (186624 * t + 76138) (93312 * t + 38069) (by omega),
    s_val (93312 * t + 38069) (279936 * t + 114208) (by omega),
    s_val (279936 * t + 114208) (139968 * t + 57104) (by omega),
    s_val (139968 * t + 57104) (69984 * t + 28552) (by omega),
    s_val (69984 * t + 28552) (34992 * t + 14276) (by omega),
    s_val (34992 * t + 14276) (17496 * t + 7138) (by omega),
    s_val (17496 * t + 7138) (8748 * t + 3569) (by omega)]
  omega

lemma desc_6687 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 6687) < 16384 * t + 6687 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6687) (49152 * t + 20062) (by omega),
    s_val (49152 * t + 20062) (24576 * t + 10031) (by omega),
    s_val (24576 * t + 10031) (73728 * t + 30094) (by omega),
    s_val (73728 * t + 30094) (36864 * t + 15047) (by omega),
    s_val (36864 * t + 15047) (110592 * t + 45142) (by omega),
    s_val (110592 * t + 45142) (55296 * t + 22571) (by omega),
    s_val (55296 * t + 22571) (165888 * t + 67714) (by omega),
    s_val (165888 * t + 67714) (82944 * t + 33857) (by omega),
    s_val (82944 * t + 33857) (248832 * t + 101572) (by omega),
    s_val (248832 * t + 101572) (124416 * t + 50786) (by omega),
    s_val (124416 * t + 50786) (62208 * t + 25393) (by omega),
    s_val (62208 * t + 25393) (186624 * t + 76180) (by omega),
    s_val (186624 * t + 76180) (93312 * t + 38090) (by omega),
    s_val (93312 * t + 38090) (46656 * t + 19045) (by omega),
    s_val (46656 * t + 19045) (139968 * t + 57136) (by omega),
    s_val (139968 * t + 57136) (69984 * t + 28568) (by omega),
    s_val (69984 * t + 28568) (34992 * t + 14284) (by omega),
    s_val (34992 * t + 14284) (17496 * t + 7142) (by omega),
    s_val (17496 * t + 7142) (8748 * t + 3571) (by omega)]
  omega

lemma desc_6983 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 6983) < 16384 * t + 6983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 6983) (49152 * t + 20950) (by omega),
    s_val (49152 * t + 20950) (24576 * t + 10475) (by omega),
    s_val (24576 * t + 10475) (73728 * t + 31426) (by omega),
    s_val (73728 * t + 31426) (36864 * t + 15713) (by omega),
    s_val (36864 * t + 15713) (110592 * t + 47140) (by omega),
    s_val (110592 * t + 47140) (55296 * t + 23570) (by omega),
    s_val (55296 * t + 23570) (27648 * t + 11785) (by omega),
    s_val (27648 * t + 11785) (82944 * t + 35356) (by omega),
    s_val (82944 * t + 35356) (41472 * t + 17678) (by omega),
    s_val (41472 * t + 17678) (20736 * t + 8839) (by omega),
    s_val (20736 * t + 8839) (62208 * t + 26518) (by omega),
    s_val (62208 * t + 26518) (31104 * t + 13259) (by omega),
    s_val (31104 * t + 13259) (93312 * t + 39778) (by omega),
    s_val (93312 * t + 39778) (46656 * t + 19889) (by omega),
    s_val (46656 * t + 19889) (139968 * t + 59668) (by omega),
    s_val (139968 * t + 59668) (69984 * t + 29834) (by omega),
    s_val (69984 * t + 29834) (34992 * t + 14917) (by omega),
    s_val (34992 * t + 14917) (104976 * t + 44752) (by omega),
    s_val (104976 * t + 44752) (52488 * t + 22376) (by omega),
    s_val (52488 * t + 22376) (26244 * t + 11188) (by omega),
    s_val (26244 * t + 11188) (13122 * t + 5594) (by omega)]
  omega

lemma desc_7215 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 7215) < 16384 * t + 7215 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7215) (49152 * t + 21646) (by omega),
    s_val (49152 * t + 21646) (24576 * t + 10823) (by omega),
    s_val (24576 * t + 10823) (73728 * t + 32470) (by omega),
    s_val (73728 * t + 32470) (36864 * t + 16235) (by omega),
    s_val (36864 * t + 16235) (110592 * t + 48706) (by omega),
    s_val (110592 * t + 48706) (55296 * t + 24353) (by omega),
    s_val (55296 * t + 24353) (165888 * t + 73060) (by omega),
    s_val (165888 * t + 73060) (82944 * t + 36530) (by omega),
    s_val (82944 * t + 36530) (41472 * t + 18265) (by omega),
    s_val (41472 * t + 18265) (124416 * t + 54796) (by omega),
    s_val (124416 * t + 54796) (62208 * t + 27398) (by omega),
    s_val (62208 * t + 27398) (31104 * t + 13699) (by omega),
    s_val (31104 * t + 13699) (93312 * t + 41098) (by omega),
    s_val (93312 * t + 41098) (46656 * t + 20549) (by omega),
    s_val (46656 * t + 20549) (139968 * t + 61648) (by omega),
    s_val (139968 * t + 61648) (69984 * t + 30824) (by omega),
    s_val (69984 * t + 30824) (34992 * t + 15412) (by omega),
    s_val (34992 * t + 15412) (17496 * t + 7706) (by omega),
    s_val (17496 * t + 7706) (8748 * t + 3853) (by omega)]
  omega

lemma desc_7239 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 7239) < 16384 * t + 7239 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7239) (49152 * t + 21718) (by omega),
    s_val (49152 * t + 21718) (24576 * t + 10859) (by omega),
    s_val (24576 * t + 10859) (73728 * t + 32578) (by omega),
    s_val (73728 * t + 32578) (36864 * t + 16289) (by omega),
    s_val (36864 * t + 16289) (110592 * t + 48868) (by omega),
    s_val (110592 * t + 48868) (55296 * t + 24434) (by omega),
    s_val (55296 * t + 24434) (27648 * t + 12217) (by omega),
    s_val (27648 * t + 12217) (82944 * t + 36652) (by omega),
    s_val (82944 * t + 36652) (41472 * t + 18326) (by omega),
    s_val (41472 * t + 18326) (20736 * t + 9163) (by omega),
    s_val (20736 * t + 9163) (62208 * t + 27490) (by omega),
    s_val (62208 * t + 27490) (31104 * t + 13745) (by omega),
    s_val (31104 * t + 13745) (93312 * t + 41236) (by omega),
    s_val (93312 * t + 41236) (46656 * t + 20618) (by omega),
    s_val (46656 * t + 20618) (23328 * t + 10309) (by omega),
    s_val (23328 * t + 10309) (69984 * t + 30928) (by omega),
    s_val (69984 * t + 30928) (34992 * t + 15464) (by omega),
    s_val (34992 * t + 15464) (17496 * t + 7732) (by omega),
    s_val (17496 * t + 7732) (8748 * t + 3866) (by omega)]
  omega

lemma desc_7495 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 7495) < 16384 * t + 7495 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7495) (49152 * t + 22486) (by omega),
    s_val (49152 * t + 22486) (24576 * t + 11243) (by omega),
    s_val (24576 * t + 11243) (73728 * t + 33730) (by omega),
    s_val (73728 * t + 33730) (36864 * t + 16865) (by omega),
    s_val (36864 * t + 16865) (110592 * t + 50596) (by omega),
    s_val (110592 * t + 50596) (55296 * t + 25298) (by omega),
    s_val (55296 * t + 25298) (27648 * t + 12649) (by omega),
    s_val (27648 * t + 12649) (82944 * t + 37948) (by omega),
    s_val (82944 * t + 37948) (41472 * t + 18974) (by omega),
    s_val (41472 * t + 18974) (20736 * t + 9487) (by omega),
    s_val (20736 * t + 9487) (62208 * t + 28462) (by omega),
    s_val (62208 * t + 28462) (31104 * t + 14231) (by omega),
    s_val (31104 * t + 14231) (93312 * t + 42694) (by omega),
    s_val (93312 * t + 42694) (46656 * t + 21347) (by omega),
    s_val (46656 * t + 21347) (139968 * t + 64042) (by omega),
    s_val (139968 * t + 64042) (69984 * t + 32021) (by omega),
    s_val (69984 * t + 32021) (209952 * t + 96064) (by omega),
    s_val (209952 * t + 96064) (104976 * t + 48032) (by omega),
    s_val (104976 * t + 48032) (52488 * t + 24016) (by omega),
    s_val (52488 * t + 24016) (26244 * t + 12008) (by omega),
    s_val (26244 * t + 12008) (13122 * t + 6004) (by omega)]
  omega

lemma desc_7967 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 7967) < 16384 * t + 7967 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 7967) (49152 * t + 23902) (by omega),
    s_val (49152 * t + 23902) (24576 * t + 11951) (by omega),
    s_val (24576 * t + 11951) (73728 * t + 35854) (by omega),
    s_val (73728 * t + 35854) (36864 * t + 17927) (by omega),
    s_val (36864 * t + 17927) (110592 * t + 53782) (by omega),
    s_val (110592 * t + 53782) (55296 * t + 26891) (by omega),
    s_val (55296 * t + 26891) (165888 * t + 80674) (by omega),
    s_val (165888 * t + 80674) (82944 * t + 40337) (by omega),
    s_val (82944 * t + 40337) (248832 * t + 121012) (by omega),
    s_val (248832 * t + 121012) (124416 * t + 60506) (by omega),
    s_val (124416 * t + 60506) (62208 * t + 30253) (by omega),
    s_val (62208 * t + 30253) (186624 * t + 90760) (by omega),
    s_val (186624 * t + 90760) (93312 * t + 45380) (by omega),
    s_val (93312 * t + 45380) (46656 * t + 22690) (by omega),
    s_val (46656 * t + 22690) (23328 * t + 11345) (by omega),
    s_val (23328 * t + 11345) (69984 * t + 34036) (by omega),
    s_val (69984 * t + 34036) (34992 * t + 17018) (by omega),
    s_val (34992 * t + 17018) (17496 * t + 8509) (by omega),
    s_val (17496 * t + 8509) (52488 * t + 25528) (by omega),
    s_val (52488 * t + 25528) (26244 * t + 12764) (by omega),
    s_val (26244 * t + 12764) (13122 * t + 6382) (by omega)]
  omega

lemma desc_8007 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 8007) < 16384 * t + 8007 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8007) (49152 * t + 24022) (by omega),
    s_val (49152 * t + 24022) (24576 * t + 12011) (by omega),
    s_val (24576 * t + 12011) (73728 * t + 36034) (by omega),
    s_val (73728 * t + 36034) (36864 * t + 18017) (by omega),
    s_val (36864 * t + 18017) (110592 * t + 54052) (by omega),
    s_val (110592 * t + 54052) (55296 * t + 27026) (by omega),
    s_val (55296 * t + 27026) (27648 * t + 13513) (by omega),
    s_val (27648 * t + 13513) (82944 * t + 40540) (by omega),
    s_val (82944 * t + 40540) (41472 * t + 20270) (by omega),
    s_val (41472 * t + 20270) (20736 * t + 10135) (by omega),
    s_val (20736 * t + 10135) (62208 * t + 30406) (by omega),
    s_val (62208 * t + 30406) (31104 * t + 15203) (by omega),
    s_val (31104 * t + 15203) (93312 * t + 45610) (by omega),
    s_val (93312 * t + 45610) (46656 * t + 22805) (by omega),
    s_val (46656 * t + 22805) (139968 * t + 68416) (by omega),
    s_val (139968 * t + 68416) (69984 * t + 34208) (by omega),
    s_val (69984 * t + 34208) (34992 * t + 17104) (by omega),
    s_val (34992 * t + 17104) (17496 * t + 8552) (by omega),
    s_val (17496 * t + 8552) (8748 * t + 4276) (by omega)]
  omega

lemma desc_8495 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 8495) < 16384 * t + 8495 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8495) (49152 * t + 25486) (by omega),
    s_val (49152 * t + 25486) (24576 * t + 12743) (by omega),
    s_val (24576 * t + 12743) (73728 * t + 38230) (by omega),
    s_val (73728 * t + 38230) (36864 * t + 19115) (by omega),
    s_val (36864 * t + 19115) (110592 * t + 57346) (by omega),
    s_val (110592 * t + 57346) (55296 * t + 28673) (by omega),
    s_val (55296 * t + 28673) (165888 * t + 86020) (by omega),
    s_val (165888 * t + 86020) (82944 * t + 43010) (by omega),
    s_val (82944 * t + 43010) (41472 * t + 21505) (by omega),
    s_val (41472 * t + 21505) (124416 * t + 64516) (by omega),
    s_val (124416 * t + 64516) (62208 * t + 32258) (by omega),
    s_val (62208 * t + 32258) (31104 * t + 16129) (by omega),
    s_val (31104 * t + 16129) (93312 * t + 48388) (by omega),
    s_val (93312 * t + 48388) (46656 * t + 24194) (by omega),
    s_val (46656 * t + 24194) (23328 * t + 12097) (by omega),
    s_val (23328 * t + 12097) (69984 * t + 36292) (by omega),
    s_val (69984 * t + 36292) (34992 * t + 18146) (by omega),
    s_val (34992 * t + 18146) (17496 * t + 9073) (by omega),
    s_val (17496 * t + 9073) (52488 * t + 27220) (by omega),
    s_val (52488 * t + 27220) (26244 * t + 13610) (by omega),
    s_val (26244 * t + 13610) (13122 * t + 6805) (by omega)]
  omega

lemma desc_8731 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 8731) < 16384 * t + 8731 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8731) (49152 * t + 26194) (by omega),
    s_val (49152 * t + 26194) (24576 * t + 13097) (by omega),
    s_val (24576 * t + 13097) (73728 * t + 39292) (by omega),
    s_val (73728 * t + 39292) (36864 * t + 19646) (by omega),
    s_val (36864 * t + 19646) (18432 * t + 9823) (by omega),
    s_val (18432 * t + 9823) (55296 * t + 29470) (by omega),
    s_val (55296 * t + 29470) (27648 * t + 14735) (by omega),
    s_val (27648 * t + 14735) (82944 * t + 44206) (by omega),
    s_val (82944 * t + 44206) (41472 * t + 22103) (by omega),
    s_val (41472 * t + 22103) (124416 * t + 66310) (by omega),
    s_val (124416 * t + 66310) (62208 * t + 33155) (by omega),
    s_val (62208 * t + 33155) (186624 * t + 99466) (by omega),
    s_val (186624 * t + 99466) (93312 * t + 49733) (by omega),
    s_val (93312 * t + 49733) (279936 * t + 149200) (by omega),
    s_val (279936 * t + 149200) (139968 * t + 74600) (by omega),
    s_val (139968 * t + 74600) (69984 * t + 37300) (by omega),
    s_val (69984 * t + 37300) (34992 * t + 18650) (by omega),
    s_val (34992 * t + 18650) (17496 * t + 9325) (by omega),
    s_val (17496 * t + 9325) (52488 * t + 27976) (by omega),
    s_val (52488 * t + 27976) (26244 * t + 13988) (by omega),
    s_val (26244 * t + 13988) (13122 * t + 6994) (by omega)]
  omega

lemma desc_8735 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 8735) < 16384 * t + 8735 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8735) (49152 * t + 26206) (by omega),
    s_val (49152 * t + 26206) (24576 * t + 13103) (by omega),
    s_val (24576 * t + 13103) (73728 * t + 39310) (by omega),
    s_val (73728 * t + 39310) (36864 * t + 19655) (by omega),
    s_val (36864 * t + 19655) (110592 * t + 58966) (by omega),
    s_val (110592 * t + 58966) (55296 * t + 29483) (by omega),
    s_val (55296 * t + 29483) (165888 * t + 88450) (by omega),
    s_val (165888 * t + 88450) (82944 * t + 44225) (by omega),
    s_val (82944 * t + 44225) (248832 * t + 132676) (by omega),
    s_val (248832 * t + 132676) (124416 * t + 66338) (by omega),
    s_val (124416 * t + 66338) (62208 * t + 33169) (by omega),
    s_val (62208 * t + 33169) (186624 * t + 99508) (by omega),
    s_val (186624 * t + 99508) (93312 * t + 49754) (by omega),
    s_val (93312 * t + 49754) (46656 * t + 24877) (by omega),
    s_val (46656 * t + 24877) (139968 * t + 74632) (by omega),
    s_val (139968 * t + 74632) (69984 * t + 37316) (by omega),
    s_val (69984 * t + 37316) (34992 * t + 18658) (by omega),
    s_val (34992 * t + 18658) (17496 * t + 9329) (by omega),
    s_val (17496 * t + 9329) (52488 * t + 27988) (by omega),
    s_val (52488 * t + 27988) (26244 * t + 13994) (by omega),
    s_val (26244 * t + 13994) (13122 * t + 6997) (by omega)]
  omega

lemma desc_8991 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 8991) < 16384 * t + 8991 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 8991) (49152 * t + 26974) (by omega),
    s_val (49152 * t + 26974) (24576 * t + 13487) (by omega),
    s_val (24576 * t + 13487) (73728 * t + 40462) (by omega),
    s_val (73728 * t + 40462) (36864 * t + 20231) (by omega),
    s_val (36864 * t + 20231) (110592 * t + 60694) (by omega),
    s_val (110592 * t + 60694) (55296 * t + 30347) (by omega),
    s_val (55296 * t + 30347) (165888 * t + 91042) (by omega),
    s_val (165888 * t + 91042) (82944 * t + 45521) (by omega),
    s_val (82944 * t + 45521) (248832 * t + 136564) (by omega),
    s_val (248832 * t + 136564) (124416 * t + 68282) (by omega),
    s_val (124416 * t + 68282) (62208 * t + 34141) (by omega),
    s_val (62208 * t + 34141) (186624 * t + 102424) (by omega),
    s_val (186624 * t + 102424) (93312 * t + 51212) (by omega),
    s_val (93312 * t + 51212) (46656 * t + 25606) (by omega),
    s_val (46656 * t + 25606) (23328 * t + 12803) (by omega),
    s_val (23328 * t + 12803) (69984 * t + 38410) (by omega),
    s_val (69984 * t + 38410) (34992 * t + 19205) (by omega),
    s_val (34992 * t + 19205) (104976 * t + 57616) (by omega),
    s_val (104976 * t + 57616) (52488 * t + 28808) (by omega),
    s_val (52488 * t + 28808) (26244 * t + 14404) (by omega),
    s_val (26244 * t + 14404) (13122 * t + 7202) (by omega)]
  omega

lemma desc_9263 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 9263) < 16384 * t + 9263 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9263) (49152 * t + 27790) (by omega),
    s_val (49152 * t + 27790) (24576 * t + 13895) (by omega),
    s_val (24576 * t + 13895) (73728 * t + 41686) (by omega),
    s_val (73728 * t + 41686) (36864 * t + 20843) (by omega),
    s_val (36864 * t + 20843) (110592 * t + 62530) (by omega),
    s_val (110592 * t + 62530) (55296 * t + 31265) (by omega),
    s_val (55296 * t + 31265) (165888 * t + 93796) (by omega),
    s_val (165888 * t + 93796) (82944 * t + 46898) (by omega),
    s_val (82944 * t + 46898) (41472 * t + 23449) (by omega),
    s_val (41472 * t + 23449) (124416 * t + 70348) (by omega),
    s_val (124416 * t + 70348) (62208 * t + 35174) (by omega),
    s_val (62208 * t + 35174) (31104 * t + 17587) (by omega),
    s_val (31104 * t + 17587) (93312 * t + 52762) (by omega),
    s_val (93312 * t + 52762) (46656 * t + 26381) (by omega),
    s_val (46656 * t + 26381) (139968 * t + 79144) (by omega),
    s_val (139968 * t + 79144) (69984 * t + 39572) (by omega),
    s_val (69984 * t + 39572) (34992 * t + 19786) (by omega),
    s_val (34992 * t + 19786) (17496 * t + 9893) (by omega),
    s_val (17496 * t + 9893) (52488 * t + 29680) (by omega),
    s_val (52488 * t + 29680) (26244 * t + 14840) (by omega),
    s_val (26244 * t + 14840) (13122 * t + 7420) (by omega)]
  omega

lemma desc_9279 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 9279) < 16384 * t + 9279 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9279) (49152 * t + 27838) (by omega),
    s_val (49152 * t + 27838) (24576 * t + 13919) (by omega),
    s_val (24576 * t + 13919) (73728 * t + 41758) (by omega),
    s_val (73728 * t + 41758) (36864 * t + 20879) (by omega),
    s_val (36864 * t + 20879) (110592 * t + 62638) (by omega),
    s_val (110592 * t + 62638) (55296 * t + 31319) (by omega),
    s_val (55296 * t + 31319) (165888 * t + 93958) (by omega),
    s_val (165888 * t + 93958) (82944 * t + 46979) (by omega),
    s_val (82944 * t + 46979) (248832 * t + 140938) (by omega),
    s_val (248832 * t + 140938) (124416 * t + 70469) (by omega),
    s_val (124416 * t + 70469) (373248 * t + 211408) (by omega),
    s_val (373248 * t + 211408) (186624 * t + 105704) (by omega),
    s_val (186624 * t + 105704) (93312 * t + 52852) (by omega),
    s_val (93312 * t + 52852) (46656 * t + 26426) (by omega),
    s_val (46656 * t + 26426) (23328 * t + 13213) (by omega),
    s_val (23328 * t + 13213) (69984 * t + 39640) (by omega),
    s_val (69984 * t + 39640) (34992 * t + 19820) (by omega),
    s_val (34992 * t + 19820) (17496 * t + 9910) (by omega),
    s_val (17496 * t + 9910) (8748 * t + 4955) (by omega)]
  omega

lemma desc_9519 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 9519) < 16384 * t + 9519 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9519) (49152 * t + 28558) (by omega),
    s_val (49152 * t + 28558) (24576 * t + 14279) (by omega),
    s_val (24576 * t + 14279) (73728 * t + 42838) (by omega),
    s_val (73728 * t + 42838) (36864 * t + 21419) (by omega),
    s_val (36864 * t + 21419) (110592 * t + 64258) (by omega),
    s_val (110592 * t + 64258) (55296 * t + 32129) (by omega),
    s_val (55296 * t + 32129) (165888 * t + 96388) (by omega),
    s_val (165888 * t + 96388) (82944 * t + 48194) (by omega),
    s_val (82944 * t + 48194) (41472 * t + 24097) (by omega),
    s_val (41472 * t + 24097) (124416 * t + 72292) (by omega),
    s_val (124416 * t + 72292) (62208 * t + 36146) (by omega),
    s_val (62208 * t + 36146) (31104 * t + 18073) (by omega),
    s_val (31104 * t + 18073) (93312 * t + 54220) (by omega),
    s_val (93312 * t + 54220) (46656 * t + 27110) (by omega),
    s_val (46656 * t + 27110) (23328 * t + 13555) (by omega),
    s_val (23328 * t + 13555) (69984 * t + 40666) (by omega),
    s_val (69984 * t + 40666) (34992 * t + 20333) (by omega),
    s_val (34992 * t + 20333) (104976 * t + 61000) (by omega),
    s_val (104976 * t + 61000) (52488 * t + 30500) (by omega),
    s_val (52488 * t + 30500) (26244 * t + 15250) (by omega),
    s_val (26244 * t + 15250) (13122 * t + 7625) (by omega)]
  omega

lemma desc_9755 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 9755) < 16384 * t + 9755 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9755) (49152 * t + 29266) (by omega),
    s_val (49152 * t + 29266) (24576 * t + 14633) (by omega),
    s_val (24576 * t + 14633) (73728 * t + 43900) (by omega),
    s_val (73728 * t + 43900) (36864 * t + 21950) (by omega),
    s_val (36864 * t + 21950) (18432 * t + 10975) (by omega),
    s_val (18432 * t + 10975) (55296 * t + 32926) (by omega),
    s_val (55296 * t + 32926) (27648 * t + 16463) (by omega),
    s_val (27648 * t + 16463) (82944 * t + 49390) (by omega),
    s_val (82944 * t + 49390) (41472 * t + 24695) (by omega),
    s_val (41472 * t + 24695) (124416 * t + 74086) (by omega),
    s_val (124416 * t + 74086) (62208 * t + 37043) (by omega),
    s_val (62208 * t + 37043) (186624 * t + 111130) (by omega),
    s_val (186624 * t + 111130) (93312 * t + 55565) (by omega),
    s_val (93312 * t + 55565) (279936 * t + 166696) (by omega),
    s_val (279936 * t + 166696) (139968 * t + 83348) (by omega),
    s_val (139968 * t + 83348) (69984 * t + 41674) (by omega),
    s_val (69984 * t + 41674) (34992 * t + 20837) (by omega),
    s_val (34992 * t + 20837) (104976 * t + 62512) (by omega),
    s_val (104976 * t + 62512) (52488 * t + 31256) (by omega),
    s_val (52488 * t + 31256) (26244 * t + 15628) (by omega),
    s_val (26244 * t + 15628) (13122 * t + 7814) (by omega)]
  omega

lemma desc_9759 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 9759) < 16384 * t + 9759 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 9759) (49152 * t + 29278) (by omega),
    s_val (49152 * t + 29278) (24576 * t + 14639) (by omega),
    s_val (24576 * t + 14639) (73728 * t + 43918) (by omega),
    s_val (73728 * t + 43918) (36864 * t + 21959) (by omega),
    s_val (36864 * t + 21959) (110592 * t + 65878) (by omega),
    s_val (110592 * t + 65878) (55296 * t + 32939) (by omega),
    s_val (55296 * t + 32939) (165888 * t + 98818) (by omega),
    s_val (165888 * t + 98818) (82944 * t + 49409) (by omega),
    s_val (82944 * t + 49409) (248832 * t + 148228) (by omega),
    s_val (248832 * t + 148228) (124416 * t + 74114) (by omega),
    s_val (124416 * t + 74114) (62208 * t + 37057) (by omega),
    s_val (62208 * t + 37057) (186624 * t + 111172) (by omega),
    s_val (186624 * t + 111172) (93312 * t + 55586) (by omega),
    s_val (93312 * t + 55586) (46656 * t + 27793) (by omega),
    s_val (46656 * t + 27793) (139968 * t + 83380) (by omega),
    s_val (139968 * t + 83380) (69984 * t + 41690) (by omega),
    s_val (69984 * t + 41690) (34992 * t + 20845) (by omega),
    s_val (34992 * t + 20845) (104976 * t + 62536) (by omega),
    s_val (104976 * t + 62536) (52488 * t + 31268) (by omega),
    s_val (52488 * t + 31268) (26244 * t + 15634) (by omega),
    s_val (26244 * t + 15634) (13122 * t + 7817) (by omega)]
  omega

lemma desc_10015 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10015) < 16384 * t + 10015 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10015) (49152 * t + 30046) (by omega),
    s_val (49152 * t + 30046) (24576 * t + 15023) (by omega),
    s_val (24576 * t + 15023) (73728 * t + 45070) (by omega),
    s_val (73728 * t + 45070) (36864 * t + 22535) (by omega),
    s_val (36864 * t + 22535) (110592 * t + 67606) (by omega),
    s_val (110592 * t + 67606) (55296 * t + 33803) (by omega),
    s_val (55296 * t + 33803) (165888 * t + 101410) (by omega),
    s_val (165888 * t + 101410) (82944 * t + 50705) (by omega),
    s_val (82944 * t + 50705) (248832 * t + 152116) (by omega),
    s_val (248832 * t + 152116) (124416 * t + 76058) (by omega),
    s_val (124416 * t + 76058) (62208 * t + 38029) (by omega),
    s_val (62208 * t + 38029) (186624 * t + 114088) (by omega),
    s_val (186624 * t + 114088) (93312 * t + 57044) (by omega),
    s_val (93312 * t + 57044) (46656 * t + 28522) (by omega),
    s_val (46656 * t + 28522) (23328 * t + 14261) (by omega),
    s_val (23328 * t + 14261) (69984 * t + 42784) (by omega),
    s_val (69984 * t + 42784) (34992 * t + 21392) (by omega),
    s_val (34992 * t + 21392) (17496 * t + 10696) (by omega),
    s_val (17496 * t + 10696) (8748 * t + 5348) (by omega)]
  omega

lemma desc_10047 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10047) < 16384 * t + 10047 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10047) (49152 * t + 30142) (by omega),
    s_val (49152 * t + 30142) (24576 * t + 15071) (by omega),
    s_val (24576 * t + 15071) (73728 * t + 45214) (by omega),
    s_val (73728 * t + 45214) (36864 * t + 22607) (by omega),
    s_val (36864 * t + 22607) (110592 * t + 67822) (by omega),
    s_val (110592 * t + 67822) (55296 * t + 33911) (by omega),
    s_val (55296 * t + 33911) (165888 * t + 101734) (by omega),
    s_val (165888 * t + 101734) (82944 * t + 50867) (by omega),
    s_val (82944 * t + 50867) (248832 * t + 152602) (by omega),
    s_val (248832 * t + 152602) (124416 * t + 76301) (by omega),
    s_val (124416 * t + 76301) (373248 * t + 228904) (by omega),
    s_val (373248 * t + 228904) (186624 * t + 114452) (by omega),
    s_val (186624 * t + 114452) (93312 * t + 57226) (by omega),
    s_val (93312 * t + 57226) (46656 * t + 28613) (by omega),
    s_val (46656 * t + 28613) (139968 * t + 85840) (by omega),
    s_val (139968 * t + 85840) (69984 * t + 42920) (by omega),
    s_val (69984 * t + 42920) (34992 * t + 21460) (by omega),
    s_val (34992 * t + 21460) (17496 * t + 10730) (by omega),
    s_val (17496 * t + 10730) (8748 * t + 5365) (by omega)]
  omega

lemma desc_10267 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10267) < 16384 * t + 10267 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10267) (49152 * t + 30802) (by omega),
    s_val (49152 * t + 30802) (24576 * t + 15401) (by omega),
    s_val (24576 * t + 15401) (73728 * t + 46204) (by omega),
    s_val (73728 * t + 46204) (36864 * t + 23102) (by omega),
    s_val (36864 * t + 23102) (18432 * t + 11551) (by omega),
    s_val (18432 * t + 11551) (55296 * t + 34654) (by omega),
    s_val (55296 * t + 34654) (27648 * t + 17327) (by omega),
    s_val (27648 * t + 17327) (82944 * t + 51982) (by omega),
    s_val (82944 * t + 51982) (41472 * t + 25991) (by omega),
    s_val (41472 * t + 25991) (124416 * t + 77974) (by omega),
    s_val (124416 * t + 77974) (62208 * t + 38987) (by omega),
    s_val (62208 * t + 38987) (186624 * t + 116962) (by omega),
    s_val (186624 * t + 116962) (93312 * t + 58481) (by omega),
    s_val (93312 * t + 58481) (279936 * t + 175444) (by omega),
    s_val (279936 * t + 175444) (139968 * t + 87722) (by omega),
    s_val (139968 * t + 87722) (69984 * t + 43861) (by omega),
    s_val (69984 * t + 43861) (209952 * t + 131584) (by omega),
    s_val (209952 * t + 131584) (104976 * t + 65792) (by omega),
    s_val (104976 * t + 65792) (52488 * t + 32896) (by omega),
    s_val (52488 * t + 32896) (26244 * t + 16448) (by omega),
    s_val (26244 * t + 16448) (13122 * t + 8224) (by omega)]
  omega

lemma desc_10271 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10271) < 16384 * t + 10271 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10271) (49152 * t + 30814) (by omega),
    s_val (49152 * t + 30814) (24576 * t + 15407) (by omega),
    s_val (24576 * t + 15407) (73728 * t + 46222) (by omega),
    s_val (73728 * t + 46222) (36864 * t + 23111) (by omega),
    s_val (36864 * t + 23111) (110592 * t + 69334) (by omega),
    s_val (110592 * t + 69334) (55296 * t + 34667) (by omega),
    s_val (55296 * t + 34667) (165888 * t + 104002) (by omega),
    s_val (165888 * t + 104002) (82944 * t + 52001) (by omega),
    s_val (82944 * t + 52001) (248832 * t + 156004) (by omega),
    s_val (248832 * t + 156004) (124416 * t + 78002) (by omega),
    s_val (124416 * t + 78002) (62208 * t + 39001) (by omega),
    s_val (62208 * t + 39001) (186624 * t + 117004) (by omega),
    s_val (186624 * t + 117004) (93312 * t + 58502) (by omega),
    s_val (93312 * t + 58502) (46656 * t + 29251) (by omega),
    s_val (46656 * t + 29251) (139968 * t + 87754) (by omega),
    s_val (139968 * t + 87754) (69984 * t + 43877) (by omega),
    s_val (69984 * t + 43877) (209952 * t + 131632) (by omega),
    s_val (209952 * t + 131632) (104976 * t + 65816) (by omega),
    s_val (104976 * t + 65816) (52488 * t + 32908) (by omega),
    s_val (52488 * t + 32908) (26244 * t + 16454) (by omega),
    s_val (26244 * t + 16454) (13122 * t + 8227) (by omega)]
  omega

lemma desc_10287 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10287) < 16384 * t + 10287 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10287) (49152 * t + 30862) (by omega),
    s_val (49152 * t + 30862) (24576 * t + 15431) (by omega),
    s_val (24576 * t + 15431) (73728 * t + 46294) (by omega),
    s_val (73728 * t + 46294) (36864 * t + 23147) (by omega),
    s_val (36864 * t + 23147) (110592 * t + 69442) (by omega),
    s_val (110592 * t + 69442) (55296 * t + 34721) (by omega),
    s_val (55296 * t + 34721) (165888 * t + 104164) (by omega),
    s_val (165888 * t + 104164) (82944 * t + 52082) (by omega),
    s_val (82944 * t + 52082) (41472 * t + 26041) (by omega),
    s_val (41472 * t + 26041) (124416 * t + 78124) (by omega),
    s_val (124416 * t + 78124) (62208 * t + 39062) (by omega),
    s_val (62208 * t + 39062) (31104 * t + 19531) (by omega),
    s_val (31104 * t + 19531) (93312 * t + 58594) (by omega),
    s_val (93312 * t + 58594) (46656 * t + 29297) (by omega),
    s_val (46656 * t + 29297) (139968 * t + 87892) (by omega),
    s_val (139968 * t + 87892) (69984 * t + 43946) (by omega),
    s_val (69984 * t + 43946) (34992 * t + 21973) (by omega),
    s_val (34992 * t + 21973) (104976 * t + 65920) (by omega),
    s_val (104976 * t + 65920) (52488 * t + 32960) (by omega),
    s_val (52488 * t + 32960) (26244 * t + 16480) (by omega),
    s_val (26244 * t + 16480) (13122 * t + 8240) (by omega)]
  omega

lemma desc_10523 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10523) < 16384 * t + 10523 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10523) (49152 * t + 31570) (by omega),
    s_val (49152 * t + 31570) (24576 * t + 15785) (by omega),
    s_val (24576 * t + 15785) (73728 * t + 47356) (by omega),
    s_val (73728 * t + 47356) (36864 * t + 23678) (by omega),
    s_val (36864 * t + 23678) (18432 * t + 11839) (by omega),
    s_val (18432 * t + 11839) (55296 * t + 35518) (by omega),
    s_val (55296 * t + 35518) (27648 * t + 17759) (by omega),
    s_val (27648 * t + 17759) (82944 * t + 53278) (by omega),
    s_val (82944 * t + 53278) (41472 * t + 26639) (by omega),
    s_val (41472 * t + 26639) (124416 * t + 79918) (by omega),
    s_val (124416 * t + 79918) (62208 * t + 39959) (by omega),
    s_val (62208 * t + 39959) (186624 * t + 119878) (by omega),
    s_val (186624 * t + 119878) (93312 * t + 59939) (by omega),
    s_val (93312 * t + 59939) (279936 * t + 179818) (by omega),
    s_val (279936 * t + 179818) (139968 * t + 89909) (by omega),
    s_val (139968 * t + 89909) (419904 * t + 269728) (by omega),
    s_val (419904 * t + 269728) (209952 * t + 134864) (by omega),
    s_val (209952 * t + 134864) (104976 * t + 67432) (by omega),
    s_val (104976 * t + 67432) (52488 * t + 33716) (by omega),
    s_val (52488 * t + 33716) (26244 * t + 16858) (by omega),
    s_val (26244 * t + 16858) (13122 * t + 8429) (by omega)]
  omega

lemma desc_10543 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10543) < 16384 * t + 10543 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10543) (49152 * t + 31630) (by omega),
    s_val (49152 * t + 31630) (24576 * t + 15815) (by omega),
    s_val (24576 * t + 15815) (73728 * t + 47446) (by omega),
    s_val (73728 * t + 47446) (36864 * t + 23723) (by omega),
    s_val (36864 * t + 23723) (110592 * t + 71170) (by omega),
    s_val (110592 * t + 71170) (55296 * t + 35585) (by omega),
    s_val (55296 * t + 35585) (165888 * t + 106756) (by omega),
    s_val (165888 * t + 106756) (82944 * t + 53378) (by omega),
    s_val (82944 * t + 53378) (41472 * t + 26689) (by omega),
    s_val (41472 * t + 26689) (124416 * t + 80068) (by omega),
    s_val (124416 * t + 80068) (62208 * t + 40034) (by omega),
    s_val (62208 * t + 40034) (31104 * t + 20017) (by omega),
    s_val (31104 * t + 20017) (93312 * t + 60052) (by omega),
    s_val (93312 * t + 60052) (46656 * t + 30026) (by omega),
    s_val (46656 * t + 30026) (23328 * t + 15013) (by omega),
    s_val (23328 * t + 15013) (69984 * t + 45040) (by omega),
    s_val (69984 * t + 45040) (34992 * t + 22520) (by omega),
    s_val (34992 * t + 22520) (17496 * t + 11260) (by omega),
    s_val (17496 * t + 11260) (8748 * t + 5630) (by omega)]
  omega

lemma desc_10779 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10779) < 16384 * t + 10779 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10779) (49152 * t + 32338) (by omega),
    s_val (49152 * t + 32338) (24576 * t + 16169) (by omega),
    s_val (24576 * t + 16169) (73728 * t + 48508) (by omega),
    s_val (73728 * t + 48508) (36864 * t + 24254) (by omega),
    s_val (36864 * t + 24254) (18432 * t + 12127) (by omega),
    s_val (18432 * t + 12127) (55296 * t + 36382) (by omega),
    s_val (55296 * t + 36382) (27648 * t + 18191) (by omega),
    s_val (27648 * t + 18191) (82944 * t + 54574) (by omega),
    s_val (82944 * t + 54574) (41472 * t + 27287) (by omega),
    s_val (41472 * t + 27287) (124416 * t + 81862) (by omega),
    s_val (124416 * t + 81862) (62208 * t + 40931) (by omega),
    s_val (62208 * t + 40931) (186624 * t + 122794) (by omega),
    s_val (186624 * t + 122794) (93312 * t + 61397) (by omega),
    s_val (93312 * t + 61397) (279936 * t + 184192) (by omega),
    s_val (279936 * t + 184192) (139968 * t + 92096) (by omega),
    s_val (139968 * t + 92096) (69984 * t + 46048) (by omega),
    s_val (69984 * t + 46048) (34992 * t + 23024) (by omega),
    s_val (34992 * t + 23024) (17496 * t + 11512) (by omega),
    s_val (17496 * t + 11512) (8748 * t + 5756) (by omega)]
  omega

lemma desc_10783 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10783) < 16384 * t + 10783 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10783) (49152 * t + 32350) (by omega),
    s_val (49152 * t + 32350) (24576 * t + 16175) (by omega),
    s_val (24576 * t + 16175) (73728 * t + 48526) (by omega),
    s_val (73728 * t + 48526) (36864 * t + 24263) (by omega),
    s_val (36864 * t + 24263) (110592 * t + 72790) (by omega),
    s_val (110592 * t + 72790) (55296 * t + 36395) (by omega),
    s_val (55296 * t + 36395) (165888 * t + 109186) (by omega),
    s_val (165888 * t + 109186) (82944 * t + 54593) (by omega),
    s_val (82944 * t + 54593) (248832 * t + 163780) (by omega),
    s_val (248832 * t + 163780) (124416 * t + 81890) (by omega),
    s_val (124416 * t + 81890) (62208 * t + 40945) (by omega),
    s_val (62208 * t + 40945) (186624 * t + 122836) (by omega),
    s_val (186624 * t + 122836) (93312 * t + 61418) (by omega),
    s_val (93312 * t + 61418) (46656 * t + 30709) (by omega),
    s_val (46656 * t + 30709) (139968 * t + 92128) (by omega),
    s_val (139968 * t + 92128) (69984 * t + 46064) (by omega),
    s_val (69984 * t + 46064) (34992 * t + 23032) (by omega),
    s_val (34992 * t + 23032) (17496 * t + 11516) (by omega),
    s_val (17496 * t + 11516) (8748 * t + 5758) (by omega)]
  omega

lemma desc_10799 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 10799) < 16384 * t + 10799 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 10799) (49152 * t + 32398) (by omega),
    s_val (49152 * t + 32398) (24576 * t + 16199) (by omega),
    s_val (24576 * t + 16199) (73728 * t + 48598) (by omega),
    s_val (73728 * t + 48598) (36864 * t + 24299) (by omega),
    s_val (36864 * t + 24299) (110592 * t + 72898) (by omega),
    s_val (110592 * t + 72898) (55296 * t + 36449) (by omega),
    s_val (55296 * t + 36449) (165888 * t + 109348) (by omega),
    s_val (165888 * t + 109348) (82944 * t + 54674) (by omega),
    s_val (82944 * t + 54674) (41472 * t + 27337) (by omega),
    s_val (41472 * t + 27337) (124416 * t + 82012) (by omega),
    s_val (124416 * t + 82012) (62208 * t + 41006) (by omega),
    s_val (62208 * t + 41006) (31104 * t + 20503) (by omega),
    s_val (31104 * t + 20503) (93312 * t + 61510) (by omega),
    s_val (93312 * t + 61510) (46656 * t + 30755) (by omega),
    s_val (46656 * t + 30755) (139968 * t + 92266) (by omega),
    s_val (139968 * t + 92266) (69984 * t + 46133) (by omega),
    s_val (69984 * t + 46133) (209952 * t + 138400) (by omega),
    s_val (209952 * t + 138400) (104976 * t + 69200) (by omega),
    s_val (104976 * t + 69200) (52488 * t + 34600) (by omega),
    s_val (52488 * t + 34600) (26244 * t + 17300) (by omega),
    s_val (26244 * t + 17300) (13122 * t + 8650) (by omega)]
  omega

lemma desc_11311 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 11311) < 16384 * t + 11311 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11311) (49152 * t + 33934) (by omega),
    s_val (49152 * t + 33934) (24576 * t + 16967) (by omega),
    s_val (24576 * t + 16967) (73728 * t + 50902) (by omega),
    s_val (73728 * t + 50902) (36864 * t + 25451) (by omega),
    s_val (36864 * t + 25451) (110592 * t + 76354) (by omega),
    s_val (110592 * t + 76354) (55296 * t + 38177) (by omega),
    s_val (55296 * t + 38177) (165888 * t + 114532) (by omega),
    s_val (165888 * t + 114532) (82944 * t + 57266) (by omega),
    s_val (82944 * t + 57266) (41472 * t + 28633) (by omega),
    s_val (41472 * t + 28633) (124416 * t + 85900) (by omega),
    s_val (124416 * t + 85900) (62208 * t + 42950) (by omega),
    s_val (62208 * t + 42950) (31104 * t + 21475) (by omega),
    s_val (31104 * t + 21475) (93312 * t + 64426) (by omega),
    s_val (93312 * t + 64426) (46656 * t + 32213) (by omega),
    s_val (46656 * t + 32213) (139968 * t + 96640) (by omega),
    s_val (139968 * t + 96640) (69984 * t + 48320) (by omega),
    s_val (69984 * t + 48320) (34992 * t + 24160) (by omega),
    s_val (34992 * t + 24160) (17496 * t + 12080) (by omega),
    s_val (17496 * t + 12080) (8748 * t + 6040) (by omega)]
  omega

lemma desc_11327 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 11327) < 16384 * t + 11327 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11327) (49152 * t + 33982) (by omega),
    s_val (49152 * t + 33982) (24576 * t + 16991) (by omega),
    s_val (24576 * t + 16991) (73728 * t + 50974) (by omega),
    s_val (73728 * t + 50974) (36864 * t + 25487) (by omega),
    s_val (36864 * t + 25487) (110592 * t + 76462) (by omega),
    s_val (110592 * t + 76462) (55296 * t + 38231) (by omega),
    s_val (55296 * t + 38231) (165888 * t + 114694) (by omega),
    s_val (165888 * t + 114694) (82944 * t + 57347) (by omega),
    s_val (82944 * t + 57347) (248832 * t + 172042) (by omega),
    s_val (248832 * t + 172042) (124416 * t + 86021) (by omega),
    s_val (124416 * t + 86021) (373248 * t + 258064) (by omega),
    s_val (373248 * t + 258064) (186624 * t + 129032) (by omega),
    s_val (186624 * t + 129032) (93312 * t + 64516) (by omega),
    s_val (93312 * t + 64516) (46656 * t + 32258) (by omega),
    s_val (46656 * t + 32258) (23328 * t + 16129) (by omega),
    s_val (23328 * t + 16129) (69984 * t + 48388) (by omega),
    s_val (69984 * t + 48388) (34992 * t + 24194) (by omega),
    s_val (34992 * t + 24194) (17496 * t + 12097) (by omega),
    s_val (17496 * t + 12097) (52488 * t + 36292) (by omega),
    s_val (52488 * t + 36292) (26244 * t + 18146) (by omega),
    s_val (26244 * t + 18146) (13122 * t + 9073) (by omega)]
  omega

lemma desc_11335 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 11335) < 16384 * t + 11335 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 11335) (49152 * t + 34006) (by omega),
    s_val (49152 * t + 34006) (24576 * t + 17003) (by omega),
    s_val (24576 * t + 17003) (73728 * t + 51010) (by omega),
    s_val (73728 * t + 51010) (36864 * t + 25505) (by omega),
    s_val (36864 * t + 25505) (110592 * t + 76516) (by omega),
    s_val (110592 * t + 76516) (55296 * t + 38258) (by omega),
    s_val (55296 * t + 38258) (27648 * t + 19129) (by omega),
    s_val (27648 * t + 19129) (82944 * t + 57388) (by omega),
    s_val (82944 * t + 57388) (41472 * t + 28694) (by omega),
    s_val (41472 * t + 28694) (20736 * t + 14347) (by omega),
    s_val (20736 * t + 14347) (62208 * t + 43042) (by omega),
    s_val (62208 * t + 43042) (31104 * t + 21521) (by omega),
    s_val (31104 * t + 21521) (93312 * t + 64564) (by omega),
    s_val (93312 * t + 64564) (46656 * t + 32282) (by omega),
    s_val (46656 * t + 32282) (23328 * t + 16141) (by omega),
    s_val (23328 * t + 16141) (69984 * t + 48424) (by omega),
    s_val (69984 * t + 48424) (34992 * t + 24212) (by omega),
    s_val (34992 * t + 24212) (17496 * t + 12106) (by omega),
    s_val (17496 * t + 12106) (8748 * t + 6053) (by omega)]
  omega

lemma desc_12095 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 12095) < 16384 * t + 12095 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12095) (49152 * t + 36286) (by omega),
    s_val (49152 * t + 36286) (24576 * t + 18143) (by omega),
    s_val (24576 * t + 18143) (73728 * t + 54430) (by omega),
    s_val (73728 * t + 54430) (36864 * t + 27215) (by omega),
    s_val (36864 * t + 27215) (110592 * t + 81646) (by omega),
    s_val (110592 * t + 81646) (55296 * t + 40823) (by omega),
    s_val (55296 * t + 40823) (165888 * t + 122470) (by omega),
    s_val (165888 * t + 122470) (82944 * t + 61235) (by omega),
    s_val (82944 * t + 61235) (248832 * t + 183706) (by omega),
    s_val (248832 * t + 183706) (124416 * t + 91853) (by omega),
    s_val (124416 * t + 91853) (373248 * t + 275560) (by omega),
    s_val (373248 * t + 275560) (186624 * t + 137780) (by omega),
    s_val (186624 * t + 137780) (93312 * t + 68890) (by omega),
    s_val (93312 * t + 68890) (46656 * t + 34445) (by omega),
    s_val (46656 * t + 34445) (139968 * t + 103336) (by omega),
    s_val (139968 * t + 103336) (69984 * t + 51668) (by omega),
    s_val (69984 * t + 51668) (34992 * t + 25834) (by omega),
    s_val (34992 * t + 25834) (17496 * t + 12917) (by omega),
    s_val (17496 * t + 12917) (52488 * t + 38752) (by omega),
    s_val (52488 * t + 38752) (26244 * t + 19376) (by omega),
    s_val (26244 * t + 19376) (13122 * t + 9688) (by omega)]
  omega

lemma desc_12103 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 12103) < 16384 * t + 12103 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12103) (49152 * t + 36310) (by omega),
    s_val (49152 * t + 36310) (24576 * t + 18155) (by omega),
    s_val (24576 * t + 18155) (73728 * t + 54466) (by omega),
    s_val (73728 * t + 54466) (36864 * t + 27233) (by omega),
    s_val (36864 * t + 27233) (110592 * t + 81700) (by omega),
    s_val (110592 * t + 81700) (55296 * t + 40850) (by omega),
    s_val (55296 * t + 40850) (27648 * t + 20425) (by omega),
    s_val (27648 * t + 20425) (82944 * t + 61276) (by omega),
    s_val (82944 * t + 61276) (41472 * t + 30638) (by omega),
    s_val (41472 * t + 30638) (20736 * t + 15319) (by omega),
    s_val (20736 * t + 15319) (62208 * t + 45958) (by omega),
    s_val (62208 * t + 45958) (31104 * t + 22979) (by omega),
    s_val (31104 * t + 22979) (93312 * t + 68938) (by omega),
    s_val (93312 * t + 68938) (46656 * t + 34469) (by omega),
    s_val (46656 * t + 34469) (139968 * t + 103408) (by omega),
    s_val (139968 * t + 103408) (69984 * t + 51704) (by omega),
    s_val (69984 * t + 51704) (34992 * t + 25852) (by omega),
    s_val (34992 * t + 25852) (17496 * t + 12926) (by omega),
    s_val (17496 * t + 12926) (8748 * t + 6463) (by omega)]
  omega

lemma desc_12351 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 12351) < 16384 * t + 12351 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 12351) (49152 * t + 37054) (by omega),
    s_val (49152 * t + 37054) (24576 * t + 18527) (by omega),
    s_val (24576 * t + 18527) (73728 * t + 55582) (by omega),
    s_val (73728 * t + 55582) (36864 * t + 27791) (by omega),
    s_val (36864 * t + 27791) (110592 * t + 83374) (by omega),
    s_val (110592 * t + 83374) (55296 * t + 41687) (by omega),
    s_val (55296 * t + 41687) (165888 * t + 125062) (by omega),
    s_val (165888 * t + 125062) (82944 * t + 62531) (by omega),
    s_val (82944 * t + 62531) (248832 * t + 187594) (by omega),
    s_val (248832 * t + 187594) (124416 * t + 93797) (by omega),
    s_val (124416 * t + 93797) (373248 * t + 281392) (by omega),
    s_val (373248 * t + 281392) (186624 * t + 140696) (by omega),
    s_val (186624 * t + 140696) (93312 * t + 70348) (by omega),
    s_val (93312 * t + 70348) (46656 * t + 35174) (by omega),
    s_val (46656 * t + 35174) (23328 * t + 17587) (by omega),
    s_val (23328 * t + 17587) (69984 * t + 52762) (by omega),
    s_val (69984 * t + 52762) (34992 * t + 26381) (by omega),
    s_val (34992 * t + 26381) (104976 * t + 79144) (by omega),
    s_val (104976 * t + 79144) (52488 * t + 39572) (by omega),
    s_val (52488 * t + 39572) (26244 * t + 19786) (by omega),
    s_val (26244 * t + 19786) (13122 * t + 9893) (by omega)]
  omega

lemma desc_13119 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 13119) < 16384 * t + 13119 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13119) (49152 * t + 39358) (by omega),
    s_val (49152 * t + 39358) (24576 * t + 19679) (by omega),
    s_val (24576 * t + 19679) (73728 * t + 59038) (by omega),
    s_val (73728 * t + 59038) (36864 * t + 29519) (by omega),
    s_val (36864 * t + 29519) (110592 * t + 88558) (by omega),
    s_val (110592 * t + 88558) (55296 * t + 44279) (by omega),
    s_val (55296 * t + 44279) (165888 * t + 132838) (by omega),
    s_val (165888 * t + 132838) (82944 * t + 66419) (by omega),
    s_val (82944 * t + 66419) (248832 * t + 199258) (by omega),
    s_val (248832 * t + 199258) (124416 * t + 99629) (by omega),
    s_val (124416 * t + 99629) (373248 * t + 298888) (by omega),
    s_val (373248 * t + 298888) (186624 * t + 149444) (by omega),
    s_val (186624 * t + 149444) (93312 * t + 74722) (by omega),
    s_val (93312 * t + 74722) (46656 * t + 37361) (by omega),
    s_val (46656 * t + 37361) (139968 * t + 112084) (by omega),
    s_val (139968 * t + 112084) (69984 * t + 56042) (by omega),
    s_val (69984 * t + 56042) (34992 * t + 28021) (by omega),
    s_val (34992 * t + 28021) (104976 * t + 84064) (by omega),
    s_val (104976 * t + 84064) (52488 * t + 42032) (by omega),
    s_val (52488 * t + 42032) (26244 * t + 21016) (by omega),
    s_val (26244 * t + 21016) (13122 * t + 10508) (by omega)]
  omega

lemma desc_13375 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 13375) < 16384 * t + 13375 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13375) (49152 * t + 40126) (by omega),
    s_val (49152 * t + 40126) (24576 * t + 20063) (by omega),
    s_val (24576 * t + 20063) (73728 * t + 60190) (by omega),
    s_val (73728 * t + 60190) (36864 * t + 30095) (by omega),
    s_val (36864 * t + 30095) (110592 * t + 90286) (by omega),
    s_val (110592 * t + 90286) (55296 * t + 45143) (by omega),
    s_val (55296 * t + 45143) (165888 * t + 135430) (by omega),
    s_val (165888 * t + 135430) (82944 * t + 67715) (by omega),
    s_val (82944 * t + 67715) (248832 * t + 203146) (by omega),
    s_val (248832 * t + 203146) (124416 * t + 101573) (by omega),
    s_val (124416 * t + 101573) (373248 * t + 304720) (by omega),
    s_val (373248 * t + 304720) (186624 * t + 152360) (by omega),
    s_val (186624 * t + 152360) (93312 * t + 76180) (by omega),
    s_val (93312 * t + 76180) (46656 * t + 38090) (by omega),
    s_val (46656 * t + 38090) (23328 * t + 19045) (by omega),
    s_val (23328 * t + 19045) (69984 * t + 57136) (by omega),
    s_val (69984 * t + 57136) (34992 * t + 28568) (by omega),
    s_val (34992 * t + 28568) (17496 * t + 14284) (by omega),
    s_val (17496 * t + 14284) (8748 * t + 7142) (by omega)]
  omega

lemma desc_13383 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 13383) < 16384 * t + 13383 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13383) (49152 * t + 40150) (by omega),
    s_val (49152 * t + 40150) (24576 * t + 20075) (by omega),
    s_val (24576 * t + 20075) (73728 * t + 60226) (by omega),
    s_val (73728 * t + 60226) (36864 * t + 30113) (by omega),
    s_val (36864 * t + 30113) (110592 * t + 90340) (by omega),
    s_val (110592 * t + 90340) (55296 * t + 45170) (by omega),
    s_val (55296 * t + 45170) (27648 * t + 22585) (by omega),
    s_val (27648 * t + 22585) (82944 * t + 67756) (by omega),
    s_val (82944 * t + 67756) (41472 * t + 33878) (by omega),
    s_val (41472 * t + 33878) (20736 * t + 16939) (by omega),
    s_val (20736 * t + 16939) (62208 * t + 50818) (by omega),
    s_val (62208 * t + 50818) (31104 * t + 25409) (by omega),
    s_val (31104 * t + 25409) (93312 * t + 76228) (by omega),
    s_val (93312 * t + 76228) (46656 * t + 38114) (by omega),
    s_val (46656 * t + 38114) (23328 * t + 19057) (by omega),
    s_val (23328 * t + 19057) (69984 * t + 57172) (by omega),
    s_val (69984 * t + 57172) (34992 * t + 28586) (by omega),
    s_val (34992 * t + 28586) (17496 * t + 14293) (by omega),
    s_val (17496 * t + 14293) (52488 * t + 42880) (by omega),
    s_val (52488 * t + 42880) (26244 * t + 21440) (by omega),
    s_val (26244 * t + 21440) (13122 * t + 10720) (by omega)]
  omega

lemma desc_13631 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 13631) < 16384 * t + 13631 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 13631) (49152 * t + 40894) (by omega),
    s_val (49152 * t + 40894) (24576 * t + 20447) (by omega),
    s_val (24576 * t + 20447) (73728 * t + 61342) (by omega),
    s_val (73728 * t + 61342) (36864 * t + 30671) (by omega),
    s_val (36864 * t + 30671) (110592 * t + 92014) (by omega),
    s_val (110592 * t + 92014) (55296 * t + 46007) (by omega),
    s_val (55296 * t + 46007) (165888 * t + 138022) (by omega),
    s_val (165888 * t + 138022) (82944 * t + 69011) (by omega),
    s_val (82944 * t + 69011) (248832 * t + 207034) (by omega),
    s_val (248832 * t + 207034) (124416 * t + 103517) (by omega),
    s_val (124416 * t + 103517) (373248 * t + 310552) (by omega),
    s_val (373248 * t + 310552) (186624 * t + 155276) (by omega),
    s_val (186624 * t + 155276) (93312 * t + 77638) (by omega),
    s_val (93312 * t + 77638) (46656 * t + 38819) (by omega),
    s_val (46656 * t + 38819) (139968 * t + 116458) (by omega),
    s_val (139968 * t + 116458) (69984 * t + 58229) (by omega),
    s_val (69984 * t + 58229) (209952 * t + 174688) (by omega),
    s_val (209952 * t + 174688) (104976 * t + 87344) (by omega),
    s_val (104976 * t + 87344) (52488 * t + 43672) (by omega),
    s_val (52488 * t + 43672) (26244 * t + 21836) (by omega),
    s_val (26244 * t + 21836) (13122 * t + 10918) (by omega)]
  omega

lemma desc_14111 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14111) < 16384 * t + 14111 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14111) (49152 * t + 42334) (by omega),
    s_val (49152 * t + 42334) (24576 * t + 21167) (by omega),
    s_val (24576 * t + 21167) (73728 * t + 63502) (by omega),
    s_val (73728 * t + 63502) (36864 * t + 31751) (by omega),
    s_val (36864 * t + 31751) (110592 * t + 95254) (by omega),
    s_val (110592 * t + 95254) (55296 * t + 47627) (by omega),
    s_val (55296 * t + 47627) (165888 * t + 142882) (by omega),
    s_val (165888 * t + 142882) (82944 * t + 71441) (by omega),
    s_val (82944 * t + 71441) (248832 * t + 214324) (by omega),
    s_val (248832 * t + 214324) (124416 * t + 107162) (by omega),
    s_val (124416 * t + 107162) (62208 * t + 53581) (by omega),
    s_val (62208 * t + 53581) (186624 * t + 160744) (by omega),
    s_val (186624 * t + 160744) (93312 * t + 80372) (by omega),
    s_val (93312 * t + 80372) (46656 * t + 40186) (by omega),
    s_val (46656 * t + 40186) (23328 * t + 20093) (by omega),
    s_val (23328 * t + 20093) (69984 * t + 60280) (by omega),
    s_val (69984 * t + 60280) (34992 * t + 30140) (by omega),
    s_val (34992 * t + 30140) (17496 * t + 15070) (by omega),
    s_val (17496 * t + 15070) (8748 * t + 7535) (by omega)]
  omega

lemma desc_14143 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14143) < 16384 * t + 14143 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14143) (49152 * t + 42430) (by omega),
    s_val (49152 * t + 42430) (24576 * t + 21215) (by omega),
    s_val (24576 * t + 21215) (73728 * t + 63646) (by omega),
    s_val (73728 * t + 63646) (36864 * t + 31823) (by omega),
    s_val (36864 * t + 31823) (110592 * t + 95470) (by omega),
    s_val (110592 * t + 95470) (55296 * t + 47735) (by omega),
    s_val (55296 * t + 47735) (165888 * t + 143206) (by omega),
    s_val (165888 * t + 143206) (82944 * t + 71603) (by omega),
    s_val (82944 * t + 71603) (248832 * t + 214810) (by omega),
    s_val (248832 * t + 214810) (124416 * t + 107405) (by omega),
    s_val (124416 * t + 107405) (373248 * t + 322216) (by omega),
    s_val (373248 * t + 322216) (186624 * t + 161108) (by omega),
    s_val (186624 * t + 161108) (93312 * t + 80554) (by omega),
    s_val (93312 * t + 80554) (46656 * t + 40277) (by omega),
    s_val (46656 * t + 40277) (139968 * t + 120832) (by omega),
    s_val (139968 * t + 120832) (69984 * t + 60416) (by omega),
    s_val (69984 * t + 60416) (34992 * t + 30208) (by omega),
    s_val (34992 * t + 30208) (17496 * t + 15104) (by omega),
    s_val (17496 * t + 15104) (8748 * t + 7552) (by omega)]
  omega

lemma desc_14151 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14151) < 16384 * t + 14151 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14151) (49152 * t + 42454) (by omega),
    s_val (49152 * t + 42454) (24576 * t + 21227) (by omega),
    s_val (24576 * t + 21227) (73728 * t + 63682) (by omega),
    s_val (73728 * t + 63682) (36864 * t + 31841) (by omega),
    s_val (36864 * t + 31841) (110592 * t + 95524) (by omega),
    s_val (110592 * t + 95524) (55296 * t + 47762) (by omega),
    s_val (55296 * t + 47762) (27648 * t + 23881) (by omega),
    s_val (27648 * t + 23881) (82944 * t + 71644) (by omega),
    s_val (82944 * t + 71644) (41472 * t + 35822) (by omega),
    s_val (41472 * t + 35822) (20736 * t + 17911) (by omega),
    s_val (20736 * t + 17911) (62208 * t + 53734) (by omega),
    s_val (62208 * t + 53734) (31104 * t + 26867) (by omega),
    s_val (31104 * t + 26867) (93312 * t + 80602) (by omega),
    s_val (93312 * t + 80602) (46656 * t + 40301) (by omega),
    s_val (46656 * t + 40301) (139968 * t + 120904) (by omega),
    s_val (139968 * t + 120904) (69984 * t + 60452) (by omega),
    s_val (69984 * t + 60452) (34992 * t + 30226) (by omega),
    s_val (34992 * t + 30226) (17496 * t + 15113) (by omega),
    s_val (17496 * t + 15113) (52488 * t + 45340) (by omega),
    s_val (52488 * t + 45340) (26244 * t + 22670) (by omega),
    s_val (26244 * t + 22670) (13122 * t + 11335) (by omega)]
  omega

lemma desc_14407 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14407) < 16384 * t + 14407 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14407) (49152 * t + 43222) (by omega),
    s_val (49152 * t + 43222) (24576 * t + 21611) (by omega),
    s_val (24576 * t + 21611) (73728 * t + 64834) (by omega),
    s_val (73728 * t + 64834) (36864 * t + 32417) (by omega),
    s_val (36864 * t + 32417) (110592 * t + 97252) (by omega),
    s_val (110592 * t + 97252) (55296 * t + 48626) (by omega),
    s_val (55296 * t + 48626) (27648 * t + 24313) (by omega),
    s_val (27648 * t + 24313) (82944 * t + 72940) (by omega),
    s_val (82944 * t + 72940) (41472 * t + 36470) (by omega),
    s_val (41472 * t + 36470) (20736 * t + 18235) (by omega),
    s_val (20736 * t + 18235) (62208 * t + 54706) (by omega),
    s_val (62208 * t + 54706) (31104 * t + 27353) (by omega),
    s_val (31104 * t + 27353) (93312 * t + 82060) (by omega),
    s_val (93312 * t + 82060) (46656 * t + 41030) (by omega),
    s_val (46656 * t + 41030) (23328 * t + 20515) (by omega),
    s_val (23328 * t + 20515) (69984 * t + 61546) (by omega),
    s_val (69984 * t + 61546) (34992 * t + 30773) (by omega),
    s_val (34992 * t + 30773) (104976 * t + 92320) (by omega),
    s_val (104976 * t + 92320) (52488 * t + 46160) (by omega),
    s_val (52488 * t + 46160) (26244 * t + 23080) (by omega),
    s_val (26244 * t + 23080) (13122 * t + 11540) (by omega)]
  omega

lemma desc_14639 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14639) < 16384 * t + 14639 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14639) (49152 * t + 43918) (by omega),
    s_val (49152 * t + 43918) (24576 * t + 21959) (by omega),
    s_val (24576 * t + 21959) (73728 * t + 65878) (by omega),
    s_val (73728 * t + 65878) (36864 * t + 32939) (by omega),
    s_val (36864 * t + 32939) (110592 * t + 98818) (by omega),
    s_val (110592 * t + 98818) (55296 * t + 49409) (by omega),
    s_val (55296 * t + 49409) (165888 * t + 148228) (by omega),
    s_val (165888 * t + 148228) (82944 * t + 74114) (by omega),
    s_val (82944 * t + 74114) (41472 * t + 37057) (by omega),
    s_val (41472 * t + 37057) (124416 * t + 111172) (by omega),
    s_val (124416 * t + 111172) (62208 * t + 55586) (by omega),
    s_val (62208 * t + 55586) (31104 * t + 27793) (by omega),
    s_val (31104 * t + 27793) (93312 * t + 83380) (by omega),
    s_val (93312 * t + 83380) (46656 * t + 41690) (by omega),
    s_val (46656 * t + 41690) (23328 * t + 20845) (by omega),
    s_val (23328 * t + 20845) (69984 * t + 62536) (by omega),
    s_val (69984 * t + 62536) (34992 * t + 31268) (by omega),
    s_val (34992 * t + 31268) (17496 * t + 15634) (by omega),
    s_val (17496 * t + 15634) (8748 * t + 7817) (by omega)]
  omega

lemma desc_14875 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14875) < 16384 * t + 14875 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14875) (49152 * t + 44626) (by omega),
    s_val (49152 * t + 44626) (24576 * t + 22313) (by omega),
    s_val (24576 * t + 22313) (73728 * t + 66940) (by omega),
    s_val (73728 * t + 66940) (36864 * t + 33470) (by omega),
    s_val (36864 * t + 33470) (18432 * t + 16735) (by omega),
    s_val (18432 * t + 16735) (55296 * t + 50206) (by omega),
    s_val (55296 * t + 50206) (27648 * t + 25103) (by omega),
    s_val (27648 * t + 25103) (82944 * t + 75310) (by omega),
    s_val (82944 * t + 75310) (41472 * t + 37655) (by omega),
    s_val (41472 * t + 37655) (124416 * t + 112966) (by omega),
    s_val (124416 * t + 112966) (62208 * t + 56483) (by omega),
    s_val (62208 * t + 56483) (186624 * t + 169450) (by omega),
    s_val (186624 * t + 169450) (93312 * t + 84725) (by omega),
    s_val (93312 * t + 84725) (279936 * t + 254176) (by omega),
    s_val (279936 * t + 254176) (139968 * t + 127088) (by omega),
    s_val (139968 * t + 127088) (69984 * t + 63544) (by omega),
    s_val (69984 * t + 63544) (34992 * t + 31772) (by omega),
    s_val (34992 * t + 31772) (17496 * t + 15886) (by omega),
    s_val (17496 * t + 15886) (8748 * t + 7943) (by omega)]
  omega

lemma desc_14879 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 14879) < 16384 * t + 14879 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 14879) (49152 * t + 44638) (by omega),
    s_val (49152 * t + 44638) (24576 * t + 22319) (by omega),
    s_val (24576 * t + 22319) (73728 * t + 66958) (by omega),
    s_val (73728 * t + 66958) (36864 * t + 33479) (by omega),
    s_val (36864 * t + 33479) (110592 * t + 100438) (by omega),
    s_val (110592 * t + 100438) (55296 * t + 50219) (by omega),
    s_val (55296 * t + 50219) (165888 * t + 150658) (by omega),
    s_val (165888 * t + 150658) (82944 * t + 75329) (by omega),
    s_val (82944 * t + 75329) (248832 * t + 225988) (by omega),
    s_val (248832 * t + 225988) (124416 * t + 112994) (by omega),
    s_val (124416 * t + 112994) (62208 * t + 56497) (by omega),
    s_val (62208 * t + 56497) (186624 * t + 169492) (by omega),
    s_val (186624 * t + 169492) (93312 * t + 84746) (by omega),
    s_val (93312 * t + 84746) (46656 * t + 42373) (by omega),
    s_val (46656 * t + 42373) (139968 * t + 127120) (by omega),
    s_val (139968 * t + 127120) (69984 * t + 63560) (by omega),
    s_val (69984 * t + 63560) (34992 * t + 31780) (by omega),
    s_val (34992 * t + 31780) (17496 * t + 15890) (by omega),
    s_val (17496 * t + 15890) (8748 * t + 7945) (by omega)]
  omega

lemma desc_15175 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 15175) < 16384 * t + 15175 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15175) (49152 * t + 45526) (by omega),
    s_val (49152 * t + 45526) (24576 * t + 22763) (by omega),
    s_val (24576 * t + 22763) (73728 * t + 68290) (by omega),
    s_val (73728 * t + 68290) (36864 * t + 34145) (by omega),
    s_val (36864 * t + 34145) (110592 * t + 102436) (by omega),
    s_val (110592 * t + 102436) (55296 * t + 51218) (by omega),
    s_val (55296 * t + 51218) (27648 * t + 25609) (by omega),
    s_val (27648 * t + 25609) (82944 * t + 76828) (by omega),
    s_val (82944 * t + 76828) (41472 * t + 38414) (by omega),
    s_val (41472 * t + 38414) (20736 * t + 19207) (by omega),
    s_val (20736 * t + 19207) (62208 * t + 57622) (by omega),
    s_val (62208 * t + 57622) (31104 * t + 28811) (by omega),
    s_val (31104 * t + 28811) (93312 * t + 86434) (by omega),
    s_val (93312 * t + 86434) (46656 * t + 43217) (by omega),
    s_val (46656 * t + 43217) (139968 * t + 129652) (by omega),
    s_val (139968 * t + 129652) (69984 * t + 64826) (by omega),
    s_val (69984 * t + 64826) (34992 * t + 32413) (by omega),
    s_val (34992 * t + 32413) (104976 * t + 97240) (by omega),
    s_val (104976 * t + 97240) (52488 * t + 48620) (by omega),
    s_val (52488 * t + 48620) (26244 * t + 24310) (by omega),
    s_val (26244 * t + 24310) (13122 * t + 12155) (by omega)]
  omega

lemma desc_15407 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 15407) < 16384 * t + 15407 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15407) (49152 * t + 46222) (by omega),
    s_val (49152 * t + 46222) (24576 * t + 23111) (by omega),
    s_val (24576 * t + 23111) (73728 * t + 69334) (by omega),
    s_val (73728 * t + 69334) (36864 * t + 34667) (by omega),
    s_val (36864 * t + 34667) (110592 * t + 104002) (by omega),
    s_val (110592 * t + 104002) (55296 * t + 52001) (by omega),
    s_val (55296 * t + 52001) (165888 * t + 156004) (by omega),
    s_val (165888 * t + 156004) (82944 * t + 78002) (by omega),
    s_val (82944 * t + 78002) (41472 * t + 39001) (by omega),
    s_val (41472 * t + 39001) (124416 * t + 117004) (by omega),
    s_val (124416 * t + 117004) (62208 * t + 58502) (by omega),
    s_val (62208 * t + 58502) (31104 * t + 29251) (by omega),
    s_val (31104 * t + 29251) (93312 * t + 87754) (by omega),
    s_val (93312 * t + 87754) (46656 * t + 43877) (by omega),
    s_val (46656 * t + 43877) (139968 * t + 131632) (by omega),
    s_val (139968 * t + 131632) (69984 * t + 65816) (by omega),
    s_val (69984 * t + 65816) (34992 * t + 32908) (by omega),
    s_val (34992 * t + 32908) (17496 * t + 16454) (by omega),
    s_val (17496 * t + 16454) (8748 * t + 8227) (by omega)]
  omega

lemma desc_15431 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 15431) < 16384 * t + 15431 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15431) (49152 * t + 46294) (by omega),
    s_val (49152 * t + 46294) (24576 * t + 23147) (by omega),
    s_val (24576 * t + 23147) (73728 * t + 69442) (by omega),
    s_val (73728 * t + 69442) (36864 * t + 34721) (by omega),
    s_val (36864 * t + 34721) (110592 * t + 104164) (by omega),
    s_val (110592 * t + 104164) (55296 * t + 52082) (by omega),
    s_val (55296 * t + 52082) (27648 * t + 26041) (by omega),
    s_val (27648 * t + 26041) (82944 * t + 78124) (by omega),
    s_val (82944 * t + 78124) (41472 * t + 39062) (by omega),
    s_val (41472 * t + 39062) (20736 * t + 19531) (by omega),
    s_val (20736 * t + 19531) (62208 * t + 58594) (by omega),
    s_val (62208 * t + 58594) (31104 * t + 29297) (by omega),
    s_val (31104 * t + 29297) (93312 * t + 87892) (by omega),
    s_val (93312 * t + 87892) (46656 * t + 43946) (by omega),
    s_val (46656 * t + 43946) (23328 * t + 21973) (by omega),
    s_val (23328 * t + 21973) (69984 * t + 65920) (by omega),
    s_val (69984 * t + 65920) (34992 * t + 32960) (by omega),
    s_val (34992 * t + 32960) (17496 * t + 16480) (by omega),
    s_val (17496 * t + 16480) (8748 * t + 8240) (by omega)]
  omega

lemma desc_15687 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 15687) < 16384 * t + 15687 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 15687) (49152 * t + 47062) (by omega),
    s_val (49152 * t + 47062) (24576 * t + 23531) (by omega),
    s_val (24576 * t + 23531) (73728 * t + 70594) (by omega),
    s_val (73728 * t + 70594) (36864 * t + 35297) (by omega),
    s_val (36864 * t + 35297) (110592 * t + 105892) (by omega),
    s_val (110592 * t + 105892) (55296 * t + 52946) (by omega),
    s_val (55296 * t + 52946) (27648 * t + 26473) (by omega),
    s_val (27648 * t + 26473) (82944 * t + 79420) (by omega),
    s_val (82944 * t + 79420) (41472 * t + 39710) (by omega),
    s_val (41472 * t + 39710) (20736 * t + 19855) (by omega),
    s_val (20736 * t + 19855) (62208 * t + 59566) (by omega),
    s_val (62208 * t + 59566) (31104 * t + 29783) (by omega),
    s_val (31104 * t + 29783) (93312 * t + 89350) (by omega),
    s_val (93312 * t + 89350) (46656 * t + 44675) (by omega),
    s_val (46656 * t + 44675) (139968 * t + 134026) (by omega),
    s_val (139968 * t + 134026) (69984 * t + 67013) (by omega),
    s_val (69984 * t + 67013) (209952 * t + 201040) (by omega),
    s_val (209952 * t + 201040) (104976 * t + 100520) (by omega),
    s_val (104976 * t + 100520) (52488 * t + 50260) (by omega),
    s_val (52488 * t + 50260) (26244 * t + 25130) (by omega),
    s_val (26244 * t + 25130) (13122 * t + 12565) (by omega)]
  omega

lemma desc_16159 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 16159) < 16384 * t + 16159 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16159) (49152 * t + 48478) (by omega),
    s_val (49152 * t + 48478) (24576 * t + 24239) (by omega),
    s_val (24576 * t + 24239) (73728 * t + 72718) (by omega),
    s_val (73728 * t + 72718) (36864 * t + 36359) (by omega),
    s_val (36864 * t + 36359) (110592 * t + 109078) (by omega),
    s_val (110592 * t + 109078) (55296 * t + 54539) (by omega),
    s_val (55296 * t + 54539) (165888 * t + 163618) (by omega),
    s_val (165888 * t + 163618) (82944 * t + 81809) (by omega),
    s_val (82944 * t + 81809) (248832 * t + 245428) (by omega),
    s_val (248832 * t + 245428) (124416 * t + 122714) (by omega),
    s_val (124416 * t + 122714) (62208 * t + 61357) (by omega),
    s_val (62208 * t + 61357) (186624 * t + 184072) (by omega),
    s_val (186624 * t + 184072) (93312 * t + 92036) (by omega),
    s_val (93312 * t + 92036) (46656 * t + 46018) (by omega),
    s_val (46656 * t + 46018) (23328 * t + 23009) (by omega),
    s_val (23328 * t + 23009) (69984 * t + 69028) (by omega),
    s_val (69984 * t + 69028) (34992 * t + 34514) (by omega),
    s_val (34992 * t + 34514) (17496 * t + 17257) (by omega),
    s_val (17496 * t + 17257) (52488 * t + 51772) (by omega),
    s_val (52488 * t + 51772) (26244 * t + 25886) (by omega),
    s_val (26244 * t + 25886) (13122 * t + 12943) (by omega)]
  omega

lemma desc_16199 (t : ℕ) : ∃ k : ℕ, collatz^[k] (16384 * t + 16199) < 16384 * t + 16199 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (16384 * t + 16199) (49152 * t + 48598) (by omega),
    s_val (49152 * t + 48598) (24576 * t + 24299) (by omega),
    s_val (24576 * t + 24299) (73728 * t + 72898) (by omega),
    s_val (73728 * t + 72898) (36864 * t + 36449) (by omega),
    s_val (36864 * t + 36449) (110592 * t + 109348) (by omega),
    s_val (110592 * t + 109348) (55296 * t + 54674) (by omega),
    s_val (55296 * t + 54674) (27648 * t + 27337) (by omega),
    s_val (27648 * t + 27337) (82944 * t + 82012) (by omega),
    s_val (82944 * t + 82012) (41472 * t + 41006) (by omega),
    s_val (41472 * t + 41006) (20736 * t + 20503) (by omega),
    s_val (20736 * t + 20503) (62208 * t + 61510) (by omega),
    s_val (62208 * t + 61510) (31104 * t + 30755) (by omega),
    s_val (31104 * t + 30755) (93312 * t + 92266) (by omega),
    s_val (93312 * t + 92266) (46656 * t + 46133) (by omega),
    s_val (46656 * t + 46133) (139968 * t + 138400) (by omega),
    s_val (139968 * t + 138400) (69984 * t + 69200) (by omega),
    s_val (69984 * t + 69200) (34992 * t + 34600) (by omega),
    s_val (34992 * t + 34600) (17496 * t + 17300) (by omega),
    s_val (17496 * t + 17300) (8748 * t + 8650) (by omega)]
  omega

lemma part_27 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 27)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 27 ∨ r = 1051 ∨ r = 2075 ∨ r = 3099 ∨ r = 4123 ∨ r = 5147 ∨ r = 6171 ∨ r = 7195 ∨ r = 8219 ∨ r = 9243 ∨ r = 10267 ∨ r = 11291 ∨ r = 12315 ∨ r = 13339 ∨ r = 14363 ∨ r = 15387 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 27) % 16384 = 27 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1051) % 16384 = 1051 by omega]; decide)
  · exact desc_2075 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3099) % 16384 = 3099 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 4123) % 16384 = 4123 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5147) % 16384 = 5147 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6171) % 16384 = 6171 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7195) % 16384 = 7195 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8219) % 16384 = 8219 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9243) % 16384 = 9243 by omega]; decide)
  · exact desc_10267 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11291) % 16384 = 11291 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 12315) % 16384 = 12315 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13339) % 16384 = 13339 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14363) % 16384 = 14363 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15387) % 16384 = 15387 by omega]; decide)

lemma part_283 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 283)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 283 ∨ r = 1307 ∨ r = 2331 ∨ r = 3355 ∨ r = 4379 ∨ r = 5403 ∨ r = 6427 ∨ r = 7451 ∨ r = 8475 ∨ r = 9499 ∨ r = 10523 ∨ r = 11547 ∨ r = 12571 ∨ r = 13595 ∨ r = 14619 ∨ r = 15643 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 283) % 16384 = 283 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1307) % 16384 = 1307 by omega]; decide)
  · exact desc_2331 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3355) % 16384 = 3355 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4379) % 16384 = 4379 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5403) % 16384 = 5403 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6427) % 16384 = 6427 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7451) % 16384 = 7451 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8475) % 16384 = 8475 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9499) % 16384 = 9499 by omega]; decide)
  · exact desc_10523 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11547) % 16384 = 11547 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12571) % 16384 = 12571 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13595) % 16384 = 13595 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14619) % 16384 = 14619 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15643) % 16384 = 15643 by omega]; decide)

lemma part_539 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 539)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 539 ∨ r = 1563 ∨ r = 2587 ∨ r = 3611 ∨ r = 4635 ∨ r = 5659 ∨ r = 6683 ∨ r = 7707 ∨ r = 8731 ∨ r = 9755 ∨ r = 10779 ∨ r = 11803 ∨ r = 12827 ∨ r = 13851 ∨ r = 14875 ∨ r = 15899 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_539 t
  · exact desc_1563 t
  · exact desc_2587 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3611) % 16384 = 3611 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4635) % 16384 = 4635 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5659) % 16384 = 5659 by omega]; decide)
  · exact desc_6683 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7707) % 16384 = 7707 by omega]; decide)
  · exact desc_8731 t
  · exact desc_9755 t
  · exact desc_10779 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11803) % 16384 = 11803 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12827) % 16384 = 12827 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13851) % 16384 = 13851 by omega]; decide)
  · exact desc_14875 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15899) % 16384 = 15899 by omega]; decide)

lemma part_795 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 795)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 795 ∨ r = 1819 ∨ r = 2843 ∨ r = 3867 ∨ r = 4891 ∨ r = 5915 ∨ r = 6939 ∨ r = 7963 ∨ r = 8987 ∨ r = 10011 ∨ r = 11035 ∨ r = 12059 ∨ r = 13083 ∨ r = 14107 ∨ r = 15131 ∨ r = 16155 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 795) % 16384 = 795 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1819) % 16384 = 1819 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2843) % 16384 = 2843 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3867) % 16384 = 3867 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4891) % 16384 = 4891 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5915) % 16384 = 5915 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6939) % 16384 = 6939 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7963) % 16384 = 7963 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8987) % 16384 = 8987 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10011) % 16384 = 10011 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11035) % 16384 = 11035 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 12059) % 16384 = 12059 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13083) % 16384 = 13083 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14107) % 16384 = 14107 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15131) % 16384 = 15131 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 16155) % 16384 = 16155 by omega]; decide)

lemma part_31 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 31)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 31 ∨ r = 1055 ∨ r = 2079 ∨ r = 3103 ∨ r = 4127 ∨ r = 5151 ∨ r = 6175 ∨ r = 7199 ∨ r = 8223 ∨ r = 9247 ∨ r = 10271 ∨ r = 11295 ∨ r = 12319 ∨ r = 13343 ∨ r = 14367 ∨ r = 15391 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 31) % 16384 = 31 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1055) % 16384 = 1055 by omega]; decide)
  · exact desc_2079 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3103) % 16384 = 3103 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 4127) % 16384 = 4127 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5151) % 16384 = 5151 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6175) % 16384 = 6175 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7199) % 16384 = 7199 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8223) % 16384 = 8223 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9247) % 16384 = 9247 by omega]; decide)
  · exact desc_10271 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11295) % 16384 = 11295 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 12319) % 16384 = 12319 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13343) % 16384 = 13343 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14367) % 16384 = 14367 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15391) % 16384 = 15391 by omega]; decide)

lemma part_543 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 543)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 543 ∨ r = 1567 ∨ r = 2591 ∨ r = 3615 ∨ r = 4639 ∨ r = 5663 ∨ r = 6687 ∨ r = 7711 ∨ r = 8735 ∨ r = 9759 ∨ r = 10783 ∨ r = 11807 ∨ r = 12831 ∨ r = 13855 ∨ r = 14879 ∨ r = 15903 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_543 t
  · exact desc_1567 t
  · exact desc_2591 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3615) % 16384 = 3615 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4639) % 16384 = 4639 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5663) % 16384 = 5663 by omega]; decide)
  · exact desc_6687 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7711) % 16384 = 7711 by omega]; decide)
  · exact desc_8735 t
  · exact desc_9759 t
  · exact desc_10783 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11807) % 16384 = 11807 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12831) % 16384 = 12831 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13855) % 16384 = 13855 by omega]; decide)
  · exact desc_14879 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15903) % 16384 = 15903 by omega]; decide)

lemma part_799 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 799)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 799 ∨ r = 1823 ∨ r = 2847 ∨ r = 3871 ∨ r = 4895 ∨ r = 5919 ∨ r = 6943 ∨ r = 7967 ∨ r = 8991 ∨ r = 10015 ∨ r = 11039 ∨ r = 12063 ∨ r = 13087 ∨ r = 14111 ∨ r = 15135 ∨ r = 16159 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_799 t
  · exact desc_1823 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2847) % 16384 = 2847 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3871) % 16384 = 3871 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4895) % 16384 = 4895 by omega]; decide)
  · exact desc_5919 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6943) % 16384 = 6943 by omega]; decide)
  · exact desc_7967 t
  · exact desc_8991 t
  · exact desc_10015 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11039) % 16384 = 11039 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 12063) % 16384 = 12063 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13087) % 16384 = 13087 by omega]; decide)
  · exact desc_14111 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15135) % 16384 = 15135 by omega]; decide)
  · exact desc_16159 t

lemma part_47 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 47)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 47 ∨ r = 1071 ∨ r = 2095 ∨ r = 3119 ∨ r = 4143 ∨ r = 5167 ∨ r = 6191 ∨ r = 7215 ∨ r = 8239 ∨ r = 9263 ∨ r = 10287 ∨ r = 11311 ∨ r = 12335 ∨ r = 13359 ∨ r = 14383 ∨ r = 15407 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 47) % 16384 = 47 by omega]; decide)
  · exact desc_1071 t
  · exact desc_2095 t
  · exact desc_3119 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 4143) % 16384 = 4143 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5167) % 16384 = 5167 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6191) % 16384 = 6191 by omega]; decide)
  · exact desc_7215 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8239) % 16384 = 8239 by omega]; decide)
  · exact desc_9263 t
  · exact desc_10287 t
  · exact desc_11311 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 12335) % 16384 = 12335 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13359) % 16384 = 13359 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14383) % 16384 = 14383 by omega]; decide)
  · exact desc_15407 t

lemma part_303 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 303)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 303 ∨ r = 1327 ∨ r = 2351 ∨ r = 3375 ∨ r = 4399 ∨ r = 5423 ∨ r = 6447 ∨ r = 7471 ∨ r = 8495 ∨ r = 9519 ∨ r = 10543 ∨ r = 11567 ∨ r = 12591 ∨ r = 13615 ∨ r = 14639 ∨ r = 15663 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact desc_303 t
  · exact desc_1327 t
  · exact desc_2351 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3375) % 16384 = 3375 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4399) % 16384 = 4399 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5423) % 16384 = 5423 by omega]; decide)
  · exact desc_6447 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7471) % 16384 = 7471 by omega]; decide)
  · exact desc_8495 t
  · exact desc_9519 t
  · exact desc_10543 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11567) % 16384 = 11567 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12591) % 16384 = 12591 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13615) % 16384 = 13615 by omega]; decide)
  · exact desc_14639 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15663) % 16384 = 15663 by omega]; decide)

lemma part_559 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 559)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 559 ∨ r = 1583 ∨ r = 2607 ∨ r = 3631 ∨ r = 4655 ∨ r = 5679 ∨ r = 6703 ∨ r = 7727 ∨ r = 8751 ∨ r = 9775 ∨ r = 10799 ∨ r = 11823 ∨ r = 12847 ∨ r = 13871 ∨ r = 14895 ∨ r = 15919 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 559) % 16384 = 559 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1583) % 16384 = 1583 by omega]; decide)
  · exact desc_2607 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3631) % 16384 = 3631 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4655) % 16384 = 4655 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5679) % 16384 = 5679 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6703) % 16384 = 6703 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7727) % 16384 = 7727 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8751) % 16384 = 8751 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9775) % 16384 = 9775 by omega]; decide)
  · exact desc_10799 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11823) % 16384 = 11823 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12847) % 16384 = 12847 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13871) % 16384 = 13871 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14895) % 16384 = 14895 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15919) % 16384 = 15919 by omega]; decide)

lemma part_63 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 63)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 63 ∨ r = 1087 ∨ r = 2111 ∨ r = 3135 ∨ r = 4159 ∨ r = 5183 ∨ r = 6207 ∨ r = 7231 ∨ r = 8255 ∨ r = 9279 ∨ r = 10303 ∨ r = 11327 ∨ r = 12351 ∨ r = 13375 ∨ r = 14399 ∨ r = 15423 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 63) % 16384 = 63 by omega]; decide)
  · exact desc_1087 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2111) % 16384 = 2111 by omega]; decide)
  · exact desc_3135 t
  · exact desc_4159 t
  · exact desc_5183 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6207) % 16384 = 6207 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7231) % 16384 = 7231 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8255) % 16384 = 8255 by omega]; decide)
  · exact desc_9279 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10303) % 16384 = 10303 by omega]; decide)
  · exact desc_11327 t
  · exact desc_12351 t
  · exact desc_13375 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14399) % 16384 = 14399 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15423) % 16384 = 15423 by omega]; decide)

lemma part_319 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 319)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 319 ∨ r = 1343 ∨ r = 2367 ∨ r = 3391 ∨ r = 4415 ∨ r = 5439 ∨ r = 6463 ∨ r = 7487 ∨ r = 8511 ∨ r = 9535 ∨ r = 10559 ∨ r = 11583 ∨ r = 12607 ∨ r = 13631 ∨ r = 14655 ∨ r = 15679 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 319) % 16384 = 319 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1343) % 16384 = 1343 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2367) % 16384 = 2367 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3391) % 16384 = 3391 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4415) % 16384 = 4415 by omega]; decide)
  · exact desc_5439 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6463) % 16384 = 6463 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7487) % 16384 = 7487 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8511) % 16384 = 8511 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9535) % 16384 = 9535 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10559) % 16384 = 10559 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11583) % 16384 = 11583 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12607) % 16384 = 12607 by omega]; decide)
  · exact desc_13631 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14655) % 16384 = 14655 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15679) % 16384 = 15679 by omega]; decide)

lemma part_831 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 831)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 831 ∨ r = 1855 ∨ r = 2879 ∨ r = 3903 ∨ r = 4927 ∨ r = 5951 ∨ r = 6975 ∨ r = 7999 ∨ r = 9023 ∨ r = 10047 ∨ r = 11071 ∨ r = 12095 ∨ r = 13119 ∨ r = 14143 ∨ r = 15167 ∨ r = 16191 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 831) % 16384 = 831 by omega]; decide)
  · exact desc_1855 t
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2879) % 16384 = 2879 by omega]; decide)
  · exact desc_3903 t
  · exact desc_4927 t
  · exact desc_5951 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6975) % 16384 = 6975 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 7999) % 16384 = 7999 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9023) % 16384 = 9023 by omega]; decide)
  · exact desc_10047 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11071) % 16384 = 11071 by omega]; decide)
  · exact desc_12095 t
  · exact desc_13119 t
  · exact desc_14143 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 15167) % 16384 = 15167 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 16191) % 16384 = 16191 by omega]; decide)

lemma part_71 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 71)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 71 ∨ r = 1095 ∨ r = 2119 ∨ r = 3143 ∨ r = 4167 ∨ r = 5191 ∨ r = 6215 ∨ r = 7239 ∨ r = 8263 ∨ r = 9287 ∨ r = 10311 ∨ r = 11335 ∨ r = 12359 ∨ r = 13383 ∨ r = 14407 ∨ r = 15431 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 71) % 16384 = 71 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1095) % 16384 = 1095 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2119) % 16384 = 2119 by omega]; decide)
  · exact desc_3143 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4167) % 16384 = 4167 by omega]; decide)
  · exact desc_5191 t
  · exact desc_6215 t
  · exact desc_7239 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8263) % 16384 = 8263 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9287) % 16384 = 9287 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10311) % 16384 = 10311 by omega]; decide)
  · exact desc_11335 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12359) % 16384 = 12359 by omega]; decide)
  · exact desc_13383 t
  · exact desc_14407 t
  · exact desc_15431 t

lemma part_327 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 327)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 327 ∨ r = 1351 ∨ r = 2375 ∨ r = 3399 ∨ r = 4423 ∨ r = 5447 ∨ r = 6471 ∨ r = 7495 ∨ r = 8519 ∨ r = 9543 ∨ r = 10567 ∨ r = 11591 ∨ r = 12615 ∨ r = 13639 ∨ r = 14663 ∨ r = 15687 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 327) % 16384 = 327 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1351) % 16384 = 1351 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2375) % 16384 = 2375 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 3399) % 16384 = 3399 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4423) % 16384 = 4423 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 5447) % 16384 = 5447 by omega]; decide)
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 6471) % 16384 = 6471 by omega]; decide)
  · exact desc_7495 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 8519) % 16384 = 8519 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9543) % 16384 = 9543 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10567) % 16384 = 10567 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11591) % 16384 = 11591 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 12615) % 16384 = 12615 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13639) % 16384 = 13639 by omega]; decide)
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 14663) % 16384 = 14663 by omega]; decide)
  · exact desc_15687 t

lemma part_839 (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (t r : ℕ) (hr : r % 1024 = 839)
    (hr2 : r < 16384) (hn : 1 < 16384 * t + r) : ∃ k : ℕ, collatz^[k] (16384 * t + r) < 16384 * t + r := by
  have hc : r = 839 ∨ r = 1863 ∨ r = 2887 ∨ r = 3911 ∨ r = 4935 ∨ r = 5959 ∨ r = 6983 ∨ r = 8007 ∨ r = 9031 ∨ r = 10055 ∨ r = 11079 ∨ r = 12103 ∨ r = 13127 ∨ r = 14151 ∨ r = 15175 ∨ r = 16199 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 839) % 16384 = 839 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 1863) % 16384 = 1863 by omega]; decide)
  · exact h1 _ hn (by omega) (by rw [show (16384 * t + 2887) % 16384 = 2887 by omega]; decide)
  · exact desc_3911 t
  · exact h2 _ hn (by omega) (by rw [show (16384 * t + 4935) % 16384 = 4935 by omega]; decide)
  · exact desc_5959 t
  · exact desc_6983 t
  · exact desc_8007 t
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 9031) % 16384 = 9031 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 10055) % 16384 = 10055 by omega]; decide)
  · exact h3 _ hn (by omega) (by rw [show (16384 * t + 11079) % 16384 = 11079 by omega]; decide)
  · exact desc_12103 t
  · exact h4 _ hn (by omega) (by rw [show (16384 * t + 13127) % 16384 = 13127 by omega]; decide)
  · exact desc_14151 t
  · exact desc_15175 t
  · exact desc_16199 t

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  obtain ⟨t, r, hr2, rfl⟩ : ∃ t r, r < 16384 ∧ n = 16384 * t + r :=
    ⟨n / 16384, n % 16384, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 16384).symm⟩
  have hr : r % 1024 ∈ ([27, 283, 539, 795, 31, 543, 799, 47, 303, 559, 63, 319, 831, 71, 327, 839] : List ℕ) := by
    rwa [show (16384 * t + r) % 1024 = r % 1024 by omega] at hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact part_27 h1 h2 h3 h4 t r h hr2 hn
  · exact part_283 h1 h2 h3 h4 t r h hr2 hn
  · exact part_539 h1 h2 h3 h4 t r h hr2 hn
  · exact part_795 h1 h2 h3 h4 t r h hr2 hn
  · exact part_31 h1 h2 h3 h4 t r h hr2 hn
  · exact part_543 h1 h2 h3 h4 t r h hr2 hn
  · exact part_799 h1 h2 h3 h4 t r h hr2 hn
  · exact part_47 h1 h2 h3 h4 t r h hr2 hn
  · exact part_303 h1 h2 h3 h4 t r h hr2 hn
  · exact part_559 h1 h2 h3 h4 t r h hr2 hn
  · exact part_63 h1 h2 h3 h4 t r h hr2 hn
  · exact part_319 h1 h2 h3 h4 t r h hr2 hn
  · exact part_831 h1 h2 h3 h4 t r h hr2 hn
  · exact part_71 h1 h2 h3 h4 t r h hr2 hn
  · exact part_327 h1 h2 h3 h4 t r h hr2 hn
  · exact part_839 h1 h2 h3 h4 t r h hr2 hn

end OMA.R_oeis_a002450_R1_H2_R1_H1_R1

