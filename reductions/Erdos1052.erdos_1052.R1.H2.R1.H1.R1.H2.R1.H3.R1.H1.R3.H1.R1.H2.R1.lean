import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1
import Mathlib

/-!
Finite exclusions for the odd exponent of the sole repeated odd prime 5.
The odd core already supplies 3, so an odd prime two modulo three other
than 5 cannot occur in the simple support. We certify either its presence
in the core or a one-step path from a prime in the core.
For the first sixteen remaining cases, the core and its successors force
four distinct simple primes. The cofactor argument generalizes
@bdolan02's proof for 853.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_odd)

-- Fixed-depth modular powering adapted from the merged search certificates.
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

-- Lucas's criterion uses the same modular power routine as the divisor checks.
private theorem prime_of_cert {p a : ℕ} {L : List ℕ} (hp : 1 < p) (hprod : p-1=L.prod)
    (depth : p-1 < 16^9) (hfull : modPower p 9 a (p-1)=1)
    (hall : ∀ q ∈ L, modPower p 9 a ((p-1)/q) ≠ 1)
    (hprime : ∀ q ∈ L, q.Prime) : p.Prime := by
  have cast_power (n : ℕ) (hn : n < 16^9) :
      (modPower p 9 a n : ZMod p) = (a : ZMod p)^n := by
    rw [modPower_eq _ _ _ _ hn, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull,Nat.cast_one] using (cast_power (p-1) depth).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have eq : q=x := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp hqx
    subst x
    have small : (p-1)/q < 16^9 := (Nat.div_le_self ..).trans_lt depth
    have hc : (modPower p 9 a ((p-1)/q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power _ small,h,Nat.cast_one]
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    have hlt : modPower p 9 a ((p-1)/q) < p := by
      rw [modPower_eq _ _ _ _ small]
      exact Nat.mod_lt _ (by omega)
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hp] using hm)

private theorem divides_shift {w d : ℕ} (hsize : d < 16^3)
    (hmod : (modPower w 3 5 d + 1) % w = 0) : w ∣ 1 + (5 : ℕ)^d := by
  rw [modPower_eq _ _ _ _ hsize] at hmod
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Nat.add_comm 1, Nat.mod_add_mod] using hmod

private def directRows : List (ℕ × ℕ) := [
  (859, 34361), (877, 566465879909), (883, 145105081829), (967, 441496573787),
  (997, 3989), (1033, 208667), (1063, 4947203), (1069, 568709),
  (1093, 21488381), (1117, 494873447), (1129, 4324147991321), (1153, 123624152681),
  (1237, 101441423), (1291, 16788429947), (1297, 2931221), (1321, 29063),
  (1327, 1518089), (1399, 4924481), (1423, 22769), (1429, 69292636556141452469),
  (1447, 5824860568343), (1471, 3236201), (1483, 1159968594593483), (1531, 5637143),
  (1543, 400794425903), (1549, 78859085027), (1597, 6389), (1627, 38917841),
  (1669, 3974175602863215762281), (1693, 478096353509), (1753, 8181763971625001), (1783, 3188349499043),
  (1789, 497536772009), (1867, 141477527), (1879, 5971463), (1951, 78041),
  (1987, 7949), (2017, 8069), (2143, 47147), (2221, 62189),
  (2287, 119527769), (2311, 6382861829), (2341, 2355047), (2383, 667241),
  (2437, 9749), (2467, 409523), (2593, 57047), (2647, 10589),
  (2671, 58763), (2677, 43153241), (2689, 57254189), (2707, 157007),
  (2713, 1110691349), (2731, 1420121), (2767, 11069), (2791, 1401083),
  (2803, 186943283), (2833, 45329), (2851, 348409307), (2887, 5485301),
  (2917, 186689), (2953, 100403), (2971, 243623)
]

private structure SuccessorRow where
  exponent : ℕ
  root : ℕ
  forbiddenDivisor : ℕ
  base : ℕ
  factors : List ℕ

private def successorRows : List SuccessorRow := [
  ⟨919, 1951680301, 11, 6, [2, 2, 3, 5, 5, 919, 7079]⟩,
  ⟨1087, 84787, 21197, 2, [2, 3, 13, 1087]⟩,
  ⟨1123, 40429, 4043, 14, [2, 2, 3, 3, 1123]⟩,
  ⟨1201, 7207, 17, 3, [2, 3, 1201]⟩,
  ⟨1249, 367207, 197, 3, [2, 3, 7, 7, 1249]⟩,
  ⟨1381, 1143469, 114347, 2, [2, 2, 3, 3, 23, 1381]⟩,
  ⟨1453, 5902087, 71, 3, [2, 3, 677, 1453]⟩,
  ⟨1567, 9403, 2351, 3, [2, 3, 1567]⟩,
  ⟨1621, 2120269, 212027, 2, [2, 2, 3, 109, 1621]⟩,
  ⟨1663, 12333895603, 1317161, 3, [2, 3, 7, 41, 59, 73, 1663]⟩,
  ⟨1699, 20389, 2039, 6, [2, 2, 3, 1699]⟩,
  ⟨1723, 652420843, 163105211, 2, [2, 3, 223, 283, 1723]⟩,
  ⟨1777, 47989663, 29, 3, [2, 3, 7, 643, 1777]⟩,
  ⟨1801, 108061, 71, 2, [2, 2, 3, 5, 1801]⟩,
  ⟨1873, 6259567, 391223, 3, [2, 3, 557, 1873]⟩,
  ⟨2029, 1916467603, 479116901, 2, [2, 3, 7, 43, 523, 2029]⟩,
  ⟨2083, 341157907, 85289477, 3, [2, 3, 3, 3, 3, 3, 337, 2083]⟩,
  ⟨2089, 168995923, 42248981, 2, [2, 3, 97, 139, 2089]⟩,
  ⟨2203, 275145889, 27514589, 11, [2, 2, 2, 2, 2, 3, 1301, 2203]⟩,
  ⟨2347, 63284509, 6328451, 2, [2, 2, 3, 3, 7, 107, 2347]⟩
]

/-- Exponent divisors with a certified obstruction. -/
private def excludedExponents : List ℕ := directRows.map Prod.fst ++ successorRows.map (·.exponent)

set_option maxRecDepth 14000 in
private theorem directChecks : directRows.all (fun row =>
    decide (row.2 % 6 = 5 ∧ row.2 % 5 ≠ 0 ∧ row.1 < 16^3) &&
      ((modPower row.2 3 5 row.1+1) % row.2 == 0)) = true := by
  decide +kernel

set_option maxRecDepth 14000 in
private theorem successorChecks : successorRows.all (fun row =>
    decide (row.forbiddenDivisor % 6 = 5 ∧ row.forbiddenDivisor % 5 ≠ 0 ∧
      row.root ≠ 2 ∧ row.root ≠ 5 ∧ row.exponent < 16^3 ∧
      row.forbiddenDivisor ∣ row.root+1) &&
      ((modPower row.root 3 5 row.exponent+1) % row.root == 0)) = true := by
  decide +kernel

set_option maxRecDepth 15000 in
private theorem successorPrimeChecks : successorRows.all (fun row =>
    let p := row.root
    let a := row.base
    let fs := row.factors
    decide (1 < p ∧ p-1 = fs.prod ∧ p-1 < 16^9) &&
      (modPower p 9 a (p-1) == 1) &&
      fs.all (fun q => modPower p 9 a ((p-1)/q) != 1)) = true := by
  decide +kernel

private def smallFactors : List ℕ := [2, 3, 5, 7, 13, 23, 41, 43, 59, 73, 97, 107, 109, 139, 223, 283, 337, 523, 557, 643, 677, 919, 1087, 1123, 1201, 1249, 1301, 1381, 1453, 1567, 1621, 1663, 1699, 1723, 1777, 1801, 1873, 2029, 2083, 2089, 2203, 2347, 7079]

private theorem factor_coverage : successorRows.all
    (fun row => row.factors.all smallFactors.contains) = true := by decide +kernel

private theorem smallFactor_prime {p : ℕ} (hp : p ∈ smallFactors) : p.Prime := by
  simp only [smallFactors, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Each certified divisor is incompatible with an odd exponent of the sole repeated odd prime 5. -/
theorem excluded_not_dvd {n d : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (listed : d ∈ excludedExponents) :
    ¬ d ∣ n.factorization 5 := by
  intro hd
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨step, _, _, _, _, _, seed, disjoint⟩ :=
    facts hS (hK5 (n.factorization 5)) balance
  have three : 3 ∣ 1 + (5 : ℕ) ^ n.factorization 5 := (by decide : (3 : ℕ) ∣ 1+5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have lift : 1+(5 : ℕ)^d ∣ 1+5^n.factorization 5 :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp oddExp))
  let S := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have impossible {w : ℕ} (h6 : w%6=5) (h5 : w%5≠0)
      (member : ∀ q, q.Prime → q ≠ 2 → q ≠ 5 → q∣w → q ∈ S) : False := by
    obtain ⟨q,hq,hqd,hq3⟩ := exists_prime_mod3 w (by omega)
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hq5 : q ≠ 5 := by rintro rfl; exact h5 (Nat.mod_eq_zero_of_dvd hqd)
    exact disjoint 3 Nat.prime_three (by decide) (by decide) three q
      (member q hq hq2 hq5 hqd) (by omega)
  simp only [excludedExponents, List.mem_append, List.mem_map] at listed
  rcases listed with first | next
  · obtain ⟨⟨p,w⟩,hw,rfl⟩ := first
    have hcheck := List.all_eq_true.mp directChecks (p,w) hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨h6,h5,hsize⟩, hmod⟩ := hcheck
    exact impossible h6 h5 (fun q hq hq2 hq5 hqw =>
      seed q hq hq2 (by simpa using hq5) (hqw.trans ((divides_shift hsize hmod).trans lift)))
  · obtain ⟨row,hrow,rfl⟩ := next
    have hcheck := List.all_eq_true.mp successorChecks row hrow
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨h6,h5,hr2,hr5,hsize,hwD⟩,hmod⟩ := hcheck
    have hcert := List.all_eq_true.mp successorPrimeChecks row hrow
    dsimp only at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq] at hcert
    obtain ⟨⟨⟨hp, hprod, hdepth⟩, hfull⟩, hall⟩ := hcert
    have hr : row.root.Prime := prime_of_cert hp hprod hdepth hfull hall (fun q hq =>
      smallFactor_prime (List.contains_iff_mem.mp
        (List.all_eq_true.mp (List.all_eq_true.mp factor_coverage row hrow) q hq)))
    have hrMem := seed row.root hr hr2 (by simpa using hr5) ((divides_shift hsize hmod).trans lift)
    exact impossible h6 h5 (fun q hq hq2 hq5 hqw =>
      step q hq hq2 (by simpa using hq5) row.root hrMem (hqw.trans hwD))

/-- The surviving prime bases up to 3000. -/
private def remainingExponents : List ℕ := [
  907, 937, 991, 1009, 1021, 1039, 1051, 1171, 1213, 1231,
  1279, 1303, 1459, 1489, 1579, 1609, 1657, 1741, 1747, 1759,
  1831, 1861, 1933, 1993, 1999, 2011, 2053, 2113, 2131, 2137,
  2161, 2179, 2239, 2251, 2269, 2281, 2293, 2371, 2377, 2389,
  2473, 2503, 2521, 2539, 2551, 2557, 2617, 2659, 2683, 2719,
  2749, 2797, 2857
]

private def candidates : List (ℕ × ℕ) := [
  (0, 1), (1, 5), (2, 13), (3, 1), (4, 1), (5, 7), (6, 5), (7, 17), (8, 1), (9, 11),
  (10, 1), (11, 5), (12, 7), (13, 1), (14, 23), (15, 13), (16, 5), (17, 31), (18, 1), (19, 7),
  (20, 11), (21, 5), (22, 1), (23, 1), (24, 17), (25, 1), (26, 5), (27, 1), (28, 13), (29, 1),
  (30, 1), (31, 5), (32, 1), (33, 7), (34, 1), (35, 1), (36, 5), (37, 23), (38, 1), (39, 1),
  (40, 7), (41, 5), (42, 11), (43, 1), (44, 1), (45, 1), (46, 5), (47, 7), (48, 31), (49, 1),
  (50, 19), (51, 5), (52, 1), (53, 11), (54, 7), (55, 29), (56, 5), (57, 1), (58, 17), (59, 1),
  (60, 23), (61, 5), (62, 1), (63, 1), (64, 11), (65, 1), (66, 5), (67, 13), (68, 7), (69, 19),
  (70, 1), (71, 5), (72, 1), (73, 1), (74, 1), (75, 7), (76, 5), (77, 1), (78, 1), (79, 31),
  (80, 13), (81, 5), (82, 7), (83, 23), (84, 29), (85, 37), (86, 5), (87, 1), (88, 19), (89, 7),
  (90, 1), (91, 5), (92, 17), (93, 13), (94, 1), (95, 1), (96, 5), (97, 11), (98, 1), (99, 1),
  (100, 1), (101, 5), (102, 1), (103, 7), (104, 1), (105, 1), (106, 5), (107, 19), (108, 11), (109, 17),
  (110, 7), (111, 5), (112, 1), (113, 29), (114, 1), (115, 1), (116, 5), (117, 7), (118, 1), (119, 11),
  (120, 1), (121, 5), (122, 37), (123, 1), (124, 7), (125, 1), (126, 5), (127, 1), (128, 1), (129, 23),
  (130, 11), (131, 5), (132, 13), (133, 1), (134, 1), (135, 1), (136, 5), (137, 41), (138, 7), (139, 1),
  (140, 1), (141, 5), (142, 29), (143, 17), (144, 1), (145, 7), (146, 5), (147, 1), (148, 1), (149, 1),
  (150, 1), (151, 5), (152, 7), (153, 1), (154, 1), (155, 1), (156, 5), (157, 1), (158, 13), (159, 7),
  (160, 17), (161, 5), (162, 1), (163, 11), (164, 19), (165, 43), (166, 5), (167, 1), (168, 1), (169, 1),
  (170, 1), (171, 5), (172, 31), (173, 7), (174, 11), (175, 23), (176, 5), (177, 17), (178, 41), (179, 1),
  (180, 7), (181, 5), (182, 1), (183, 19), (184, 13), (185, 11), (186, 5), (187, 7), (188, 1), (189, 1),
  (190, 1), (191, 5), (192, 1), (193, 1), (194, 7), (195, 1), (196, 5), (197, 13), (198, 23), (199, 1),
  (200, 29), (201, 5), (202, 19), (203, 31), (204, 1), (205, 1), (206, 5), (207, 11), (208, 7), (209, 1),
  (210, 13), (211, 5), (212, 1), (213, 1), (214, 1), (215, 7), (216, 5), (217, 1), (218, 11), (219, 41),
  (220, 1), (221, 5), (222, 7), (223, 13), (224, 1), (225, 47), (226, 5), (227, 1), (228, 17), (229, 7),
  (230, 1), (231, 5), (232, 1), (233, 37), (234, 31), (235, 1), (236, 5), (237, 1), (238, 1), (239, 1),
  (240, 11), (241, 5), (242, 1), (243, 7), (244, 23), (245, 17), (246, 5), (247, 1), (248, 1), (249, 13),
  (250, 7), (251, 5), (252, 1), (253, 1), (254, 1), (255, 1), (256, 5), (257, 7), (258, 29), (259, 19),
  (260, 41), (261, 5), (262, 11), (263, 1), (264, 7), (265, 31), (266, 5), (267, 23), (268, 1), (269, 1),
  (270, 37), (271, 5), (272, 47), (273, 11), (274, 1), (275, 13), (276, 5), (277, 1), (278, 7), (279, 17),
  (280, 1), (281, 5), (282, 1), (283, 1), (284, 11), (285, 7), (286, 5), (287, 29), (288, 13), (289, 1),
  (290, 23), (291, 5), (292, 7), (293, 1), (294, 43), (295, 11), (296, 5), (297, 19), (298, 1), (299, 7),
  (300, 1), (301, 5), (302, 1), (303, 1), (304, 1), (305, 1), (306, 5), (307, 37), (308, 1), (309, 1),
  (310, 1), (311, 5), (312, 1), (313, 7), (314, 13), (315, 1), (316, 5), (317, 11), (318, 1), (319, 47),
  (320, 7), (321, 5), (322, 1), (323, 1), (324, 1), (325, 53), (326, 5), (327, 7), (328, 11), (329, 1),
  (330, 17), (331, 5), (332, 1), (333, 1), (334, 7), (335, 19), (336, 5), (337, 43), (338, 1), (339, 11),
  (340, 13), (341, 5), (342, 41), (343, 1), (344, 37), (345, 29), (346, 5), (347, 17), (348, 7), (349, 1),
  (350, 11), (351, 5), (352, 1), (353, 13), (354, 19), (355, 7), (356, 5)
]

set_option maxRecDepth 15000 in
private theorem candidate_domain : candidates.map Prod.fst = List.range 357 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem candidate_checks : candidates.all (fun row =>
    let q := 859+6*row.1
    (decide (1 < row.2 ∧ row.2 < q) && q % row.2 == 0) ||
      (excludedExponents.contains q || remainingExponents.contains q)) = true := by
  decide +kernel

private theorem cover (i : Fin 357) : let q := 859+6*i.val
    q.Prime → q ∈ excludedExponents ∨ q ∈ remainingExponents := by
  intro q hp
  have hi : i.val ∈ candidates.map Prod.fst := by
    rw [candidate_domain]
    exact List.mem_range.mpr i.isLt
  obtain ⟨c, hc, hcj⟩ := List.mem_map.mp hi
  have h := List.all_eq_true.mp candidate_checks c hc
  dsimp only at h
  rw [hcj, Bool.or_eq_true] at h
  rcases h with bad | good
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
    have he := (hp.dvd_iff_eq (ne_of_gt bad.1.1)).mp (Nat.dvd_of_mod_eq_zero bad.2)
    exact (bad.1.2.ne he.symm).elim
  · simpa only [Bool.or_eq_true, List.contains_iff_mem] using good

/-- If p is one modulo four, a prime r forced by p^e+1 and returning
a factor p through r+1 must itself be one modulo four. -/
theorem supplier_mod_four {p r e : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (hr : r.Prime) (hr2 : r≠2) (core : r ∣ 1+p^e) (supply : p∣r+1) : r%4=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have diff : r≠p := by
    intro eq
    subst r
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp supply)
  have nr : (p:ZMod r) ≠ 0 := by
    intro h
    exact diff ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hs := (ZMod.natCast_eq_zero_iff _ _).mpr supply
  push_cast at hs
  have negR : (r:ZMod p) = -1 := eq_neg_of_add_eq_zero_left hs
  have hLeg : legendreSym p (r:ℤ) = 1 := by
    apply (legendreSym.eq_one_iff' (p:=p) (a:=r) (by rw [negR]; norm_num)).mpr
    rw [negR]
    exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hpSquare : IsSquare (p:ZMod r) := (legendreSym.eq_one_iff' (p:=r) nr).mp
    ((legendreSym.quadratic_reciprocity_one_mod_four hp4 hr2).trans hLeg)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr core
  push_cast at h
  have negP : (p:ZMod r)^e = -1 := eq_neg_of_add_eq_zero_right h
  have no3 := ZMod.exists_sq_eq_neg_one_iff.mp (negP ▸ hpSquare.pow e)
  have odd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

/-- A direct base-five supplier whose successor has no other odd factors uses one 2. -/
theorem smooth_exponent_eq_one {r e a b : ℕ} (hr : r.Prime) (core : r∣1+(5:ℕ)^e)
    (hb : 0<b) (smooth : r+1=2^a*5^b) : a=1 := by
  have hs : 5∣r+1 := smooth ▸ dvd_mul_of_dvd_right (dvd_pow_self 5 hb.ne') _
  have hr2 : r≠2 := by rintro rfl; norm_num at hs
  have hm := supplier_mod_four (by decide : Nat.Prime 5) (by decide) hr hr2 core hs
  have ha : a≠0 := by
    rintro rfl
    have odd := Nat.odd_iff.mp ((show Odd (5:ℕ) by decide).pow (n:=b))
    simp only [pow_zero,one_mul] at smooth
    omega
  by_contra! hn
  have hv : 4∣r+1 := smooth ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2≤a by omega)) _
  have := Nat.mod_eq_zero_of_dvd hv
  omega

/-- A mixed 2,5-smooth successor gives a short modular obstruction using only 2e. -/
theorem mixed_smooth_dvd_binary {r e a b : ℕ} (hr : r.Prime) (core : r∣1+(5:ℕ)^e)
    (hb : 0<b) (smooth : r+1=2^a*5^b) : r∣2^(2*e)-1 := by
  have ha := smooth_exponent_eq_one hr core hb smooth
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr core
  push_cast at h
  have neg : (5:ZMod r)^e = -1 := eq_neg_of_add_eq_zero_right h
  have fivePeriod : (5:ZMod r)^(2*e) = 1 := by
    rw [pow_mul',neg]
    norm_num
  have prod : (2:ZMod r)*(5:ZMod r)^b = 1 := by
    have hcast := congrArg (fun n : ℕ => (n:ZMod r)) smooth.symm
    simpa only [ha,pow_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,
      Nat.cast_ofNat,ZMod.natCast_self,zero_add] using hcast
  have period := congrArg (fun t : ZMod r => t^(2*e)) prod
  have kill : ((5:ZMod r)^b)^(2*e)=1 := by
    rw [←pow_mul,Nat.mul_comm b (2*e),pow_mul,fivePeriod,one_pow]
  rw [mul_pow,kill,mul_one,one_pow] at period
  have hpos : 1 ≤ (2:ℕ)^(2*e) := Nat.one_le_two_pow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub hpos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,period,sub_self]


/-- Above 3 a divisor of 5^p+1 has order p at base -5 for odd prime p. -/
theorem core_order_divides {p r : ℕ} (hp : p.Prime) (hp2 : p≠2) (hr : r.Prime)
    (hr2 : r≠2) (hr3 : r≠3) (hit : r∣1+(5:ℕ)^p) : p∣r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hr5 : r≠5 := by
    rintro rfl
    exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_left
      (dvd_pow_self 5 hp.ne_zero)).mp hit)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at hz
  have negFive : (-(5:ZMod r))^p=1 := by
    rw [(hp.odd_of_ne_two hp2).neg_pow,eq_neg_of_add_eq_zero_right hz,neg_neg]
  have neOne : (-(5:ZMod r))≠1 := by
    intro he
    have z : (6:ZMod r)=0 := by linear_combination -he
    have h := (ZMod.natCast_eq_zero_iff 6 r).mp z
    rcases hr.dvd_mul.mp (show r∣2*3 from h) with h2 | h3
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)
  have nz : (-(5:ZMod r))≠0 := by
    intro h
    exact hr5 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp
      ((ZMod.natCast_eq_zero_iff 5 r).mp (neg_eq_zero.mp h)))
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one negFive) with one | full
  · exact (neOne (orderOf_eq_one_iff.mp one)).elim
  · rw [←full]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

private theorem mersenne_index_from_core {p r a u : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hr : r.Prime) (ord : orderOf (2:ZMod p)=u) (eq : r+1=2^a) (hit : p∣r-1) :
    u∣a-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have aPos : 0<a := by
    by_contra! h
    have e : a=0 := by omega
    rw [e,pow_zero] at eq
    have := hr.two_le
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  rw [Nat.cast_sub hr.one_le,Nat.cast_one,sub_eq_zero] at hz
  have twoPower : (2:ZMod p)^a=2 := by
    have h := congrArg (fun n:ℕ => (n:ZMod p)) eq.symm
    push_cast at h
    simpa only [hz,one_add_one_eq_two] using h
  have n2 : (2:ZMod p)≠0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  apply ord ▸ orderOf_dvd_of_pow_eq_one (x := (2:ZMod p)) (n := a-1)
  apply mul_right_cancel₀ n2
  rw [one_mul,←pow_succ,show a-1+1=a by omega,twoPower]

/-- A short binary order certificate rules out both kinds of 2,5-smooth
successor for all primes in the specified first cofactor. -/
theorem no_smooth_of_checks {p u : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (ord : orderOf (2:ZMod p)=u) :
    let c : ℕ := (5^p+1)/6
    c%2=1 → c%3=1 → c.Coprime (2^(2*p)-1) →
    (∀ a≤3*p, a.Prime → u∣a-1 → ¬ mersenne a∣c) →
    ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c odd three cop noM r hr hc a b eq
  have six : 6∣1+(5:ℕ)^p := by
    simpa only [one_pow] using (hp.odd_of_ne_two hp2).nat_add_dvd_pow_add_pow 1 5
  have fixed : c∣1+(5:ℕ)^p := by
    change ((5:ℕ)^p+1)/6∣1+5^p
    rw [Nat.add_comm (5^p) 1]
    exact Nat.div_dvd_of_dvd six
  by_cases b0 : b=0
  · subst b
    rw [pow_zero,mul_one] at eq
    have h2 : r≠2 := fun h => by have := Nat.mod_eq_zero_of_dvd (h ▸ hc); omega
    have h3 : r≠3 := fun h => by have := Nat.mod_eq_zero_of_dvd (h ▸ hc); omega
    have hcore := core_order_divides hp hp2 hr h2 h3 (hc.trans fixed)
    have hd := mersenne_index_from_core hp hp2 hr ord eq hcore
    have rM : r=mersenne a := by unfold mersenne; omega
    have cPos : 0<c := Nat.pos_of_ne_zero (fun z => by rw [z] at odd; norm_num at odd)
    have ca : r≤c := Nat.le_of_dvd cPos hc
    have pp : 5≤(5:ℕ)^p := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(5:ℕ)) hp.one_lt.le)
    have cu : c+1 ≤ (5:ℕ)^p := by dsimp [c]; omega
    have pow8 : (5:ℕ)^p < 2^(3*p) := by
      rw [pow_mul,show (2:ℕ)^3=8 by decide]
      exact Nat.pow_lt_pow_left (by decide) hp.ne_zero
    have aBound : a≤3*p := by
      have h := (show 2^a ≤ c+1 by omega).trans_lt (cu.trans_lt pow8)
      by_contra! bad
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad.le)) h
    exact noM a aBound (Nat.Prime.of_mersenne (rM ▸ hr)) hd (rM ▸ hc)
  · exact hr.not_dvd_one (cop ▸ Nat.dvd_gcd hc
      (mixed_smooth_dvd_binary hr (hc.trans fixed) (Nat.pos_of_ne_zero b0) eq))






private theorem composite_of_fermat {m : ℕ} (hm : 2 < m)
    (w : (2:ZMod m)^(m-1) ≠ 1) : ¬ m.Prime := by
  intro hp
  let _ : Fact m.Prime := ⟨hp⟩
  have nz : (2:ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm)
      ((ZMod.natCast_eq_zero_iff 2 m).mp h)
  exact w (ZMod.pow_card_sub_one_eq_one nz)

private theorem order_two_of_list {p u : ℕ} (hu : 0<u)
    (L : List ℕ) (factorization : u=L.prod) (primes : ∀ q∈L, q.Prime)
    (hu1 : (2:ZMod p)^u=1) (proper : ∀ q∈L, (2:ZMod p)^(u/q)≠1) :
    orderOf (2:ZMod p)=u := by
  refine orderOf_eq_of_pow_and_pow_div_prime hu hu1 ?_
  intro q hq hd
  rw [factorization] at hd
  obtain ⟨t,ht,hit⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  exact proper q (((Nat.prime_dvd_prime_iff_eq hq (primes t ht)).mp hit).symm ▸ ht)

private theorem no_mersenne_from_small_multipliers {p u : ℕ} (hu : 0<u)
    (checks : ∀ t : Fin (3*p/u+1), (u*t.val+1).Prime →
      ¬ mersenne (u*t.val+1) ∣ ((5^p+1)/6 : ℕ)) :
    ∀ a≤3*p, a.Prime → u∣a-1 → ¬ mersenne a∣((5^p+1)/6 : ℕ) := by
  intro a ha pa ⟨t,ht⟩
  have pos := pa.two_le
  have e : u*t+1=a := by omega
  have tBound : t < 3*p/u+1 := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hu).mpr (by rw [Nat.mul_comm t u]; omega))
  exact e ▸ checks ⟨t,tBound⟩ (e.symm ▸ pa)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_907_checks :
    let c : ℕ := (5^907+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(907^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 1540432534071321238245770309268263713088778885292672105993701434432562276865780209919601503112836079817599026834055977540727160681227623703267258828710164153332308685361103508006594307502698458680426487198176381987338218673975933525485191906523962521531075331510428670320233178087767525197307021983591443229218167345810291046088322069361974409755057522056620126183748112478983593543261258886897493247811907748152325245072417224654668434602199051309388587863497296877309211259960582794460766745788322590623404005324130743822799984938328317193670269792767012893501192571508424163088435528363145972143473845979618393660833438237508138021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 907) = 906 := by
    apply order_two_of_list (by decide) [2, 3, 151] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_937_checks :
    let c : ℕ := (5^937+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(937^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 1434639593652748724674592082638539106667767172020554641255830819190072153569925771951304285892132744023202943461067953650585525372277594826433117341911573105801184368656113285577478173657039607577423087505787966761121730016522047599298126908507163190777483704975274084434130394913039659333701265960551279810460440205233442640014292736874869474913047181495111553169552341549642005509940217143760522126976314697556500551358253904296707766691408167881321709475943163854357983227782494197097389722045811443238895391415926389231160269061409232387012122005938564328012235994924254867330599136988768328114854028429480636176498083618942776714296390612920125325521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 937) = 117 := by
    apply order_two_of_list (by decide) [3, 3, 13] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_991_checks :
    let c : ℕ := (5^991+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(991^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 79638495445608011007154307816432398473991803423719084767719623662589176403266187473445574579019187401352105807387668703933054935155544097693143109734735424532003043510470412823380913150796956288947241881281289652756523734595919683482041879136035422191846261662244393055528090814179068520278840568357785468259792971703250477056540020774625913963676148238097305019331370121140723256633065904250863405287947632691186758488913416636862261748864187265246711826313273033492888998573638559114040143096836046512293238531561633776820767153326554165627244708299734794910275992026141559783669562177442120993456577317497515410088420241215988277477610435990403055268640105287166382671178629000981648763021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 991) = 495 := by
    apply order_two_of_list (by decide) [3, 3, 5, 11] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1009_checks :
    let c : ℕ := (5^1009+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1009^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 303796750814849895504586440339784234901396955199123705931547636652332978833260297673971460643841504674347327451277422729236812344190765753529140891016904543045055555383569384854816105464160752445019691014409216509843916834243468030861060635131971062438378378533341953489410746819225572663417207978659765122450992476284982593752060015772346168379501908256901950909924965366900342012913001648906186696197310000195261987643865267322014853473145245610224578194859592565509372705740503536659393856417984186219380334974524054629595821965509621298321703751753749065056899993996206511625936745366829380010439214010229169502595597233642533407125894302331554623674927159451165705380167499545981020977099736531575521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1009) = 504 := by
    apply order_two_of_list (by decide) [2, 2, 2, 3, 3, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1021_checks :
    let c : ℕ := (5^1021+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1021^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 74169128616906712769674423911080135473973866015411061018444247229573481160463939861809438633750367352135577991034527033505081138718448670295200412845923960704359266451066744349320338248086121202397385501564750124473612508360221687221938631624016372665619721321616687863625670610162493326029591791664981719348386835030513328552749027288170451264526833070532702858868399747778403811746338293189986986376296386766421383702115543779788782586217100979058734910854392716188811695737427621254734828227046920463715902093389661774803667472048247387285572205018005142836157225096730105377425963224323579104111136232966105835594628230869759132599095288655164703045636513537882252290079955943843022699487240364154179890950521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1021) = 340 := by
    apply order_two_of_list (by decide) [2, 2, 5, 17] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1039_checks :
    let c : ℕ := (5^1039+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1039^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 282932772128702975348184295315094510932822670041698688577439297598165440217834243247258905920983762177030860866678341039676975779413027459317018176444717257325589242748515107533723214142174229440297643667468071458715868028107535122764353300567689409887770543371645690397741968575143788627737395445499350430863902416345647157870288952973062329347712833673601924357865904799569716689095833943138072915558991953912435087974989104384570246071689990917429866450707980026965376646947584614771785080822169954161513908742483756159987134826844205426351822681495686122269276523959083959111884930512708965698666138584007666914347184108237301378628140596981676876242204717780617722664184402251598444745968781906716079295923312505086263021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1039) = 519 := by
    apply order_two_of_list (by decide) [3, 173] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1051_checks :
    let c : ℕ := (5^1051+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1051^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 69075383820484124840865306473411745833208659678149093890976391015177109428182188292787818828365176312751675016278891855389886664895758657059818890733573549151755186217899196175225394077679255234447666911002947133475553717799691192081140942521408547335881480315343186132261222796665964020443700059936364851285132425865636513151926013909439045250906453533594219813932105663957450363548787583773943582900144519998153097650143824312639220232346189188825650988942377936270843907946187650090767841997600086465213356626582948281246859088585011090417925459349532744694647588857198232205050031863454337328775912740236246805260542995175122406891635887934979706113819511176908623697310645080956651549308784645194355296856277467062075932820638021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1051) = 350 := by
    apply order_two_of_list (by decide) [2, 5, 5, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1171_checks :
    let c : ℕ := (5^1171+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1171^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 51966543015590610072871482591065064507500185288059745013660954197144674298354062598192847070569830909582900449024858911307656875677816533975807614303530635095458386926847957596447729036808747971186076536624804539544975454145713010315687262712603957881933209236563760626472418643381896767021518753882100911754264494419243162409575540310738168703491816946902692187217927474996132692959107838756161989449387769823273997077377722275770121148585623005852299978264476758608444420759072105865129677966191858157532567863201996386449385275140518974210299161303762388591505581246604178335620889320638805493112720713327517303972476442843557591164724212149308407430055184206285778395256390609791187768438960193370935518259357462588453270136170831123865609503526492752739234117422639878444730101210898472648599029829104741414388021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1171) = 1170 := by
    apply order_two_of_list (by decide) [2, 3, 3, 5, 13] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1213_checks :
    let c : ℕ := (5^1213+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1213^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 11815823885533657192552591957579594351841520912798783914163540020386943592337516428913851784857304416978627261647684215701623742388123112954373849402948197870377586452115783139663046548959925524101453569670594456407565179266774296210243679232145031592593388549304054464863024496340107536302984670756382209163863193320876953841792678829446724353941094010884328824253754527261692758874939463284172686473854757837960732348933043403069432576691184068716279393416806842335164315217996796915288013671259218007783731050767982284571504641267101527366844302674454044925256671660145952577209047676805950116684635011853860602053027024076881750980811423721504162911072668113385083960396602972148500104694667287133355675509700964218712504165562411600118505135361941200412555671715072066591512816833278173509961341057784179932784359342197907002021869023640950521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1213) = 1212 := by
    apply order_two_of_list (by decide) [2, 2, 3, 101] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1231_checks :
    let c : ℕ := (5^1231+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1231^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 45073791067251805086336486654585244567266544009394775063184890824840330476141038623481185092381684940256604239073502409750456780960552646462912938701432029229650827225173122938778101154174520584493459967310312104826222149912926850167250363281803251619695238301483362063839052186356001038753451045060662113814785741122730079047365870778834245124592186015641513154044168576285143886089094021927538629432124167777865342517597364055898409182324157976975553105990626687374741803047167956982757620511090156584868358805725030077253359379833608731715562067697349719716097532883247194584690275866721916643847026870170061500751598450000311855242963499914185191768923447087803207246385967148393631380823773525746748640097431046366548554098367353821252842465827717591905806242809570566526461856206047719993443836432587356310975491875449779518210865110935022433598836263021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1231) = 615 := by
    apply order_two_of_list (by decide) [3, 5, 41] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1279_checks :
    let c : ℕ := (5^1279+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1279^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 160134274080021317439333780379887331574432153080759544619073476300884559279826073291563606532796217650572871488185109035919342023250609395514178383384631946845114311007212119402176501929256320211768595979543448865549571813150915212159654157921562684022714642756154155960640580454267482362075195983168861295861467443738242192265509341022899452598665654135038185593643932862609147655380660147015485355240557537747269174550969822433538102694413957667675962802855688548841121854050470421465340182404766823455831423948314658209047534071464755568980685281478847484905605586232181261808770059455475790755397109670959073571167147242989556784362163099594714281326884897850260384353710091248478986546017827399690065135819704687373205424088835094029735879195995514094995137962518933841687604968505978746383689200288058019022853855075005141082339097774447447028474429455332147161546648324777682622273763021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1279) = 639 := by
    apply order_two_of_list (by decide) [3, 3, 71] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1303_checks :
    let c : ℕ := (5^1303+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1303^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 9544746522904713001211510919325788710977563445613357104007808941655430750836495953295445831584704974327854602824754061455687405064738356799732350312747475316829342306090123617778807993486900342212235687943902544113968122789318276176432022924516360999507584736117968318500553396598546645765018223712972479811994281037941109673113187612467971599022487052383314704516168407357284286938945063770740351393256040677265475663600553419204837244416115144948718714884262594511575809362558747617324601555154730287541831967134157312455626372782275412617962675182750671202278470172416046965644959178893315241062468866763059709737726881682250308058390802120847361166887575259820245763880615904836594256521333897095326491345149558029961909299423402191980831575154990797936626551301415791612124739200233146332722258584979654492309919302165814702650254832175221862105991211851367185208001632975201763050184429933627446492513021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1303) = 651 := by
    apply order_two_of_list (by decide) [3, 7, 31] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1459_checks :
    let c : ℕ := (5^1459+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1459^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 104492489413406341837795952225199465145975489108227715124393405193432636053617396362672164378710580797632624088847200152359036991434399833105236903215464957631993053089473495133562775844054013484461925876952107450991580638347298671072741642404529483999763955382542122705608476126606813804529912374723714059307902128979395533019947323622891800805647263104960822951273717240263789136518146679892042242384100901067752759449876339642550215458463753556846060508586428038063346618775619224472152769644649272824271374330890686814756568028799722070376813271105362672617491950617232279451419476302367247970742843004833888998212524528541593552478600897450346391518274561030384436967430278923499390771797817498847317597215682690961354334174156426248736576128615363329433097820691123471317328183345152255454019020464434554348279394479987730762106741587243089033539342906794217672352894422813916348680376230213914351504240135581847221620958670571504864514576591638657571765164719634004086343288577228468246479072452833255132039388021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1459) = 486 := by
    apply order_two_of_list (by decide) [2, 3, 3, 3, 3, 3] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1489_checks :
    let c : ℕ := (5^1489+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1489^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 97316214268474226666424378962441780740372360784772518206754145392619665762053240428373370672306586799800977193608135126865503370235115134255249894424774644553654876620949707118387125287255284827632760514460604126557317225585969789952730426941560100763816344908012191490836884944333521467195742181244971285860894368010941457953254993653755449508919625640810302413323630802579027727728846184808800222709868942450501732015867102558305687698036202748162728276649888640328633243940416001223169983965018086903049959177980839102302275624870995125152928075851279005983371241593018434430863220526247516247204358693988890385453146443275356248466857613483766458479943276411280442930227405320386766243537717963426669684439602020160625068633031497009784519792176190139197835531729388489683464340255737542597594690010356301766149135753500955889100899535457686552348866040626743503243564090518202957399539863889957174197062976268909146656243755083070010426059916278959784438055678861219516343705893706966421081752006740546908266272415251781543095906575521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1489) = 744 := by
    apply order_two_of_list (by decide) [2, 2, 2, 3, 31] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1579_checks :
    let c : ℕ := (5^1579+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1579^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 78611411845642776195646236071333347798075761453468874954239671294489649029744379836984983603528529547665860884480886311974539428973216240649229242010243677417742626815658037947281163720569881617106286213551334559475428792279300899962124653160635645844662933725798693235176334879224932917574695486643544729430624863511741016524679349110869070715786628857618276753602476197190099131446052250445503970984259173474926589075643004444812635633467834898868475925987498662851376002666850916329234475156818009264129768353528208767452570886529319045156902662032177562984678571825870712832204719914752954730351033446331660148138928383342796701508879969279513277928570870856048400468358295461850082204916950743982091500188828268938917093625098894461723609222069950046247311414484535124890376172667881345027536377671689968409911706813935468055077545921419356648620555550929348051256405084116551047936125468197260454755026215354568297579454889242659459653539529438411349501429885939859266228268569398149757061552340382445711612395812492143394236578931056337278486037066906594346129185287471348904849340518315633138021 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1579) = 526 := by
    apply order_two_of_list (by decide) [2, 263] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem seed_1609_checks :
    let c : ℕ := (5^1609+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(1609^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b := by
  intro c
  have eq : c = 73212582474241756084976937688266251048143730921176145741939238546872184639558549818568847704239682804481928129196992434537540589434296116837513858461979476192726406097093632395641099401349091545777661924763894229638789586982970032805693012811835525412729879585838590967633142023556803276366270600486122751078219025872406565141565491548617436285863284820335243599119108353918510611584458733392417403854671095940216061729605313804757441983993942755151983281585852301541134717563959691980140726228075110599519469173185721754517937904716766481433904415026472474434113662527753704071235582153082783082827025508816968787590906380994987396065965266227268872716064444609031454164868495857203455832709512434883128386166718107591305946582089079973961794024398503868139638951499513466740377408143022418979123586483010992789558793244823318026100793780218210675400267868236962753586848344762391455412027862106692469450669563705630877594887175823244694297704407422255118844499705303329291034739994814758894091055114178402080770950589787348540720137703284935353776474545622798005239279277130355038539823627393351065014333774646123250325521 := by decide +kernel
  have comp : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  have ord : orderOf (2:ZMod 1609) = 201 := by
    apply order_two_of_list (by decide) [3, 67] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact ⟨by decide +kernel,comp,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,no_smooth_of_checks (by norm_num) (by decide) ord (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (no_mersenne_from_small_multipliers (by decide) (by decide +kernel))⟩



open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul two_pow_mul_pow_of_odd_primes_eq two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)

/-- Certificate for the structure of the first cofactor of a prime exponent. -/
private def SeedChecks (p : ℕ) : Prop :=
    let c : ℕ := (5^p+1)/6
    2 ≤ c ∧ ¬ c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(p^2)≠1 ∧
      ∀ r, r.Prime → r∣c → ∀ a b, r+1≠2^a*5^b

private theorem many_factors {c : ℕ} (hc : 2 ≤ c) (composite : ¬ c.Prime)
    (free : Squarefree c) : c.primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hc).mp
  intro power
  obtain ⟨q, k, hq, hk, eq⟩ := (isPrimePow_nat_iff c).mp power
  by_cases h : k = 1
  · exact composite (by simpa [← eq, h] using hq)
  · apply Nat.squarefree_iff_prime_squarefree.mp free q hq
    rw [← eq, ← pow_two]
    exact pow_dvd_pow q (by omega)

private theorem two_forced_primes {p n : ℕ} (hp : p.Prime) (hp7 : 6<p)
    (checks : SeedChecks p) (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (divides : p ∣ n.factorization 5) :
    let c : ℕ := (5^p + 1) / 6
    c ∣ n ∧ Squarefree c ∧ ∃ q r : ℕ, q ≠ r ∧ q.Prime ∧ r.Prime ∧
      q ∣ c ∧ r ∣ c ∧ q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1 := by
  intro c
  obtain ⟨cBig,cComp,cOdd,cThree,cFive,cSpecial,cSucc⟩ := checks
  have two : ¬ 2 ∣ c := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have three : ¬ 3 ∣ c := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have five : ¬ 5 ∣ c := fun h => cFive (Nat.mod_eq_zero_of_dvd h)
  have pOdd := hp.odd_of_ne_two (by omega)
  have six : 6∣1+(5:ℕ)^p := by simpa only [one_pow] using pOdd.nat_add_dvd_pow_add_pow 1 5
  have fixed : c∣1+(5:ℕ)^p := by
    change ((5:ℕ)^p+1)/6∣1+5^p
    rw [Nat.add_comm (5^p) 1]
    exact Nat.div_dvd_of_dvd six
  have lift : 1 + (5 : ℕ)^p ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp))
  have seed := fixed.trans lift
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((onlyFive 5).mpr rfl).2.2, perfect.2.ne'⟩
  have cdiv : c ∣ n := by
    have h2n : c ∣ 2 * n := by
      rw [← prod_eq_two_mul perfect]
      exact seed.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1 + z ^ n.factorization z) mem5)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr two).symm.dvd_of_dvd_mul_left h2n
  have free : Squarefree c := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp sq
    have pc : p ∣ c := (dvd_mul_right p p).trans sq
    have h2 : p ≠ 2 := fun eq => two (eq ▸ pc)
    have h5 : p ≠ 5 := fun eq => five (eq ▸ pc)
    exact h5 ((onlyFive p).mp ⟨hp, h2, by simpa [pow_two] using sq.trans cdiv⟩)
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨_, _, _, _, _, _, toS, disjoint⟩ := facts hS (hK5 _) balance
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have residue (q : ℕ) (hq : q ∈ c.primeFactors) : q % (6*p) = 1 := by
    obtain ⟨hqP, hc, _⟩ := Nat.mem_primeFactors.mp hq
    have h2 : q ≠ 2 := fun eq => two (eq ▸ hc)
    have h3 : q ≠ 3 := fun eq => three (eq ▸ hc)
    have h5 : q ≠ 5 := fun eq => five (eq ▸ hc)
    have mem := toS q hqP h2 (by simpa using h5) (hc.trans seed)
    have bad := disjoint 3 Nat.prime_three (by decide) (by decide) threes q mem
    have odd := Nat.odd_iff.mp (hqP.odd_of_ne_two h2)
    have mod3 : ¬ 3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp h).symm
    have qpos := hqP.pos
    have h2d : 2 ∣ q-1 := by omega
    have m3 : q % 3 = 1 := by
      have h0 : q % 3 ≠ 0 := fun h => mod3 (Nat.dvd_of_mod_eq_zero h)
      have h2r : q % 3 ≠ 2 := by
        intro h
        apply bad
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, h]
      have small := Nat.mod_lt q (by decide : 0 < 3)
      omega
    have h3d : 3 ∣ q-1 := by
      use q / 3
      have eq := Nat.mod_add_div q 3
      rw [m3] at eq
      omega
    have hr : 6 ∣ q-1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2d h3d
    have hpord := core_order_divides hp (by omega) hqP h2 h3 (hc.trans fixed)
    have cop : Nat.Coprime 6 p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp7)).symm
    have hbig : 6*p ∣ q-1 := cop.mul_dvd_of_dvd_of_dvd hr hpord
    have hm := ((Nat.modEq_iff_dvd' (by omega : 1≤q)).mpr hbig).symm
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<6*p by omega)] using hm
  have special : ∃ q ∈ c.primeFactors, q % (p^2) ≠ 1 := by
    by_contra! all
    have eq : c ≡ 1 [MOD (p^2)] := by
      rw [← Nat.prod_primeFactors_of_squarefree free]
      exact Nat.ModEq.prod_one (fun q hq => by
        change q % p^2 = 1 % p^2
        rw [Nat.mod_eq_of_lt (show 1<p^2 by nlinarith), all q hq])
    exact cSpecial (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (show 1<p^2 by nlinarith)] using eq)
  obtain ⟨q, hq, special⟩ := special
  have many := many_factors cBig cComp free
  obtain ⟨r, hr, ne⟩ := many.exists_ne q
  exact ⟨cdiv, free, q, r, ne.symm, (Nat.mem_primeFactors.mp hq).1,
    (Nat.mem_primeFactors.mp hr).1, Nat.dvd_of_mem_primeFactors hq,
    Nat.dvd_of_mem_primeFactors hr, residue q hq, residue r hr, special⟩


private theorem has_other_prime {p q : ℕ} (checks : SeedChecks p) (hp : q.Prime) (hq : q ∣ (5^p+1)/6) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧ s ∣ q+1 := by
  by_contra! ht
  obtain ⟨a, b, eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero q) (z := 5)
    (fun u hu h2 hd => by_contra fun h5 => ht u hu h2 h5 hd)
  exact checks.2.2.2.2.2.2 q hp hq a b eq

/-- The two cofactor primes have different odd successor factors outside 3 and 5.
All four are simple in n. In particular n has at least seven distinct prime divisors. -/
private theorem four_simple_from_checks {p n : ℕ} (hp : p.Prime) (hp7 : 6<p)
    (checks : SeedChecks p) (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) (hd : p ∣ n.factorization 5) :
    7 ≤ n.primeFactors.card ∧
    ∃ q r s t : ℕ, q ≠ r ∧ s ≠ t ∧ q ∣ (5^p+1)/6 ∧ r ∣ (5^p+1)/6 ∧
      q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
      ({q,r,s,t} : Finset ℕ).card = 4 ∧
      ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
  obtain ⟨cn, _, q, r, qr, qp, rp, qc, rc, qm, rm, special⟩ := two_forced_primes hp hp7 checks hn hs ho hd
  obtain ⟨s, sp, s2, s5, sq⟩ := has_other_prime checks qp qc
  obtain ⟨t, tp, t2, t5, tr⟩ := has_other_prime checks rp rc
  let S := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({5} : Finset ℕ))
  obtain ⟨hS, _, balance⟩ := setup hn hs
  obtain ⟨child, _, exclusive, _, _, _, feed, separate⟩ := facts hS (hK5 _) balance
  have lift : 1 + (5:ℕ)^p ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  have six : 6∣1+(5:ℕ)^p := by
    simpa only [one_pow] using (hp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 1 5
  have fixed : (5^p+1)/6 ∣ 1+(5:ℕ)^p := by
    rw [Nat.add_comm (5^p) 1]
    exact Nat.div_dvd_of_dvd six
  have seed := fixed.trans lift
  have two : ¬2 ∣ ((5^p+1)/6 : ℕ) := fun h => by
    have m := Nat.mod_eq_zero_of_dvd h
    have o := checks.2.2.1
    omega
  have three : ¬3 ∣ ((5^p+1)/6 : ℕ) := fun h => by
    have m := Nat.mod_eq_zero_of_dvd h
    have o := checks.2.2.2.1
    omega
  have five : ¬5 ∣ ((5^p+1)/6 : ℕ) := fun h =>
    checks.2.2.2.2.1 (Nat.mod_eq_zero_of_dvd h)
  have nq (u : ℕ) (hit : u ∣ (5^p+1)/6) (z : ℕ) (excluded : ¬ z ∣ (5^p+1)/6) : u ≠ z :=
    fun h => excluded (h ▸ hit)
  have q2 := nq q qc 2 two
  have r2 := nq r rc 2 two
  have q5 := nq q qc 5 five
  have r5 := nq r rc 5 five
  have q3 := nq q qc 3 three
  have r3 := nq r rc 3 three
  have qS : q ∈ S := feed q qp q2 (by simpa using q5) (qc.trans seed)
  have rS : r ∈ S := feed r rp r2 (by simpa using r5) (rc.trans seed)
  have sS : s ∈ S := child s sp s2 (by simpa using s5) q qS sq
  have tS : t ∈ S := child t tp t2 (by simpa using t5) r rS tr
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have threeS : 3 ∈ S := feed 3 Nat.prime_three (by decide) (by decide) threes
  have s3 : s ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes q qS (h ▸ sq)
  have t3 : t ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes r rS (h ▸ tr)
  have st : s ≠ t := fun h => qr (exclusive s sp s2 (by simpa using s5) q qS r rS sq (h ▸ tr))
  have qs : q ≠ s := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) q qS (h ▸ sq)
  have qt : q ≠ t := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) r rS (h ▸ tr)
  have rs : r ≠ s := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) q qS (h ▸ sq)
  have rt : r ≠ t := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) r rS (h ▸ tr)
  have member {u : ℕ} (uS : u ∈ S) : u ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp uS).1).2
  have four : ({q,r,s,t} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, qr, qs, qt, rs, rt, st]
  have simple {u : ℕ} (uS : u ∈ S) (u3 : u ≠ 3) :
      u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    obtain ⟨prime, divisor, _⟩ := Nat.mem_primeFactors.mp (member uS)
    have u2 := (hS u uS).2
    have u5 : u ≠ 5 := by simpa using (Finset.mem_filter.mp uS).2
    exact ⟨prime, divisor, fun h => u5 ((hs u).mp ⟨prime,u2,h⟩), u2, u3, u5⟩
  have all : ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    intro u mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h | h
    · exact h ▸ simple qS q3
    · exact h ▸ simple rS r3
    · exact h ▸ simple sS s3
    · exact h ▸ simple tS t3
  have five_n : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((hs 5).mpr rfl).2.2
  have small : ({2,3,5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩)
        (And.intro (member threeS) (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), five_n, hn.2.ne'⟩))
  have subset : ({q,r,s,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro u mem
    exact Nat.mem_primeFactors.mpr ⟨(all u mem).1, (all u mem).2.1, hn.2.ne'⟩
  have dis : Disjoint ({q,r,s,t} : Finset ℕ) {2,3,5} := by
    apply Finset.disjoint_left.mpr
    intro u mem
    obtain ⟨_, _, _, u2, u3, u5⟩ := all u mem
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro u2 (And.intro u3 u5)
  have lower := Finset.card_le_card (Finset.union_subset subset small)
  rw [Finset.card_union_of_disjoint dis, four, show ({2,3,5} : Finset ℕ).card = 3 by decide] at lower
  exact ⟨lower, q,r,s,t, qr,st,qc,rc,qm,rm,special,sq,tr,four,all⟩


private def reinforcedExponents : List ℕ := [907, 937, 991, 1009, 1021, 1039, 1051, 1171, 1213, 1231, 1279, 1303, 1459, 1489, 1579, 1609]

private theorem remaining_checked {p : ℕ} (hp : p ∈ reinforcedExponents) : SeedChecks p := by
  simp only [reinforcedExponents,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_907_checks
  · exact seed_937_checks
  · exact seed_991_checks
  · exact seed_1009_checks
  · exact seed_1021_checks
  · exact seed_1039_checks
  · exact seed_1051_checks
  · exact seed_1171_checks
  · exact seed_1213_checks
  · exact seed_1231_checks
  · exact seed_1279_checks
  · exact seed_1303_checks
  · exact seed_1459_checks
  · exact seed_1489_checks
  · exact seed_1579_checks
  · exact seed_1609_checks

/-- The four distinct simple primes forced by the first cofactor. -/
private def coreSupport (p n : ℕ) : Prop :=
  7 ≤ n.primeFactors.card ∧
  ∃ q r s t : ℕ, q ≠ r ∧ s ≠ t ∧ q ∣ (5^p+1)/6 ∧ r ∣ (5^p+1)/6 ∧
    q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
    ({q,r,s,t} : Finset ℕ).card = 4 ∧
    ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬u^2∣n ∧ u≠2 ∧ u≠3 ∧ u≠5

/-- The finite table forces four distinct simple primes and the three primes 2, 3 and 5. -/
theorem verified_core_support {p n : ℕ} (hp : p.Prime) (hp7 : 6<p)
    (listed : p ∈ reinforcedExponents) (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2∣n ↔ q=5)
    (oddExp : Odd (n.factorization 5)) (divides : p∣n.factorization 5) : coreSupport p n :=
  four_simple_from_checks hp hp7 (remaining_checked listed) perfect onlyFive oddExp divides

private def bounded (bases : ℕ → ℕ → Prop) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 859 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5 ∧ bases n p) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- Surviving prime bases in the finite range. -/
def H1 : Prop := bounded (fun n p => p ∈ remainingExponents ∧
  (p ∈ reinforcedExponents → coreSupport p n))

/-- Prime bases beyond the finite range. -/
def H2 : Prop := bounded (fun _ p => 3000 < p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1.H2 := by
  rintro ⟨A, finite⟩ ⟨B, tail⟩
  refine ⟨max A B, ?_⟩
  rintro n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq⟩ evenA avoid
  by_cases large : 3000 < p
  · exact (tail n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq,large⟩ evenA avoid).trans
      (le_max_right A B)
  let i : Fin 357 := ⟨(p-859)/6, by omega⟩
  have same : 859+6*i.val=p := by dsimp [i]; omega
  have cases := cover i
  dsimp only at cases
  rw [same] at cases
  have oddExp : Odd (n.factorization 5) := eq ▸ (hp.odd_of_ne_two (by omega)).pow
  have divExp : p ∣ n.factorization 5 := eq ▸ dvd_pow_self p hk.ne'
  rcases cases hp with excluded | remains
  · exact (excluded_not_dvd perfect onlyFive oddExp excluded divExp).elim
  · have structureGiven (checked : p ∈ reinforcedExponents) :=
      verified_core_support hp (by omega) checked perfect onlyFive oddExp divExp
    exact (finite n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq,remains,structureGiven⟩ evenA avoid).trans
      (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1
