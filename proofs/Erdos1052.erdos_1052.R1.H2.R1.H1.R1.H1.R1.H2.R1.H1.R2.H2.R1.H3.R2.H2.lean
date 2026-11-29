import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R2.H2: if `3 ^ 11` is the only odd non-squarefree component of a unitary perfect
number `n` and `5 ∣ n`, then one of 19, 29, 79 divides n.

Every prime `c ≥ 5` of `n` divides `r + 1` for at most one other prime `r` of `n`, every prime `c ≥ 5` of `r + 1`
divides `n`, and at most `3 ^ 11` divides the product of the `r + 1`. With weights `lam c` for the primes and `M` for
the prime 3 (a dual certificate of the resulting linear programme: a table up to `C`, then `1.01 / c`), these facts
bound the product of the `1 + 1 / r` strictly below the value which the equation requires.
The equation and its `facts` are theorems of the imported reductions.
-/

namespace OMA.P_E1052_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow two_pow_of_no_odd_prime)

def C : ℕ := 8000
def M : ℕ := 8681716
def X0 : ℕ := 13
def L5 : ℕ := 7419503
def DS : ℕ := 213865363
def TOT : ℕ := 283038324
noncomputable def EB : ℝ := 13271693 / 10000000
def forb : List ℕ := [19, 29, 79]

/-- Rows `(r, l, y, d)`: an admissible prime, its weight, a power of 3 in `r + 1`, its slack. -/
def tab : List (ℕ × ℕ × ℕ × ℕ) := [
  (5, 7419503, 1, 0), (7, 0, 0, 0), (11, 21349751, 1, 99820552), (17, 0, 2, 0),
  (23, 3546589, 1, 37439050), (31, 17984369, 0, 49738926), (43, 251220, 0, 1893156), (47, 1547490, 1, 13920839),
  (53, 7351863, 3, 0), (59, 251220, 1, 957952), (61, 2283974, 0, 560878), (67, 0, 0, 0),
  (71, 3695125, 2, 318411), (83, 0, 1, 0), (89, 11235956, 2, 0), (107, 9345795, 3, 0),
  (109, 9174312, 0, 0), (127, 251220, 0, 8094480), (131, 7633588, 1, 0), (137, 4856443, 1, 0),
  (179, 5586593, 2, 0), (191, 3391947, 1, 0), (197, 5076143, 2, 0), (211, 2623702, 0, 0),
  (229, 4541485, 0, 0), (239, 4184101, 1, 0), (257, 3891051, 1, 0), (263, 3802282, 1, 0),
  (269, 3717473, 3, 0), (281, 3558719, 1, 0), (283, 251220, 0, 83443), (317, 3154575, 1, 0),
  (331, 0, 0, 0), (353, 2832862, 1, 0), (359, 2785516, 2, 0), (367, 1595113, 0, 769618),
  (383, 2610967, 1, 0), (421, 251220, 0, 1), (431, 2320186, 3, 0), (439, 2369021, 0, 0),
  (457, 2100657, 0, 0), (479, 2087683, 1, 0), (487, 251220, 0, 18531), (523, 1912046, 0, 0),
  (547, 1901280, 0, 0), (557, 1795333, 2, 0), (563, 1776199, 1, 0), (593, 1686341, 3, 0),
  (619, 1680130, 0, 0), (641, 1560063, 1, 0), (647, 1545596, 4, 0), (653, 1531394, 1, 0),
  (659, 1517451, 1, 0), (661, 0, 0, 0), (709, 1410438, 0, 0), (719, 1390821, 2, 0),
  (733, 251220, 0, 19435), (743, 1345896, 1, 0), (751, 303337, 0, 86520), (761, 1314061, 1, 0),
  (773, 1293662, 2, 0), (787, 1270649, 0, 0), (809, 1236094, 4, 0), (821, 1218027, 1, 0),
  (827, 1209190, 2, 0), (859, 1164145, 0, 0), (863, 1158749, 3, 0), (877, 1140251, 0, 0),
  (919, 1088140, 0, 0), (929, 1076427, 1, 0), (953, 1049318, 2, 0), (971, 1029867, 5, 0),
  (991, 1009082, 0, 0), (1031, 969933, 1, 0), (1033, 968055, 0, 0), (1051, 951475, 0, 0),
  (1061, 942508, 2, 0), (1069, 972872, 0, 0), (1093, 878317, 0, 0), (1097, 911578, 2, 0),
  (1103, 906619, 1, 0), (1123, 890472, 0, 0), (1151, 868810, 2, 0), (1181, 846741, 1, 0),
  (1187, 842460, 3, 0), (1237, 808408, 0, 0), (1277, 783086, 2, 0), (1279, 813136, 0, 0),
  (1283, 779424, 1, 0), (1289, 775796, 1, 0), (1297, 801851, 0, 0), (1307, 765111, 1, 0),
  (1319, 758151, 1, 0), (1373, 728333, 1, 0), (1409, 709724, 1, 0), (1423, 702741, 0, 0),
  (1433, 697837, 1, 0), (1439, 694928, 2, 0), (1471, 679810, 0, 0), (1487, 672495, 1, 0),
  (1523, 656599, 1, 0), (1531, 679295, 0, 0), (1571, 636538, 1, 0), (1583, 631712, 2, 0),
  (1601, 624610, 2, 0), (1613, 619963, 1, 0), (1619, 617666, 4, 0), (1697, 589276, 1, 0),
  (1723, 580384, 0, 0), (1753, 547633, 0, 0), (1759, 591246, 0, 0), (1789, 558972, 0, 0),
  (1831, 546150, 0, 0), (1879, 532198, 0, 0), (1901, 526039, 1, 0), (1907, 524384, 2, 0),
  (1951, 512558, 0, 0), (1979, 505306, 2, 0), (2063, 484731, 1, 0), (2069, 483326, 2, 0),
  (2111, 473710, 1, 0), (2129, 469705, 1, 0), (2137, 486418, 0, 0), (2153, 464469, 1, 0),
  (2161, 462749, 0, 0), (2179, 477284, 0, 0), (2207, 453104, 1, 0), (2251, 444248, 0, 0),
  (2297, 435351, 1, 0), (2357, 424269, 2, 0), (2371, 421763, 0, 0), (2389, 418586, 0, 0),
  (2437, 410341, 0, 0), (2473, 388193, 0, 0), (2531, 395101, 1, 0), (2539, 409611, 0, 0),
  (2543, 393237, 1, 0), (2557, 406522, 0, 0), (2579, 387748, 1, 0), (2591, 385952, 4, 0),
  (2593, 370228, 0, 0), (2633, 379795, 1, 0), (2683, 372718, 0, 0), (2689, 371886, 0, 0),
  (2713, 368596, 0, 0), (2741, 364831, 1, 0), (2789, 358552, 2, 0), (2819, 354736, 1, 0),
  (2837, 352486, 1, 0), (2851, 364785, 0, 0), (2861, 349529, 3, 0), (2879, 347343, 2, 0),
  (2927, 341647, 1, 0), (2969, 336814, 3, 0), (2971, 336588, 0, 0), (3061, 339587, 0, 0),
  (3083, 324360, 1, 0), (3137, 318776, 1, 0), (3167, 315757, 2, 0), (3169, 328180, 0, 0),
  (3203, 312208, 2, 0), (3209, 311624, 1, 0), (3221, 310463, 2, 0), (3307, 302389, 0, 0),
  (3347, 298776, 3, 0), (3371, 296648, 1, 0), (3391, 306695, 0, 0), (3407, 293514, 1, 0),
  (3511, 284820, 0, 0), (3517, 272960, 0, 0), (3529, 294702, 0, 0), (3539, 282566, 1, 0),
  (3557, 281136, 1, 0), (3559, 280978, 0, 0), (3659, 273299, 1, 0), (3719, 268890, 1, 0),
  (3797, 263366, 2, 0), (3803, 262951, 1, 0), (3823, 261575, 0, 0), (3833, 260893, 3, 0),
  (3851, 259673, 2, 0), (3881, 257666, 1, 0), (3917, 255298, 1, 0), (3923, 254907, 2, 0),
  (3929, 254518, 1, 0), (3967, 262163, 0, 0), (4091, 245693, 1, 0), (4093, 245573, 0, 0),
  (4111, 244497, 0, 0), (4127, 243549, 1, 0), (4139, 242843, 2, 0), (4201, 239259, 0, 0),
  (4219, 238238, 0, 0), (4229, 237674, 2, 0), (4243, 236890, 0, 0), (4253, 236333, 1, 0),
  (4259, 236000, 1, 0), (4271, 235337, 1, 0), (4273, 235227, 0, 0), (4357, 230691, 0, 0),
  (4373, 229847, 7, 0), (4391, 228905, 2, 0), (4397, 228592, 1, 0), (4457, 225515, 1, 0),
  (4463, 225212, 2, 0), (4583, 219314, 1, 0), (4603, 218361, 0, 0), (4637, 216760, 1, 0),
  (4643, 216480, 3, 0), (4663, 215551, 0, 0), (4721, 212903, 1, 0), (4723, 212813, 0, 0),
  (4729, 212542, 0, 0), (4733, 212363, 2, 0), (4751, 211558, 3, 0), (4789, 209879, 0, 0),
  (4931, 203835, 2, 0), (4951, 203011, 0, 0), (4967, 202357, 3, 0), (5021, 200181, 4, 0),
  (5051, 198992, 1, 0), (5059, 198677, 0, 0), (5077, 197973, 0, 0), (5087, 197583, 1, 0),
  (5107, 196809, 0, 0), (5113, 196579, 0, 0), (5119, 196348, 0, 0), (5153, 195052, 1, 0),
  (5171, 194373, 1, 0), (5227, 192291, 0, 0), (5231, 192144, 1, 0), (5261, 191048, 1, 0),
  (5279, 190396, 1, 0), (5309, 189321, 2, 0), (5479, 183446, 0, 0), (5483, 183312, 1, 0),
  (5503, 182646, 0, 113129), (5519, 182116, 1, 0), (5569, 180481, 0, 0), (5573, 180351, 1, 0),
  (5639, 178240, 1, 0), (5647, 177988, 0, 0), (5653, 177799, 0, 0), (5659, 177610, 0, 0),
  (5701, 176302, 0, 0), (5717, 175808, 1, 0), (5743, 175012, 0, 0), (5827, 172489, 0, 0),
  (5843, 172017, 1, 0), (5939, 169236, 3, 0), (6007, 167320, 0, 30442), (6091, 165013, 0, 0),
  (6121, 164204, 0, 0), (6143, 163616, 1, 0), (6197, 162190, 1, 0), (6203, 162033, 1, 0),
  (6247, 160892, 0, 0), (6287, 159868, 1, 0), (6301, 159513, 0, 0), (6311, 159260, 1, 0),
  (6329, 158807, 1, 0), (6337, 158606, 0, 0), (6353, 158207, 2, 0), (6359, 158058, 1, 0),
  (6389, 157315, 2, 0), (6451, 155803, 0, 0), (6469, 155370, 0, 0), (6529, 153942, 0, 0),
  (6563, 153144, 1, 0), (6571, 152958, 0, 0), (6581, 152725, 1, 0), (6673, 150620, 0, 0),
  (6709, 149811, 0, 0), (6737, 149189, 1, 0), (6781, 148221, 0, 0), (6791, 148002, 1, 0),
  (6857, 146578, 3, 0), (6869, 146322, 1, 0), (6871, 146279, 0, 0), (6911, 145432, 3, 0),
  (7039, 142788, 0, 0), (7057, 142423, 0, 0), (7079, 141981, 1, 0), (7121, 141143, 1, 0),
  (7127, 141024, 4, 0), (7129, 140985, 0, 0), (7159, 140394, 0, 0), (7193, 139730, 1, 0),
  (7351, 136727, 0, 0), (7451, 134892, 4, 0), (7577, 132649, 2, 0), (7589, 132439, 1, 0),
  (7603, 132195, 0, 0), (7607, 132125, 1, 0), (7639, 131572, 0, 0), (7673, 130988, 1, 0),
  (7691, 130682, 1, 0), (7703, 130479, 2, 0), (7757, 129570, 2, 0), (7841, 128182, 1, 0),
  (7873, 127661, 0, 0), (7879, 127564, 0, 0), (7901, 127208, 2, 0), (7907, 127112, 1, 0),
  (7919, 126919, 2, 0), (7927, 126791, 0, 0), (7933, 126695, 0, 0)]

/-- Rows `(r, c)`: `r` is not admissible because of the prime factor `c` of `r + 1`. -/
def wit : List (ℕ × ℕ) := [
  (13, 7), (37, 19), (41, 7), (73, 37), (97, 7), (101, 17), (103, 13), (113, 19), (139, 7), (149, 5),
  (151, 19), (157, 79), (163, 41), (167, 7), (173, 29), (181, 7), (193, 97), (199, 5), (223, 7), (227, 19),
  (233, 13), (241, 11), (251, 7), (271, 17), (277, 139), (293, 7), (307, 7), (311, 13), (313, 157), (337, 13),
  (347, 29), (349, 5), (373, 17), (379, 19), (389, 13), (397, 199), (401, 67), (409, 41), (419, 7), (433, 7),
  (443, 37), (449, 5), (461, 7), (463, 29), (467, 13), (491, 41), (499, 5), (503, 7), (509, 17), (521, 29),
  (541, 271), (569, 19), (571, 13), (577, 17), (587, 7), (599, 5), (601, 7), (607, 19), (613, 307), (617, 103),
  (631, 79), (643, 7), (673, 337), (677, 113), (683, 19), (691, 173), (701, 13), (727, 7), (739, 37), (757, 379),
  (769, 7), (797, 7), (811, 7), (823, 103), (829, 83), (839, 7), (853, 7), (857, 13), (881, 7), (883, 13),
  (887, 37), (907, 227), (911, 19), (937, 7), (941, 157), (947, 79), (967, 11), (977, 163), (983, 41), (997, 499),
  (1009, 101), (1013, 13), (1019, 17), (1021, 7), (1039, 13), (1049, 5), (1063, 7), (1087, 17), (1091, 7), (1109, 37),
  (1117, 13), (1129, 113), (1153, 577), (1163, 97), (1171, 293), (1193, 199), (1201, 601), (1213, 607), (1217, 7), (1223, 17),
  (1229, 41), (1231, 7), (1249, 5), (1259, 7), (1291, 17), (1301, 7), (1303, 163), (1321, 661), (1327, 83), (1361, 227),
  (1367, 19), (1381, 691), (1399, 5), (1427, 7), (1429, 13), (1447, 181), (1451, 11), (1453, 727), (1459, 73), (1481, 13),
  (1483, 7), (1489, 149), (1493, 83), (1499, 5), (1511, 7), (1543, 193), (1549, 5), (1553, 7), (1559, 13), (1567, 7),
  (1579, 79), (1597, 17), (1607, 67), (1609, 7), (1621, 811), (1627, 37), (1637, 7), (1657, 829), (1663, 13), (1667, 139),
  (1669, 167), (1693, 7), (1699, 5), (1709, 19), (1721, 7), (1733, 17), (1741, 13), (1747, 19), (1777, 7), (1783, 223),
  (1787, 149), (1801, 17), (1811, 151), (1823, 19), (1847, 7), (1861, 7), (1867, 467), (1871, 13), (1873, 937), (1877, 313),
  (1889, 7), (1913, 29), (1931, 7), (1933, 967), (1949, 5), (1973, 7), (1987, 7), (1993, 997), (1997, 37), (1999, 5),
  (2003, 167), (2011, 503), (2017, 1009), (2027, 13), (2029, 7), (2039, 17), (2053, 13), (2081, 347), (2083, 521), (2087, 29),
  (2089, 19), (2099, 5), (2113, 7), (2131, 13), (2141, 7), (2143, 67), (2203, 19), (2213, 41), (2221, 101), (2237, 373),
  (2239, 7), (2243, 17), (2267, 7), (2269, 227), (2273, 379), (2281, 7), (2287, 13), (2293, 37), (2309, 7), (2311, 17),
  (2333, 389), (2339, 13), (2341, 1171), (2347, 587), (2351, 7), (2377, 29), (2381, 397), (2383, 149), (2393, 7), (2399, 5),
  (2411, 67), (2417, 13), (2423, 101), (2441, 37), (2447, 17), (2459, 41), (2467, 617), (2477, 7), (2503, 313), (2521, 13),
  (2549, 5), (2551, 29), (2609, 29), (2617, 7), (2621, 19), (2647, 331), (2657, 443), (2659, 7), (2663, 37), (2671, 167),
  (2677, 13), (2687, 7), (2693, 449), (2699, 5), (2707, 677), (2711, 113), (2719, 17), (2729, 7), (2731, 683), (2749, 5),
  (2753, 17), (2767, 173), (2777, 463), (2791, 349), (2797, 1399), (2801, 467), (2803, 701), (2833, 13), (2843, 79), (2857, 1429),
  (2887, 19), (2897, 7), (2903, 11), (2909, 97), (2917, 1459), (2939, 7), (2953, 7), (2957, 17), (2963, 13), (2999, 5),
  (3001, 19), (3011, 251), (3019, 151), (3023, 7), (3037, 7), (3041, 13), (3049, 5), (3067, 13), (3079, 7), (3089, 103),
  (3109, 311), (3119, 13), (3121, 7), (3163, 7), (3181, 37), (3187, 797), (3191, 7), (3217, 1609), (3229, 17), (3251, 271),
  (3253, 1627), (3257, 181), (3259, 163), (3271, 409), (3299, 5), (3301, 13), (3313, 1657), (3319, 83), (3323, 277), (3329, 37),
  (3331, 7), (3343, 19), (3359, 7), (3361, 41), (3373, 7), (3389, 113), (3413, 569), (3433, 17), (3449, 5), (3457, 7),
  (3461, 577), (3463, 433), (3467, 17), (3469, 347), (3491, 97), (3499, 5), (3527, 7), (3533, 19), (3541, 7), (3547, 887),
  (3571, 19), (3581, 199), (3583, 7), (3593, 599), (3607, 41), (3613, 13), (3617, 67), (3623, 151), (3631, 227), (3637, 17),
  (3643, 911), (3671, 17), (3673, 167), (3677, 613), (3691, 13), (3697, 43), (3701, 617), (3709, 7), (3727, 233), (3733, 1867),
  (3739, 17), (3761, 19), (3767, 157), (3769, 13), (3779, 7), (3793, 7), (3821, 7), (3847, 13), (3853, 41), (3863, 7),
  (3877, 7), (3889, 389), (3907, 977), (3911, 163), (3919, 7), (3931, 983), (3943, 17), (3947, 7), (3989, 7), (4001, 29),
  (4003, 7), (4007, 167), (4013, 223), (4019, 67), (4021, 2011), (4027, 19), (4049, 5), (4051, 1013), (4057, 2029), (4073, 7),
  (4079, 17), (4099, 5), (4129, 7), (4133, 13), (4153, 67), (4157, 7), (4159, 13), (4177, 2089), (4211, 13), (4217, 19),
  (4231, 23), (4241, 7), (4261, 2131), (4283, 7), (4289, 13), (4297, 7), (4327, 541), (4337, 241), (4339, 7), (4349, 5),
  (4363, 1091), (4409, 7), (4421, 67), (4423, 7), (4441, 2221), (4447, 139), (4451, 7), (4481, 83), (4483, 19), (4493, 7),
  (4507, 7), (4513, 37), (4517, 251), (4519, 113), (4523, 13), (4547, 379), (4549, 5), (4561, 2281), (4567, 571), (4591, 7),
  (4597, 11), (4621, 2311), (4639, 29), (4649, 5), (4651, 1163), (4657, 17), (4673, 19), (4679, 13), (4691, 17), (4703, 7),
  (4759, 7), (4783, 13), (4787, 7), (4793, 17), (4799, 5), (4801, 7), (4813, 29), (4817, 73), (4831, 151), (4861, 13),
  (4871, 7), (4877, 271), (4889, 163), (4903, 613), (4909, 491), (4919, 41), (4933, 2467), (4937, 823), (4943, 103), (4957, 37),
  (4969, 7), (4973, 829), (4987, 29), (4993, 227), (4999, 5), (5003, 139), (5009, 167), (5011, 7), (5023, 157), (5039, 7),
  (5081, 7), (5099, 5), (5101, 2551), (5147, 13), (5167, 17), (5179, 7), (5189, 173), (5197, 113), (5209, 521), (5233, 2617),
  (5237, 97), (5273, 293), (5281, 19), (5297, 883), (5303, 13), (5323, 11), (5333, 7), (5347, 7), (5351, 223), (5381, 13),
  (5387, 449), (5393, 29), (5399, 5), (5407, 13), (5413, 2707), (5417, 7), (5419, 271), (5431, 7), (5437, 2719), (5441, 907),
  (5443, 1361), (5449, 5), (5471, 19), (5477, 83), (5501, 7), (5507, 17), (5521, 251), (5527, 691), (5531, 461), (5557, 7),
  (5563, 13), (5581, 2791), (5591, 233), (5623, 19), (5641, 7), (5651, 157), (5657, 41), (5669, 7), (5683, 7), (5689, 569),
  (5693, 13), (5711, 7), (5737, 19), (5741, 29), (5749, 5), (5779, 17), (5783, 241), (5791, 181), (5801, 967), (5807, 11),
  (5813, 17), (5821, 41), (5839, 73), (5849, 5), (5851, 7), (5857, 29), (5861, 977), (5867, 163), (5869, 587), (5879, 7),
  (5881, 17), (5897, 983), (5903, 41), (5923, 1481), (5927, 13), (5953, 13), (5981, 997), (5987, 499), (6011, 167), (6029, 67),
  (6037, 3019), (6043, 1511), (6047, 7), (6053, 1009), (6067, 37), (6073, 3037), (6079, 19), (6089, 7), (6101, 113), (6113, 1019),
  (6131, 7), (6133, 3067), (6151, 769), (6163, 67), (6173, 7), (6199, 5), (6211, 1553), (6217, 3109), (6221, 17), (6229, 7),
  (6257, 7), (6263, 29), (6269, 19), (6271, 7), (6277, 73), (6299, 5), (6317, 13), (6323, 17), (6343, 13), (6361, 3181),
  (6367, 199), (6373, 3187), (6379, 29), (6397, 7), (6421, 13), (6427, 1607), (6449, 5), (6473, 13), (6481, 7), (6491, 541),
  (6521, 1087), (6547, 1637), (6551, 7), (6553, 29), (6569, 73), (6577, 13), (6599, 5), (6607, 7), (6619, 331), (6637, 3319),
  (6653, 1109), (6659, 37), (6661, 3331), (6679, 167), (6689, 223), (6691, 7), (6701, 1117), (6703, 419), (6719, 7), (6733, 7),
  (6761, 7), (6763, 19), (6779, 113), (6793, 79), (6803, 7), (6823, 853), (6827, 569), (6829, 683), (6833, 17), (6841, 311),
  (6863, 13), (6883, 1721), (6899, 5), (6907, 157), (6917, 1153), (6947, 193), (6949, 5), (6959, 29), (6961, 59), (6967, 13),
  (6971, 7), (6977, 1163), (6983, 97), (6991, 19), (6997, 3499), (7001, 389), (7013, 7), (7019, 13), (7027, 7), (7043, 587),
  (7069, 7), (7103, 37), (7109, 79), (7151, 149), (7177, 37), (7187, 599), (7207, 17), (7211, 601), (7213, 3607), (7219, 19),
  (7229, 241), (7237, 7), (7243, 1811), (7247, 151), (7253, 13), (7283, 607), (7297, 41), (7307, 7), (7309, 17), (7321, 7),
  (7331, 13), (7333, 19), (7349, 5), (7369, 67), (7393, 3697), (7411, 17), (7417, 3709), (7433, 7), (7457, 113), (7459, 373),
  (7477, 3739), (7481, 29), (7487, 13), (7489, 7), (7499, 5), (7507, 1877), (7517, 7), (7523, 19), (7529, 251), (7537, 3769),
  (7541, 419), (7547, 17), (7549, 5), (7559, 7), (7561, 19), (7573, 7), (7583, 79), (7591, 13), (7621, 37), (7643, 7),
  (7649, 5), (7669, 13), (7681, 167), (7687, 31), (7699, 5), (7717, 17), (7723, 1931), (7727, 7), (7741, 7), (7753, 3877),
  (7759, 97), (7789, 19), (7793, 433), (7817, 1303), (7823, 163), (7829, 29), (7853, 7), (7867, 7), (7877, 13), (7883, 73),
  (7937, 7), (7949, 5), (7951, 7), (7963, 181), (7993, 7)]

def F : List ℕ := [5, 7, 17, 67, 83, 331, 661]

def W (r : ℕ) : ℕ := (10 ^ 9 * (2 * r ^ 2 - r + 1)) / (2 * r ^ 3) + 1

def keys : List ℕ := tab.map (fun e => e.1)

def lamT (c : ℕ) : ℕ := ((tab.find? (fun e => e.1 == c)).map (fun e => e.2.1)).getD 0

def delT (c : ℕ) : ℕ := ((tab.find? (fun e => e.1 == c)).map (fun e => e.2.2.2)).getD 0

def rowS (r : ℕ) : ℕ := ((keys.filter (fun c => (r + 1) % c == 0)).map lamT).sum

def comp (r : ℕ) : Bool := (List.range' 2 88).any (fun d => decide (d < r) && r % d == 0)

def owned (c r : ℕ) : Bool := c == 67 || c == 661 || (c == 7 && r != 83) || (c == 17 && r != 67) ||
  (c == 83 && r != 331) || (c == 331 && r != 661)

theorem chk1 : (tab.all fun e => F.contains e.1 || (decide (W e.1 + e.2.1 ≤ rowS e.1 + M * e.2.2.1 + e.2.2.2)
    && (e.1 + 1) % 3 ^ e.2.2.1 == 0)) = true := by decide +kernel

theorem chk2 : (tab.all fun e => decide (5 ≤ e.1) && decide (e.1 ≤ C) && !comp e.1 &&
    (([7, 17, 83, 331, 67, 661] : List ℕ).contains e.1 ||
      decide (201 * 10 ^ 9 ≤ e.2.1 * 100 * max (C + 1) (2 * e.1 - 1)))
    && lamT e.1 == e.2.1 && delT e.1 == e.2.2.2) = true := by decide +kernel

theorem chk3 : (wit.all fun e => decide (5 ≤ e.2) && decide (e.2 < e.1) && decide (e.1 ≤ C) && !comp e.2 &&
    (e.1 + 1) % e.2 == 0 && (!keys.contains e.2 || (e.1 + 1) % (e.2 * e.2) == 0 || owned e.2 e.1)) = true := by
  decide +kernel

theorem chk4 : ((List.range (C + 1)).all fun r => decide (r < 5) || comp r || keys.contains r ||
    forb.contains r || wit.any (fun e => e.1 == r)) = true := by decide +kernel

theorem chk5 : keys.Nodup := by decide +kernel

theorem prime_of_comp {c : ℕ} (h5 : 5 ≤ c) (hC : c ≤ C) (h : comp c = false) : c.Prime := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega) hn
  have h2 := (Nat.minFac_prime (n := c) (by omega)).two_le
  have hC' : c ≤ 8000 := hC.trans (by decide)
  have hlt : c.minFac < 90 := by nlinarith
  have hlt' : c.minFac < c := (Nat.not_prime_iff_minFac_lt (by omega)).mp hn
  have : comp c = true := by
    unfold comp
    rw [List.any_eq_true]
    refine ⟨c.minFac, ?_, ?_⟩
    · rw [List.mem_range'_1]; omega
    · simp [hlt', Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd c)]
  simp [h] at this

theorem not_prime_of_comp {r : ℕ} (h : comp r = true) : ¬ r.Prime := by
  unfold comp at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, hd'⟩ := h
  rw [List.mem_range'_1] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd'
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd'.2) with h | h <;> omega

theorem log_le_W {r : ℕ} (hr : 5 ≤ r) : 10 ^ 9 * Real.log (1 + 1 / (r : ℝ)) ≤ (W r : ℝ) := by
  have hr' : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  have h1 : Real.log (1 + 1 / (r : ℝ)) ≤ (2 * (r : ℝ) ^ 2 - r + 1) / (2 * r ^ 3) := by
    have e : (2 * (r : ℝ) ^ 2 - r + 1) / (2 * r ^ 3) = 1 / r - (1 / r) ^ 2 / 2 + (1 / r) ^ 3 / 2 := by
      field_simp
    rw [e]
    have hx0 : (0 : ℝ) < 1 / r := by positivity
    have hx1 : (1 : ℝ) / r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hr'
    generalize (1 : ℝ) / r = x at hx0 hx1 ⊢
    have hw : 0 ≤ x - x ^ 2 / 2 + x ^ 3 / 2 := by nlinarith [pow_pos hx0 3]
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hw)
    have h4 : 0 ≤ x ^ 4 * (5 / 4 - x / 2 + x ^ 2 / 4) / 2 := by
      have : 0 ≤ 5 / 4 - x / 2 + x ^ 2 / 4 := by nlinarith [sq_nonneg x]
      positivity
    nlinarith [h4]
  have h2 : (10 ^ 9 * (2 * (r : ℝ) ^ 2 - r + 1)) / (2 * r ^ 3) ≤ (W r : ℝ) := by
    have hsub : r ≤ 2 * r ^ 2 := by nlinarith
    have hp : 0 < 2 * r ^ 3 := by positivity
    have h3 : 10 ^ 9 * (2 * r ^ 2 - r + 1) ≤ W r * (2 * r ^ 3) := by
      unfold W
      have := Nat.lt_div_mul_add hp (a := 10 ^ 9 * (2 * r ^ 2 - r + 1))
      rw [add_mul, one_mul]
      exact this.le
    rw [div_le_iff₀ (by positivity)]
    have h4 : ((10 ^ 9 * (2 * r ^ 2 - r + 1) : ℕ) : ℝ) ≤ ((W r * (2 * r ^ 3) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast [Nat.cast_sub hsub] at h4
    linarith
  refine le_trans ?_ h2
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

noncomputable def lam (c : ℕ) : ℝ := if c ≤ C then (lamT c : ℝ) else 101 / 100 * 10 ^ 9 / c

open Classical in
noncomputable def del (r : ℕ) : ℝ :=
  if r ≤ C then (delT r : ℝ) else if ∃ x, r + 1 = 2 ^ x then 201 / 100 * 10 ^ 9 / r else 0

theorem lam_nonneg (c : ℕ) : 0 ≤ lam c := by
  unfold lam; split_ifs <;> positivity

theorem sum_tail (T : Finset ℕ) (hT : ∀ r ∈ T, C < r ∧ ∃ x, r + 1 = 2 ^ x) :
    ∑ r ∈ T, (201 / 100 * 10 ^ 9 / (r : ℝ)) ≤ 201 / 100 * 10 ^ 9 * (4 / 2 ^ X0) := by
  choose! x hx using fun r hr => (hT r hr).2
  have hinj : Set.InjOn x T := by
    intro a ha b hb hab
    have h1 := hx a ha
    have h2 := hx b hb
    rw [hab] at h1; omega
  have hx0 : ∀ r ∈ T, X0 ≤ x r := by
    intro r hr
    by_contra h
    have h1 : 2 ^ x r ≤ 2 ^ (X0 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := hx r hr
    have h3 := (hT r hr).1
    have h4 : 2 ^ (X0 - 1) ≤ C := by decide
    omega
  have hterm : ∀ r ∈ T, 201 / 100 * 10 ^ 9 / (r : ℝ) ≤ 201 / 100 * 10 ^ 9 * (2 / 2 ^ X0 * (1 / 2) ^ (x r - X0)) := by
    intro r hr
    have h3 : C < r := (hT r hr).1
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have h2 : (r : ℝ) + 1 = 2 ^ X0 * 2 ^ (x r - X0) := by
      rw [← pow_add, Nat.add_sub_cancel' (hx0 r hr)]; exact_mod_cast hx r hr
    have h5 : (2 : ℝ) / 2 ^ X0 * (1 / 2) ^ (x r - X0) = 2 / ((r : ℝ) + 1) := by
      rw [h2, one_div, inv_pow]; field_simp
    rw [h5, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hs : ∑ r ∈ T, (1 / 2 : ℝ) ^ (x r - X0) ≤ 2 := by
    have hinj' : Set.InjOn (fun r => x r - X0) T := by
      intro a ha b hb hab
      have := hx0 a ha
      have := hx0 b hb
      exact hinj ha hb (by simp only at hab; omega)
    rw [← Finset.sum_image (f := fun k => (1 / 2 : ℝ) ^ k) hinj']
    exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans tsum_geometric_two.le
  calc (2 : ℝ) / 2 ^ X0 * ∑ r ∈ T, (1 / 2 : ℝ) ^ (x r - X0) ≤ 2 / 2 ^ X0 * 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4 / 2 ^ X0 := by ring

theorem core {m : ℕ} {P : Finset ℕ} (hm : 64 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h5 : 5 ∈ P) (hforb : ∀ r ∈ forb, r ∉ P) : False := by
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := 11) (by decide)) E
  have nz : ∀ {c : ℕ}, 5 ≤ c → c ∉ ({3} : Finset ℕ) := by
    intro c hc h
    have := Finset.mem_singleton.mp h
    omega
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (nz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (nz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (nz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (nz (by norm_num)) 331 g331 (by norm_num)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (nz (by norm_num)) 83 g83 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (nz (by norm_num)) 67 g67 (by norm_num)
  have ge5 : ∀ p ∈ P, 5 ≤ p := by
    intro p hp
    obtain ⟨hpp, hp2⟩ := hP p hp
    have h2 := hpp.two_le
    by_contra h
    have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact hp2 rfl
    · exact h3P hp
    · norm_num at hpp
  -- an owned prime divides `r + 1` only for its owner
  have own : ∀ {c r : ℕ}, owned c r = true → r ∈ P → ¬ c ∣ r + 1 := by
    intro c r ho hr hd
    have key : ∀ q o : ℕ, q.Prime → 5 ≤ q → o ∈ P → q ∣ o + 1 → q ∣ r + 1 → r = o := by
      intro q o hq hq5 ho hqo hqr
      exact S3 q hq (by omega) (nz hq5) r hr o ho hqr hqo
    simp only [owned, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ho
    rcases ho with ((((rfl | rfl) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩
    · exact S8 67 (by norm_num) (by norm_num) (nz (by norm_num)) (by norm_num) r hr hd
    · exact S8 661 (by norm_num) (by norm_num) (nz (by norm_num)) (by norm_num) r hr hd
    · exact h (key 7 83 (by norm_num) (by norm_num) g83 (by norm_num) hd)
    · exact h (key 17 67 (by norm_num) (by norm_num) g67 (by norm_num) hd)
    · exact h (key 83 331 (by norm_num) (by norm_num) g331 (by norm_num) hd)
    · exact h (key 331 661 (by norm_num) (by norm_num) g661 (by norm_num) hd)
  have C1 := List.all_eq_true.mp chk1
  have C2 := List.all_eq_true.mp chk2
  have C3 := List.all_eq_true.mp chk3
  have C4 := List.all_eq_true.mp chk4
  -- the small elements of `P` are rows of the table
  have small : ∀ r, r ≤ C → r ∈ P → r ∈ keys := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hrC hr
      have h := C4 r (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (((h | h) | h) | h) | h
      · have := ge5 r hr
        omega
      · exact absurd (hP r hr).1 (not_prime_of_comp h)
      · exact List.contains_iff_mem.mp h
      · exact absurd hr (hforb r (List.contains_iff_mem.mp h))
      · exfalso
        rw [List.any_eq_true] at h
        obtain ⟨⟨r', c⟩, he, her⟩ := h
        have hrr : r' = r := by simpa using her
        subst hrr
        have hw := C3 _ he
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hw
        obtain ⟨⟨⟨⟨⟨hc5, hcr⟩, -⟩, hcomp⟩, hd⟩, hcase⟩ := hw
        have hcp := prime_of_comp hc5 (by omega) hcomp
        have hd' := Nat.dvd_of_mod_eq_zero hd
        rcases hcase with (hk | hk) | hk
        · have hcP := S1 c hcp (by omega) (nz hc5) r' hr hd'
          have := ih c hcr (by omega) hcP
          rw [List.contains_iff_mem.mpr this] at hk
          exact Bool.noConfusion hk
        · exact S6 c hcp (by omega) (nz hc5) r' hr (Nat.dvd_of_mod_eq_zero hk)
        · exact own hk hr hd'
  have row : ∀ r ∈ keys, ∃ y, (r, lamT r, y, delT r) ∈ tab ∧ 5 ≤ r ∧ r ≤ C ∧ r.Prime ∧
      (r ∈ ([7, 17, 83, 331, 67, 661] : List ℕ) ∨ 201 * 10 ^ 9 ≤ lamT r * 100 * max (C + 1) (2 * r - 1)) := by
    intro r hr
    obtain ⟨⟨r', l, y, d⟩, he, rfl⟩ := List.mem_map.mp hr
    have h := C2 _ he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hl⟩, hdel⟩ := h
    refine ⟨y, ?_, ha, hb, prime_of_comp ha hb hc, ?_⟩
    · simp only [hl, hdel]; exact he
    · rcases hd with hd | hd
      · exact Or.inl (List.contains_iff_mem.mp hd)
      · right; simp only [hl]; exact hd
  let FF : Finset ℕ := {5, 7, 17, 67, 83, 331, 661}
  have hFP : FF ⊆ P := by
    intro r hr
    simp only [FF, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- the inequality for one element
  have ineq : ∀ r ∈ P \ FF, 10 ^ 9 * Real.log (1 + 1 / (r : ℝ)) + lam r ≤
      ∑ c ∈ P with c ∣ r + 1, lam c + M * ((r + 1).factorization 3 : ℝ) + del r := by
    intro r hrQ
    obtain ⟨hr, hrF⟩ := Finset.mem_sdiff.mp hrQ
    have hr5 := ge5 r hr
    obtain ⟨hrp, hr2⟩ := hP r hr
    by_cases hrC : r ≤ C
    · have hk := small r hrC hr
      obtain ⟨y, he, -⟩ := row r hk
      have h := C1 _ he
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with h | ⟨h1, h2⟩
      · exfalso
        apply hrF
        have := List.contains_iff_mem.mp h
        simpa [F, FF] using this
      have hy : y ≤ (r + 1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero h2)
      have hrow : (rowS r : ℝ) ≤ ∑ c ∈ P with c ∣ r + 1, lam c := by
        have hnd : (keys.filter (fun c => (r + 1) % c == 0)).Nodup := chk5.filter _
        have e1 : rowS r = ∑ c ∈ (keys.filter (fun c => (r + 1) % c == 0)).toFinset, lamT c := by
          rw [List.sum_toFinset _ hnd]; rfl
        rw [e1, Nat.cast_sum]
        have hsub : (keys.filter (fun c => (r + 1) % c == 0)).toFinset ⊆ P.filter (fun c => c ∣ r + 1) := by
          intro c hc
          rw [List.mem_toFinset, List.mem_filter] at hc
          obtain ⟨_, _, hc5, _, hcp, _⟩ := row c hc.1
          have hd := Nat.dvd_of_mod_eq_zero (by simpa using hc.2)
          exact Finset.mem_filter.mpr ⟨S1 c hcp (by omega) (nz hc5) r hr hd, hd⟩
        refine le_trans (Finset.sum_le_sum fun c hc => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => lam_nonneg c)
        rw [List.mem_toFinset, List.mem_filter] at hc
        obtain ⟨_, _, _, hcC, _⟩ := row c hc.1
        simp [lam, hcC]
      have hl : lam r = lamT r := by simp [lam, hrC]
      have hd : del r = delT r := by simp [del, hrC]
      have hW := log_le_W hr5
      have h1' : (W r : ℝ) + lamT r ≤ rowS r + M * y + delT r := by exact_mod_cast h1
      have hy' : (M : ℝ) * y ≤ M * ((r + 1).factorization 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by positivity)
      rw [hl, hd]; linarith
    · have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hlog : Real.log (1 + 1 / (r : ℝ)) ≤ 1 / r := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / r by positivity)
        linarith
      have hl : lam r = 101 / 100 * 10 ^ 9 / r := by simp [lam, hrC]
      have hlhs : 10 ^ 9 * Real.log (1 + 1 / (r : ℝ)) + lam r ≤ 201 / 100 * 10 ^ 9 / r := by
        rw [hl]
        have : (201 / 100 * 10 ^ 9 / r : ℝ) = 10 ^ 9 * (1 / r) + 101 / 100 * 10 ^ 9 / r := by ring
        rw [this]; linarith
      have hdel0 : 0 ≤ del r := by unfold del; split_ifs <;> positivity
      have hsum0 : 0 ≤ ∑ c ∈ P with c ∣ r + 1, lam c := Finset.sum_nonneg fun c _ => lam_nonneg c
      have hM0 : 0 ≤ (M : ℝ) * ((r + 1).factorization 3 : ℝ) := by positivity
      by_cases h3 : 3 ∣ r + 1
      · have h1 : (1 : ℝ) ≤ ((r + 1).factorization 3 : ℝ) := by
          exact_mod_cast Nat.prime_three.factorization_pos_of_dvd (by omega) h3
        have h2 : 201 / 100 * 10 ^ 9 / (r : ℝ) ≤ M := by
          rw [div_le_iff₀ hrpos]
          have hCr : (C : ℝ) ≤ r := by exact_mod_cast (by omega : C ≤ r)
          have hMC : (201 / 100 * 10 ^ 9 : ℝ) ≤ M * C := by norm_num [M, C]
          nlinarith [show (0 : ℝ) ≤ M by positivity]
        nlinarith [show (0 : ℝ) ≤ M by positivity]
      by_cases hc : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∣ r + 1
      · obtain ⟨c, hcp, hc2, hcd⟩ := hc
        have hc3 : c ≠ 3 := by rintro rfl; exact h3 hcd
        have hc5 : 5 ≤ c := by
          have := hcp.two_le
          by_contra h
          have : c = 4 := by omega
          subst this; norm_num at hcp
        have hcP := S1 c hcp hc2 (nz hc5) r hr hcd
        have hbig : 2 * c ≤ r + 1 := by
          have h2d : 2 ∣ r + 1 := by have := hrp.eq_two_or_odd; omega
          exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((Nat.coprime_primes Nat.prime_two hcp).mpr hc2.symm) h2d hcd)
        have hle : lam c ≤ ∑ c ∈ P with c ∣ r + 1, lam c :=
          Finset.single_le_sum (f := lam) (fun c _ => lam_nonneg c) (Finset.mem_filter.mpr ⟨hcP, hcd⟩)
        have hmain : 201 / 100 * 10 ^ 9 / (r : ℝ) ≤ lam c := by
          rw [div_le_iff₀ hrpos]
          by_cases hcC : c ≤ C
          · obtain ⟨_, _, _, _, _, hcase⟩ := row c (small c hcC hcP)
            rcases hcase with hcase | hcase
            · exfalso
              have hro : owned c r = true := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hcase
                have hF : r ≠ 83 ∧ r ≠ 67 ∧ r ≠ 331 ∧ r ≠ 661 := by
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact hrF (by decide)
                rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [owned, hF]
              exact own hro hr hcd
            · have hlc : lam c = lamT c := by simp [lam, hcC]
              have hmax : max (C + 1) (2 * c - 1) ≤ r := by
                rw [max_le_iff]; omega
              have h6 : 201 * 10 ^ 9 ≤ lamT c * 100 * r := hcase.trans (Nat.mul_le_mul_left _ hmax)
              have h7 : (201 * 10 ^ 9 : ℝ) ≤ lamT c * 100 * r := by exact_mod_cast h6
              rw [hlc]; linarith
          · have hlc : lam c = 101 / 100 * 10 ^ 9 / c := by simp [lam, hcC]
            have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
            have hC101 : 101 ≤ C := by decide
            have hc101 : (101 : ℝ) ≤ c := by exact_mod_cast (by omega : 101 ≤ c)
            have hb' : 2 * (c : ℝ) ≤ r + 1 := by exact_mod_cast hbig
            rw [hlc, div_mul_eq_mul_div (_ : ℝ) (c : ℝ) (r : ℝ), le_div_iff₀ hc0]
            nlinarith
        linarith
      · push Not at hc
        have hpow := two_pow_of_no_odd_prime (M := r + 1) hc
        have hd : del r = 201 / 100 * 10 ^ 9 / r := by
          unfold del
          rw [if_neg hrC, if_pos]
          exact hpow
        linarith
  -- sum over the elements
  have hsum := Finset.sum_le_sum ineq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hdouble : ∑ r ∈ P \ FF, ∑ c ∈ P with c ∣ r + 1, lam c ≤ ∑ c ∈ P, lam c := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((P \ FF).filter (fun r => c ∣ r + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter, Finset.mem_sdiff] at ha hb
      exact S3 c (hP c hc).1 (hP c hc).2 (nz (ge5 c hc)) a ha.1.1 b hb.1.1 ha.2 hb.2
    have : (((P \ FF).filter (fun r => c ∣ r + 1)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith [lam_nonneg c]
  have hsplit : ∑ c ∈ P, lam c = ∑ c ∈ P \ FF, lam c + ∑ c ∈ FF, lam c := (Finset.sum_sdiff hFP).symm
  have hFsum : ∑ c ∈ FF, lam c = L5 := by
    have e : ∀ c ∈ FF, lam c = ((lamT c : ℕ) : ℝ) := by
      intro c hc
      have : c ≤ C := by
        simp only [FF, Finset.mem_insert, Finset.mem_singleton] at hc
        have : 661 ≤ C := by decide
        omega
      simp [lam, this]
    rw [Finset.sum_congr rfl e, ← Nat.cast_sum]
    have : ∑ c ∈ FF, lamT c = L5 := by decide +kernel
    rw [this]
  -- the budget for the prime 3
  have hv3 : ∑ p ∈ P, (p + 1).factorization 3 ≤ 11 := by
    have h := congrArg (fun k : ℕ => k.factorization 3) E
    have hprod : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    have hprod' : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
    have z1 : (∏ p ∈ P, p).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨p, hp, hpd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd
      exact h3P (this ▸ hp)
    have z2 : (2 ^ (m + 1)).factorization 3 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have := Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at this
    have z3 : (3 ^ 11).factorization 3 = 11 := by
      rw [Nat.Prime.factorization_pow Nat.prime_three]; simp
    rw [Nat.factorization_mul (by positivity) hprod, Nat.factorization_mul (by positivity) (by norm_num),
      Nat.factorization_mul (by positivity) hprod', Nat.factorization_mul (by positivity) (by norm_num)] at h
    simp only [Finsupp.add_apply] at h
    rw [z1, z2, z3, Nat.factorization_prod_apply fun p _ => by omega] at h
    omega
  have hv3Q : ∑ p ∈ P \ FF, ((p + 1).factorization 3 : ℝ) ≤ 7 := by
    have h1 : ∑ p ∈ P, (p + 1).factorization 3 =
        ∑ p ∈ P \ FF, (p + 1).factorization 3 + ∑ p ∈ FF, (p + 1).factorization 3 := (Finset.sum_sdiff hFP).symm
    have key : ∀ k q : ℕ, 3 ^ k ∣ q + 1 → k ≤ (q + 1).factorization 3 := fun k q hd =>
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hd
    have h2 : 4 ≤ ∑ p ∈ FF, (p + 1).factorization 3 := by
      have a := key 1 5 (by norm_num)
      have b := key 2 17 (by norm_num)
      have c := key 1 83 (by norm_num)
      have hs : ({5, 17, 83} : Finset ℕ) ⊆ FF := by decide
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hs)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have h3 : ∑ p ∈ P \ FF, (p + 1).factorization 3 ≤ 7 := by omega
    exact_mod_cast h3
  -- the slack
  have hdel : ∑ r ∈ P \ FF, del r ≤ DS + 201 / 100 * 10 ^ 9 * (4 / 2 ^ X0) := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (P \ FF) (fun r => r ≤ C)]
    refine add_le_add ?_ ?_
    · have e : ∀ r ∈ (P \ FF).filter (fun r => r ≤ C), del r = ((delT r : ℕ) : ℝ) := by
        intro r hr; simp [del, (Finset.mem_filter.mp hr).2]
      rw [Finset.sum_congr rfl e, ← Nat.cast_sum]
      have hsub : (P \ FF).filter (fun r => r ≤ C) ⊆ keys.toFinset := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_sdiff] at hr
        exact List.mem_toFinset.mpr (small r hr.2 hr.1.1)
      have h1 : ∑ r ∈ (P \ FF).filter (fun r => r ≤ C), delT r ≤ ∑ r ∈ keys.toFinset, delT r :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ r ∈ keys.toFinset, delT r = DS := by
        rw [List.sum_toFinset _ chk5]; decide +kernel
      rw [h2] at h1
      exact_mod_cast h1
    · rw [← Finset.sum_filter_add_sum_filter_not _ (fun r => ∃ x, r + 1 = 2 ^ x)]
      have z : ∑ r ∈ ((P \ FF).filter (fun r => ¬ r ≤ C)).filter (fun r => ¬ ∃ x, r + 1 = 2 ^ x), del r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hr
        unfold del
        rw [if_neg hr.1.2, if_neg hr.2]
      rw [z, add_zero]
      refine le_trans (le_of_eq ?_) (sum_tail (((P \ FF).filter (fun r => ¬ r ≤ C)).filter
        (fun r => ∃ x, r + 1 = 2 ^ x)) ?_)
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hr
        unfold del
        rw [if_neg hr.1.2, if_pos hr.2]
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_filter] at hr
        exact ⟨by omega, hr.2⟩
  have hlogs : ∑ r ∈ P \ FF, Real.log (1 + 1 / (r : ℝ)) ≤ TOT / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    have hM7 : (M : ℝ) * ∑ p ∈ P \ FF, ((p + 1).factorization 3 : ℝ) ≤ M * 7 :=
      mul_le_mul_of_nonneg_left hv3Q (by positivity)
    have hnum : (L5 : ℝ) + M * 7 + (DS + 201 / 100 * 10 ^ 9 * (4 / 2 ^ X0)) ≤ TOT := by
      norm_num [L5, M, DS, X0, TOT]
    linarith
  -- the product
  have hPR : (∏ p ∈ P, (1 + 1 / (p : ℝ))) * ((2 ^ m + 1) * (1 + 3 ^ 11)) = 2 ^ (m + 1) * 3 ^ 11 := by
    have E' : ((2 : ℝ) ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, ((p : ℝ) + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, (p : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) E
      push_cast at h
      linear_combination h
    have hne : ∏ p ∈ P, (p : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hP p hp).1.ne_zero
    have hq : ∏ p ∈ P, ((p : ℝ) + 1) = (∏ p ∈ P, (1 + 1 / (p : ℝ))) * ∏ p ∈ P, (p : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    rw [hq] at E'
    refine mul_right_cancel₀ hne ?_
    linarith
  have hprodQ : ∏ p ∈ P \ FF, (1 + 1 / (p : ℝ)) ≤ Real.exp (TOT / 10 ^ 9) := by
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr hlogs)
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Real.exp_log]
    positivity
  have hsplitP : ∏ p ∈ P, (1 + 1 / (p : ℝ)) =
      (∏ p ∈ P \ FF, (1 + 1 / (p : ℝ))) * ∏ p ∈ FF, (1 + 1 / (p : ℝ)) := (Finset.prod_sdiff hFP).symm
  have hFF : ∏ p ∈ FF, (1 + 1 / (p : ℝ)) =
      (6 / 5) * (8 / 7) * (18 / 17) * (68 / 67) * (84 / 83) * (332 / 331) * (662 / 661) := by
    simp only [FF]
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    norm_num
  have hexp : Real.exp (TOT / 10 ^ 9) ≤ EB := by
    have h := Real.exp_bound' (x := (TOT : ℝ) / 10 ^ 9) (by norm_num [TOT]) (by norm_num [TOT]) (n := 8) (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial, TOT, EB]
  have h2m : (2 : ℝ) ^ 64 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  rw [hsplitP, hFF, pow_succ (2 : ℝ) m] at hPR
  generalize (2 : ℝ) ^ m = Y at hPR h2m
  have hZE : ∏ p ∈ P \ FF, (1 + 1 / (p : ℝ)) ≤ EB := hprodQ.trans hexp
  generalize ∏ p ∈ P \ FF, (1 + 1 / (p : ℝ)) = Z at hPR hZE
  have hYpos : 0 < Y := lt_of_lt_of_le (by norm_num) h2m
  have hmul : Z * (Y + 1) ≤ EB * (Y + 1) := mul_le_mul_of_nonneg_right hZE (by linarith)
  have hlast : Y * 2 * 3 ^ 11 ≤ EB * (Y + 1) *
      ((6 / 5) * (8 / 7) * (18 / 17) * (68 / 67) * (84 / 83) * (332 / 331) * (662 / 661) * (1 + 3 ^ 11)) := by
    have hk := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ (6 / 5) * (8 / 7) * (18 / 17) * (68 / 67) *
      (84 / 83) * (332 / 331) * (662 / 661) * (1 + 3 ^ 11) by norm_num)
    refine le_trans (le_of_eq ?_) hk
    linear_combination -hPR
  rw [EB] at hlast
  norm_num at h2m
  linarith

end OMA.P_E1052_H2

open OMA.P_E1052_H2 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2.H2 := by
  intro n h hiff he h5 large
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  have put {q : ℕ} (hq : q.Prime) (hd : q ∣ n) (h2 : q ≠ 2) (h3 : q ≠ 3) :
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩⟩, by simpa using h3⟩
  have out {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  by_contra hno
  push Not at hno
  refine core large hP h3P E (put (by norm_num) h5 (by norm_num) (by norm_num)) ?_
  intro r hr hrP
  have hd := out hrP
  have : r = 19 ∨ r = 29 ∨ r = 79 := by simpa [forb] using hr
  rcases this with rfl | rfl | rfl
  · exact hno.1 hd
  · exact hno.2.1 hd
  · exact hno.2.2 hd
