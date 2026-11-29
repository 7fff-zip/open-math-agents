import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R2.H1: if `3 ^ 11` is the only odd non-squarefree component of a unitary perfect
number `n` and `5 ∣ n`, then 11 divides n.

Every prime `c ≥ 5` of `n` divides `r + 1` for at most one other prime `r` of `n`, every prime `c ≥ 5` of `r + 1`
divides `n`, and at most `3 ^ 11` divides the product of the `r + 1`. With weights `lam c` for the primes and `M` for
the prime 3 (a dual certificate of the resulting linear programme: a table up to `C`, then `1.01 / c`), these facts
bound the product of the `1 + 1 / r` strictly below the value which the equation requires.
The equation and its `facts` are theorems of the imported reductions.
-/

namespace OMA.P_E1052_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow two_pow_of_no_odd_prime)

def C : ℕ := 2000
def M : ℕ := 8617247
def X0 : ℕ := 11
def L5 : ℕ := 90460733
def DS : ℕ := 118109923
def TOT : ℕ := 272817167
noncomputable def EB : ℝ := 3284183 / 2500000
def forb : List ℕ := [11]

/-- Rows `(r, l, y, d)`: an admissible prime, its weight, a power of 3 in `r + 1`, its slack. -/
def tab : List (ℕ × ℕ × ℕ × ℕ) := [
  (5, 90460733, 1, 0), (7, 0, 0, 0), (17, 0, 2, 0), (19, 40214038, 0, 1072740),
  (23, 4391863, 1, 38348793), (29, 34482759, 1, 0), (31, 18679496, 0, 50434053), (37, 14307246, 0, 764877),
  (47, 2108571, 1, 14546389), (53, 7587325, 3, 428868), (59, 16949153, 1, 0), (61, 3016418, 0, 598195),
  (67, 0, 0, 0), (71, 4329768, 2, 1081992), (73, 1004498, 0, 303342), (79, 13164557, 0, 0),
  (83, 0, 1, 0), (89, 11235956, 2, 0), (107, 9345795, 3, 0), (113, 8849558, 1, 0),
  (127, 1004498, 0, 8847758), (137, 5662674, 1, 0), (151, 6622517, 0, 0), (157, 6369427, 0, 0),
  (173, 5780347, 1, 0), (179, 5586593, 2, 0), (191, 3281910, 1, 0), (211, 3295959, 0, 436794),
  (227, 4405287, 1, 0), (229, 4541485, 0, 0), (239, 4184101, 1, 0), (269, 3717473, 3, 0),
  (281, 3558719, 1, 0), (283, 1004498, 0, 202078), (313, 3067093, 0, 0), (317, 3154575, 1, 0),
  (331, 0, 0, 0), (347, 2881845, 1, 0), (353, 2832862, 1, 0), (359, 2785516, 2, 0),
  (367, 2313189, 0, 642420), (379, 2744064, 0, 0), (383, 2610967, 1, 0), (421, 1004498, 0, 81022),
  (431, 2320186, 3, 0), (443, 2257337, 1, 0), (457, 2100657, 0, 0), (463, 2159828, 0, 0),
  (479, 2087683, 1, 0), (487, 1004498, 0, 39365), (521, 1919386, 2, 0), (547, 1901280, 0, 0),
  (557, 1795333, 2, 0), (563, 1776199, 1, 0), (569, 1757470, 1, 0), (607, 1713345, 0, 0),
  (619, 1680130, 0, 0), (631, 1584787, 0, 0), (641, 1560063, 1, 0), (647, 1545596, 4, 0),
  (661, 0, 0, 0), (677, 1477105, 1, 0), (683, 1464129, 2, 0), (691, 1505066, 0, 0),
  (709, 1410438, 0, 0), (719, 1390821, 2, 0), (733, 1004498, 0, 54637), (739, 1353180, 0, 0),
  (743, 1345896, 1, 0), (751, 1004498, 0, 226600), (757, 1268164, 0, 0), (761, 1314061, 1, 0),
  (809, 1236094, 4, 0), (821, 1218027, 1, 0), (827, 1209190, 2, 0), (863, 1158749, 3, 0),
  (887, 1127396, 1, 0), (907, 1102536, 0, 0), (911, 1097695, 1, 0), (919, 1088140, 0, 0),
  (929, 1076427, 1, 0), (941, 1062700, 1, 0), (947, 1055967, 1, 0), (953, 1049318, 2, 0),
  (971, 1029867, 5, 0), (991, 1009082, 0, 0), (1061, 947668, 2, 0), (1069, 940572, 0, 0),
  (1093, 919910, 0, 0), (1097, 916554, 2, 0), (1103, 911566, 1, 0), (1109, 906632, 1, 0),
  (1123, 895324, 0, 0), (1129, 890564, 0, 0), (1151, 873535, 2, 0), (1213, 828867, 0, 0),
  (1237, 812780, 0, 0), (1277, 787311, 2, 0), (1279, 786079, 0, 0), (1283, 783627, 1, 0),
  (1361, 738701, 1, 0), (1367, 735457, 2, 0), (1373, 732242, 1, 0), (1381, 727999, 0, 0),
  (1409, 713527, 1, 0), (1423, 706504, 0, 0), (1433, 701572, 1, 0), (1439, 698646, 2, 0),
  (1459, 689066, 0, 0), (1471, 683443, 0, 0), (1487, 676086, 1, 0), (1523, 660100, 1, 0),
  (1531, 656650, 0, 0), (1579, 636682, 0, 0), (1601, 627930, 2, 0), (1613, 623257, 1, 0),
  (1619, 620947, 4, 0), (1697, 592398, 1, 0), (1709, 588237, 2, 0), (1723, 583456, 0, 0),
  (1747, 575438, 0, 0), (1789, 561925, 0, 0), (1811, 555097, 1, 0), (1823, 551442, 1, 0),
  (1831, 549032, 0, 0), (1877, 535573, 1, 0), (1879, 535003, 0, 0), (1901, 528810, 1, 0),
  (1907, 527145, 2, 0), (1951, 515254, 0, 0), (1997, 503382, 3, 0)]

/-- Rows `(r, c)`: `r` is not admissible because of the prime factor `c` of `r + 1`. -/
def wit : List (ℕ × ℕ) := [
  (13, 7), (41, 7), (43, 11), (97, 7), (101, 17), (103, 13), (109, 11), (131, 11), (139, 7), (149, 5),
  (163, 41), (167, 7), (181, 7), (193, 97), (197, 11), (199, 5), (223, 7), (233, 13), (241, 11), (251, 7),
  (257, 43), (263, 11), (271, 17), (277, 139), (293, 7), (307, 7), (311, 13), (337, 13), (349, 5), (373, 11),
  (389, 13), (397, 199), (401, 67), (409, 41), (419, 7), (433, 7), (439, 11), (449, 5), (461, 7), (467, 13),
  (491, 41), (499, 5), (503, 7), (509, 17), (523, 131), (541, 271), (571, 11), (577, 17), (587, 7), (593, 11),
  (599, 5), (601, 7), (613, 307), (617, 103), (643, 7), (653, 109), (659, 11), (673, 337), (701, 13), (727, 7),
  (769, 7), (773, 43), (787, 197), (797, 7), (811, 7), (823, 103), (829, 83), (839, 7), (853, 7), (857, 11),
  (859, 43), (877, 439), (881, 7), (883, 13), (937, 7), (967, 11), (977, 163), (983, 41), (997, 499), (1009, 101),
  (1013, 13), (1019, 17), (1021, 7), (1031, 43), (1033, 11), (1039, 13), (1049, 5), (1051, 263), (1063, 7), (1087, 17),
  (1091, 7), (1117, 13), (1153, 577), (1163, 97), (1171, 293), (1181, 197), (1187, 11), (1193, 199), (1201, 601), (1217, 7),
  (1223, 17), (1229, 41), (1231, 7), (1249, 5), (1259, 7), (1289, 43), (1291, 17), (1297, 11), (1301, 7), (1303, 163),
  (1307, 109), (1319, 11), (1321, 661), (1327, 83), (1399, 5), (1427, 7), (1429, 11), (1447, 181), (1451, 11), (1453, 727),
  (1481, 13), (1483, 7), (1489, 149), (1493, 83), (1499, 5), (1511, 7), (1543, 193), (1549, 5), (1553, 7), (1559, 13),
  (1567, 7), (1571, 131), (1583, 11), (1597, 17), (1607, 67), (1609, 7), (1621, 811), (1627, 11), (1637, 7), (1657, 829),
  (1663, 13), (1667, 139), (1669, 167), (1693, 7), (1699, 5), (1721, 7), (1733, 17), (1741, 13), (1753, 877), (1759, 11),
  (1777, 7), (1783, 223), (1787, 149), (1801, 17), (1847, 7), (1861, 7), (1867, 467), (1871, 13), (1873, 937), (1889, 7),
  (1913, 11), (1931, 7), (1933, 967), (1949, 5), (1973, 7), (1979, 11), (1987, 7), (1993, 997), (1999, 5)]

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

end OMA.P_E1052_H1

open OMA.P_E1052_H1 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2.H1 := by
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
  by_contra h11
  refine core large hP h3P E (put (by norm_num) h5 (by norm_num) (by norm_num)) ?_
  intro r hr hrP
  have : r = 11 := by simpa [forb] using hr
  exact h11 (this ▸ out hrP)
