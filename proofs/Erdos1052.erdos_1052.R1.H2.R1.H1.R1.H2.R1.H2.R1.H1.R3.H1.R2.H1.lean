import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2

/-!
# Finite binary-exponent certificates for primes `420 < q ≤ 5200` (`Erdos1052 ...R3.H1.R2.H1`)

Closes hypothesis `H1` of `@novnski`'s reduction `...R3.H1.R2`:
- Primes `q ≡ 5, 7 (mod 8)` are handled at `j = 1` by the parent's `aurifeuille` factorization.
- Primes `q ≡ 1, 3 (mod 8)` (`304` primes in `(420, 5200]`) are certified via 16 parallel blocks
  of modular exponentiation witnesses `(q, j, x, f)` with `5 * x ∣ 2 ^ (2 * q ^ j) + 1`, adapting
  the modular powering and `5`-adic non-squareness helpers from `@Pixelstorm44` and `@Denyven`.
-/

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

private theorem seed_not_twentyfive {d : ℕ} (hodd : Odd d) (hfive : ¬ 5 ∣ d) :
    ¬ 25 ∣ 2 ^ (2 * d) + 1 := by
  let r := d % 10
  have he : d = 10 * (d / 10) + r := by dsimp [r]; omega
  have hdr : r = 1 ∨ r = 3 ∨ r = 7 ∨ r = 9 := by
    rw [Nat.odd_iff] at hodd
    rw [Nat.dvd_iff_mod_eq_zero] at hfive
    dsimp [r]
    omega
  have hmod : 4 ^ d ≡ 4 ^ r [MOD 25] := by
    calc
      4 ^ d = 4 ^ (10 * (d / 10) + r) := congrArg (4 ^ ·) he
      _ = (4 ^ 10) ^ (d / 10) * 4 ^ r := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (d / 10) * 4 ^ r [MOD 25] :=
        ((show 4 ^ 10 ≡ 1 [MOD 25] by decide).pow _).mul_right _
      _ = 4 ^ r := by simp
  have hh : (4 ^ d + 1) % 25 = (4 ^ r + 1) % 25 := hmod.add_right 1
  have base : 2 ^ (2 * d) = 4 ^ d := by rw [pow_mul]; norm_num
  rw [base, Nat.dvd_iff_mod_eq_zero]
  rcases hdr with h | h | h | h <;> rw [h] at hh <;> norm_num at hh <;> omega

private def checkRow (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let q := r.1
  let j := r.2.1
  let x := r.2.2.1
  let f := r.2.2.2
  decide (0 < j ∧ j ≤ 58 ∧ x % 3 = 2 ∧ 2 * q ^ j < 16 ^ f) &&
    ((modPower (5 * x) f 2 (2 * q ^ j) + 1) % (5 * x) == 0)

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def coverPred (rows : List (ℕ × ℕ × ℕ × ℕ)) (u : ℕ) : Bool :=
  (u % 8 != 1 && u % 8 != 3) ||
    smallPrimes.any (fun v => decide (1 < v ∧ v < u ∧ v ∣ u)) ||
    rows.any (fun r => r.1 == u)

private theorem extract_from_block {rows : List (ℕ × ℕ × ℕ × ℕ)} {start len q : ℕ}
    (hval : rows.all checkRow = true)
    (hcov : (List.range' start len).all (coverPred rows) = true)
    (hq : q.Prime) (hge : start ≤ q) (hlt : q < start + len)
    (hcls : q % 8 = 1 ∨ q % 8 = 3) :
    ∃ r : ℕ × ℕ × ℕ × ℕ, r.1 = q ∧ checkRow r = true := by
  have hmem : q ∈ List.range' start len := List.mem_range'.mpr ⟨q - start, by omega, by omega⟩
  have hc := List.all_eq_true.mp hcov q hmem
  unfold coverPred at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ((⟨h1, h3⟩ | ⟨v, _, hv1, hvq, hvd⟩) | ⟨r, hr, hrq⟩)
  · rcases hcls with h | h <;> contradiction
  · rcases (Nat.dvd_prime hq).mp hvd with rfl | rfl <;> omega
  · exact ⟨r, hrq, List.all_eq_true.mp hval r hr⟩

private theorem witness_of_valid_row {q : ℕ} {r : ℕ × ℕ × ℕ × ℕ}
    (hq : q.Prime) (hlo : 420 < q) (hrq : r.1 = q) (hchk : checkRow r = true) :
    ∃ j x y : ℕ, 0 < j ∧ j ≤ 58 ∧ x % 3 = 2 ∧ y % 3 = 2 ∧
      ¬ 5 ∣ x ∧ ¬ 5 ∣ y ∧ x * y ∣ 2 ^ (2 * q ^ j) + 1 := by
  rcases r with ⟨q', j, x, f⟩
  dsimp only at hrq
  subst q'
  unfold checkRow at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨hj0, hj58, hx3, hf⟩, hmod0⟩ := hchk
  rw [modPower_eq _ _ _ _ hf, Nat.mod_add_mod] at hmod0
  obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hmod0
  have hodd : Odd (q ^ j) := (hq.odd_of_ne_two (by omega)).pow
  have hnf5 : ¬ 5 ∣ q ^ j := fun hd5 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd5)
    omega
  have hn25 : ¬ 25 ∣ 2 ^ (2 * q ^ j) + 1 := seed_not_twentyfive hodd hnf5
  have hmod3 : (2 ^ (2 * q ^ j) + 1) % 3 = 2 := by
    have hm := (show 4 ≡ 1 [MOD 3] by decide).pow (q ^ j)
    rw [one_pow] at hm
    rw [pow_mul, show 2 ^ 2 = 4 from by decide]
    exact hm.add_right 1
  have hy3 : y % 3 = 2 := by
    rw [hy, Nat.mul_mod, Nat.mul_mod 5 x, hx3] at hmod3
    norm_num at hmod3
    omega
  have hx5 : ¬ 5 ∣ x := by
    rintro ⟨u, rfl⟩
    exact hn25 ⟨u * y, by rw [hy]; ring⟩
  have hy5 : ¬ 5 ∣ y := by
    rintro ⟨u, rfl⟩
    exact hn25 ⟨x * u, by rw [hy]; ring⟩
  exact ⟨j, x, y, hj0, hj58, hx3, hy3, hx5, hy5, ⟨5, by rw [hy]; ring⟩⟩

private def rows_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (433, 1, 1733, 3),
  (443, 2, 17269913, 5),
  (449, 1, 3593, 3),
  (457, 9, 3477809519950792697070629, 21),
  (467, 5, 444236663342141, 12),
  (491, 1, 3929, 3),
  (499, 1, 1997, 3),
  (521, 1, 16673, 3),
  (523, 1, 8369, 3),
  (547, 2, 1196837, 5),
  (563, 1, 51797, 3),
  (569, 1, 257189, 3),
  (571, 2, 32604101, 5),
  (577, 1, 2309, 3),
  (587, 2, 1378277, 5),
  (593, 3, 16682228561, 8),
  (601, 4, 3653052547229, 10),
  (617, 1, 86381, 3),
  (619, 1, 2477, 3),
  (641, 2, 105185537, 5),
  (643, 3, 160572015029, 8),
  (659, 1, 5273, 3),
  (673, 1, 2693, 3),
  (683, 2, 1865957, 5),
  (691, 1, 11057, 3)
]

private theorem valid_rows_0 : rows_0.all checkRow = true := by decide +kernel

private theorem cover_rows_0 :
    (List.range' 421 300).all (coverPred rows_0) = true := by decide +kernel
private def rows_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (739, 1, 2957, 3),
  (761, 1, 1567661, 3),
  (769, 2, 16558109, 6),
  (787, 2, 17342333, 6),
  (809, 1, 6473, 3),
  (811, 4, 110744809943297, 10),
  (827, 1, 36389, 3),
  (857, 6, 1584692209391683397, 15),
  (859, 4, 191652866296673, 10),
  (881, 1, 292493, 3),
  (883, 1, 3533, 3),
  (907, 5, 2455253996485229, 13),
  (929, 1, 7433, 3),
  (937, 1, 802073, 3),
  (947, 1, 189401, 3),
  (953, 2, 515862713, 6),
  (971, 1, 19421, 3),
  (977, 5, 7121357782149257, 13),
  (1009, 3, 361589792609, 8),
  (1019, 2, 2533600841, 6)
]

private theorem valid_rows_1 : rows_1.all checkRow = true := by decide +kernel

private theorem cover_rows_1 :
    (List.range' 721 300).all (coverPred rows_1) = true := by decide +kernel
private def rows_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1033, 1, 4133, 3),
  (1049, 7, 27954930251649249596981, 18),
  (1051, 1, 92489, 3),
  (1091, 3, 150637202237, 8),
  (1097, 1, 114089, 3),
  (1123, 1, 4493, 3),
  (1129, 1, 4517, 3),
  (1153, 4, 3379131689105273, 11),
  (1163, 1, 37217, 3),
  (1171, 2, 219398561, 6),
  (1187, 1, 9497, 3),
  (1193, 3, 33958721141, 8),
  (1201, 1, 2786321, 3),
  (1217, 8, 3657111639579755860674663161, 21),
  (1249, 1, 529577, 3),
  (1259, 1, 28277141, 3),
  (1283, 3, 19505805679133, 8),
  (1289, 1, 10313, 3),
  (1291, 5, 530753573288142749, 14),
  (1297, 1, 5189, 3),
  (1307, 1, 684869, 3)
]

private theorem valid_rows_2 : rows_2.all checkRow = true := by decide +kernel

private theorem cover_rows_2 :
    (List.range' 1021 300).all (coverPred rows_2) = true := by decide +kernel
private def rows_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1321, 2, 153563609, 6),
  (1361, 1, 157877, 3),
  (1409, 1, 11273, 3),
  (1427, 1, 713501, 3),
  (1433, 15, 11980106867138664878526322256734923709112120152205273, 40),
  (1451, 1, 133493, 3),
  (1459, 15, 1155817776740545539608356139895776390724705935597, 40),
  (1481, 1, 3424073, 3),
  (1483, 2, 87971561, 6),
  (1489, 1, 59561, 3),
  (1499, 4, 1898429073744377, 11),
  (1523, 2, 9278117, 6),
  (1531, 1, 108970457, 3),
  (1553, 2, 9647237, 6),
  (1571, 1, 691241, 3),
  (1579, 1, 6317, 3),
  (1601, 1, 12809, 3),
  (1609, 1, 5702297, 3),
  (1619, 1, 12953, 3)
]

private theorem valid_rows_3 : rows_3.all checkRow = true := by decide +kernel

private theorem cover_rows_3 :
    (List.range' 1321 300).all (coverPred rows_3) = true := by decide +kernel
private def rows_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1627, 1, 45557, 3),
  (1657, 1, 26513, 3),
  (1667, 1, 38180969, 3),
  (1697, 1, 13577, 3),
  (1699, 1, 67961, 3),
  (1721, 1, 96377, 3),
  (1723, 2, 11874917, 6),
  (1747, 1, 27953, 3),
  (1753, 1, 7013, 3),
  (1777, 1, 7109, 3),
  (1787, 1, 264375929, 3),
  (1801, 3, 233669016041, 9),
  (1811, 1, 14489, 3),
  (1867, 2, 13942757, 6),
  (1873, 2, 14032517, 6),
  (1889, 2, 3097302629, 6),
  (1907, 3, 138701792861, 9),
  (1913, 2, 14638277, 6)
]

private theorem valid_rows_4 : rows_4.all checkRow = true := by decide +kernel

private theorem cover_rows_4 :
    (List.range' 1621 300).all (coverPred rows_4) = true := by decide +kernel
private def rows_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1931, 5, 15357035835386188373, 14),
  (1979, 3, 2512663423142933, 9),
  (1987, 1, 7949, 3),
  (1993, 1, 1299437, 3),
  (2003, 2, 16048037, 6),
  (2011, 2, 257125213181, 6),
  (2017, 1, 8069, 3),
  (2027, 1, 16217, 3),
  (2081, 1, 41621, 4),
  (2083, 1, 5082521, 4),
  (2089, 1, 83561, 4),
  (2099, 1, 92357, 4),
  (2113, 2, 17859077, 6),
  (2129, 5, 349919620094893193, 15),
  (2131, 1, 33584561, 4),
  (2137, 1, 1162529, 4),
  (2153, 6, 2788831083309200242013, 17),
  (2161, 2, 5006155313, 6),
  (2179, 2, 2070145877, 6),
  (2203, 2, 1591852553, 6)
]

private theorem valid_rows_5 : rows_5.all checkRow = true := by decide +kernel

private theorem cover_rows_5 :
    (List.range' 1921 300).all (coverPred rows_5) = true := by decide +kernel
private def rows_6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2243, 1, 71777, 4),
  (2251, 39, 167417239178893511071867043436536475912334455613528270581454256991108739634224685234857204917221886113154055696826340851358472802460029, 109),
  (2267, 2, 20557157, 6),
  (2273, 2, 7872446898461, 6),
  (2281, 2, 1019780357, 6),
  (2297, 58, 46061816933227693313095814717483764230801396774852025820766963206552429554760774048344217647379874206333978915986700517903526767796976386267258449377967423634426153534399570259442158894499350813429, 163),
  (2339, 1, 355529, 4),
  (2347, 1, 628997, 4),
  (2371, 1, 493169, 4),
  (2377, 1, 237701, 4),
  (2393, 2, 22905797, 6),
  (2411, 3, 17098242087821, 9),
  (2417, 1, 48341, 4),
  (2441, 3, 290893042421, 9),
  (2459, 1, 4150793, 4),
  (2467, 2, 754675037, 6),
  (2473, 2, 8244002693, 6)
]

private theorem valid_rows_6 : rows_6.all checkRow = true := by decide +kernel

private theorem cover_rows_6 :
    (List.range' 2221 300).all (coverPred rows_6) = true := by decide +kernel
private def rows_7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2521, 4, 4039163030448101, 12),
  (2531, 1, 20249, 4),
  (2539, 1, 101561, 4),
  (2579, 3, 2703468179148557, 9),
  (2593, 2, 2205356873, 6),
  (2609, 1, 52181, 4),
  (2617, 1, 73277, 4),
  (2633, 11, 70669735272858624921391920360067809131693, 32),
  (2657, 2, 28238597, 6),
  (2659, 2, 1640305193, 6),
  (2683, 1, 10733, 4),
  (2689, 6, 1571159776784818852320317, 18),
  (2699, 4, 7853680935921749, 12),
  (2707, 2, 3722547293, 6),
  (2713, 1, 10853, 4),
  (2729, 1, 54581, 4),
  (2731, 1, 305873, 4),
  (2753, 2, 30316037, 6),
  (2777, 1, 2288249, 4),
  (2801, 1, 22409, 4),
  (2803, 1, 11213, 4),
  (2819, 1, 293177, 4)
]

private theorem valid_rows_7 : rows_7.all checkRow = true := by decide +kernel

private theorem cover_rows_7 :
    (List.range' 2521 300).all (coverPred rows_7) = true := by decide +kernel
private def rows_8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2833, 1, 45329, 4),
  (2843, 1, 45021749, 4),
  (2851, 1, 250889, 4),
  (2857, 1, 1279937, 4),
  (2897, 5, 48156451652751924653, 15),
  (2939, 1, 199853, 4),
  (2953, 1, 11813, 4),
  (2963, 1, 896781581, 4),
  (2969, 1, 23753, 4),
  (2971, 2, 2236368435761, 7),
  (3001, 1, 48017, 4),
  (3011, 2, 7325752148357, 7),
  (3019, 5, 1003172357069164397, 15),
  (3041, 4, 142988777683616393, 12),
  (3049, 1, 12197, 4),
  (3067, 1, 12269, 4),
  (3083, 2, 38019557, 7),
  (3089, 11, 15354411221222354438776623661734242262048761, 33)
]

private theorem valid_rows_8 : rows_8.all checkRow = true := by decide +kernel

private theorem cover_rows_8 :
    (List.range' 2821 300).all (coverPred rows_8) = true := by decide +kernel
private def rows_9 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3121, 1, 162293, 4),
  (3137, 1, 25097, 4),
  (3163, 1, 12653, 4),
  (3169, 1, 126761, 4),
  (3187, 1, 50993, 4),
  (3203, 1, 9557753, 4),
  (3209, 2, 18206300009, 7),
  (3217, 2, 41396357, 7),
  (3251, 5, 2905191965845130009, 15),
  (3257, 2, 42432197, 7),
  (3259, 1, 13037, 4),
  (3299, 1, 26393, 4),
  (3307, 1, 13229, 4),
  (3313, 1, 6692261, 4),
  (3323, 2, 44169317, 7),
  (3329, 2, 6294712889, 7),
  (3331, 1, 1252457, 4),
  (3347, 10, 19759463390953464203380153044421397489, 30),
  (3361, 52, 466249865751550044398947543561619383822971855826172671352909803698365353140116968554843190483200694695958327708381614140792302817070399029896347971483449339703220478216878745583397726917, 153),
  (3371, 1, 2534993, 4)
]

private theorem valid_rows_9 : rows_9.all checkRow = true := by decide +kernel

private theorem cover_rows_9 :
    (List.range' 3121 300).all (coverPred rows_9) = true := by decide +kernel
private def rows_10 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3433, 2, 47141957, 7),
  (3449, 4, 10754404559491277, 13),
  (3457, 1, 13829, 4),
  (3467, 1, 27737, 4),
  (3491, 1, 69821, 4),
  (3499, 1, 13997, 4),
  (3529, 1, 183509, 4),
  (3539, 1, 2491457, 4),
  (3547, 1, 18955169, 4),
  (3571, 1, 553747829, 4),
  (3593, 1, 71861, 4),
  (3617, 2, 2250222509, 7),
  (3643, 2, 53085797, 7),
  (3659, 1, 468353, 4),
  (3673, 5, 2674019888338438373, 16),
  (3691, 1, 103349, 4),
  (3697, 10, 362500072705298946294745401610436917241, 30)
]

private theorem valid_rows_10 : rows_10.all checkRow = true := by decide +kernel

private theorem cover_rows_10 :
    (List.range' 3421 300).all (coverPred rows_10) = true := by decide +kernel
private def rows_11 : List (ℕ × ℕ × ℕ × ℕ) := [
  (3739, 1, 14957, 4),
  (3761, 22, 11775463847006185462704845590179539312515085215631174963858466070276515239778801317, 66),
  (3769, 1, 15077, 4),
  (3779, 1, 166502741, 4),
  (3793, 1, 15173, 4),
  (3803, 2, 6826445849, 7),
  (3833, 1, 20360897, 4),
  (3851, 1, 30809, 4),
  (3881, 1, 124193, 4),
  (3889, 1, 108893, 4),
  (3907, 1, 15629, 4),
  (3923, 1, 4315301, 4),
  (3929, 1, 181079753, 4),
  (3931, 1, 298757, 4),
  (3947, 2, 23498203082297, 7),
  (4001, 1, 4113029, 4),
  (4003, 9, 427178953034619932027369886581904503801, 28),
  (4019, 17, 11768556143628767928424358316534575587949477103241283067608169449, 52)
]

private theorem valid_rows_11 : rows_11.all checkRow = true := by decide +kernel

private theorem cover_rows_11 :
    (List.range' 3721 300).all (coverPred rows_11) = true := by decide +kernel
private def rows_12 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4027, 1, 64433, 4),
  (4049, 6, 123379978989833643369629, 19),
  (4051, 1, 11634473, 4),
  (4057, 1, 16229, 4),
  (4073, 3, 194326537260893, 10),
  (4091, 7, 186334753254947190745433530397, 22),
  (4099, 3, 48209407609301, 10),
  (4129, 7, 81841611349059695690716037, 22),
  (4139, 1, 33113, 4),
  (4153, 3, 2865139583081, 10),
  (4177, 6, 594846450231707608736369, 19),
  (4201, 1, 4100177, 4),
  (4211, 3, 4181612172137, 10),
  (4217, 1, 2563937, 4),
  (4219, 1, 168761, 4),
  (4241, 2, 503610269, 7),
  (4243, 3, 507209261062481, 10),
  (4259, 3, 475268736462809, 10),
  (4273, 1, 17093, 4),
  (4283, 1, 5276657, 4),
  (4289, 1, 3997349, 4),
  (4297, 1, 17189, 4)
]

private theorem valid_rows_12 : rows_12.all checkRow = true := by decide +kernel

private theorem cover_rows_12 :
    (List.range' 4021 300).all (coverPred rows_12) = true := by decide +kernel
private def rows_13 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4337, 1, 242873, 4),
  (4339, 2, 252431356769, 7),
  (4363, 1, 44781833, 4),
  (4409, 1, 2151593, 4),
  (4441, 1, 2071371221, 4),
  (4451, 1, 1437405941, 4),
  (4457, 11, 7224374681526748129532279565845392414863533, 34),
  (4481, 9, 661394141559952810930655073092150669, 28),
  (4483, 1, 233117, 4),
  (4507, 1, 5534597, 4),
  (4513, 3, 367668134789, 10),
  (4523, 1, 524669, 4),
  (4547, 4, 12384494749135325933, 13),
  (4561, 11, 483456511069285224966884510466514317104684489, 34),
  (4603, 1, 18413, 4)
]

private theorem valid_rows_13 : rows_13.all checkRow = true := by decide +kernel

private theorem cover_rows_13 :
    (List.range' 4321 300).all (coverPred rows_13) = true := by decide +kernel
private def rows_14 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4643, 7, 170598836650079675030855850842597, 22),
  (4649, 42, 6330276010863725933144471341092905934637926109324461352875739901535298532638584458660175620278753748288273294199382733511085262787231677106784839563492102993, 129),
  (4651, 2, 425021626049, 7),
  (4657, 2, 86750597, 7),
  (4673, 4, 13351841108229149, 13),
  (4691, 1, 37529, 4),
  (4721, 4, 1206103795439430269, 13),
  (4723, 1, 5459789, 4),
  (4729, 1, 18917, 4),
  (4787, 1, 325517, 4),
  (4793, 7, 3254168448374299835304959993, 22),
  (4801, 1, 5377121, 4),
  (4817, 1, 1483637, 4),
  (4889, 1, 1799153, 4)
]

private theorem valid_rows_14 : rows_14.all checkRow = true := by decide +kernel

private theorem cover_rows_14 :
    (List.range' 4621 300).all (coverPred rows_14) = true := by decide +kernel
private def rows_15 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4931, 1, 98621, 4),
  (4937, 1, 631937, 4),
  (4969, 1, 496901, 4),
  (4987, 1, 19949, 4),
  (4993, 1, 19973, 4),
  (5003, 2, 100120037, 7),
  (5009, 1, 400721, 4),
  (5011, 34, 85303843928034409332761392528920923675410086616239433051241762315159610341962689677497823871193444689786082598999506605787179977, 105),
  (5051, 5, 12453654497468490350789, 16),
  (5059, 1, 202361, 4),
  (5081, 10, 3211071532986832970576115016438634064281, 32),
  (5099, 1, 54804053, 4),
  (5107, 1, 7680929, 4),
  (5113, 1, 6033341, 4),
  (5147, 2, 105966437, 7),
  (5153, 1, 27991097, 4),
  (5171, 1, 103421, 4),
  (5179, 1, 20717, 4)
]

private theorem valid_rows_15 : rows_15.all checkRow = true := by decide +kernel

private theorem cover_rows_15 :
    (List.range' 4921 280).all (coverPred rows_15) = true := by decide +kernel

private theorem exists_valid_row {q : ℕ} (hq : q.Prime) (hlo : 420 < q) (hhi : q ≤ 5200)
    (hcls : q % 8 = 1 ∨ q % 8 = 3) :
    ∃ r : ℕ × ℕ × ℕ × ℕ, r.1 = q ∧ checkRow r = true := by
  by_cases hb_0 : q ≤ 720
  · exact extract_from_block valid_rows_0 cover_rows_0 hq (by omega) (by omega) hcls
  by_cases hb_1 : q ≤ 1020
  · exact extract_from_block valid_rows_1 cover_rows_1 hq (by omega) (by omega) hcls
  by_cases hb_2 : q ≤ 1320
  · exact extract_from_block valid_rows_2 cover_rows_2 hq (by omega) (by omega) hcls
  by_cases hb_3 : q ≤ 1620
  · exact extract_from_block valid_rows_3 cover_rows_3 hq (by omega) (by omega) hcls
  by_cases hb_4 : q ≤ 1920
  · exact extract_from_block valid_rows_4 cover_rows_4 hq (by omega) (by omega) hcls
  by_cases hb_5 : q ≤ 2220
  · exact extract_from_block valid_rows_5 cover_rows_5 hq (by omega) (by omega) hcls
  by_cases hb_6 : q ≤ 2520
  · exact extract_from_block valid_rows_6 cover_rows_6 hq (by omega) (by omega) hcls
  by_cases hb_7 : q ≤ 2820
  · exact extract_from_block valid_rows_7 cover_rows_7 hq (by omega) (by omega) hcls
  by_cases hb_8 : q ≤ 3120
  · exact extract_from_block valid_rows_8 cover_rows_8 hq (by omega) (by omega) hcls
  by_cases hb_9 : q ≤ 3420
  · exact extract_from_block valid_rows_9 cover_rows_9 hq (by omega) (by omega) hcls
  by_cases hb_10 : q ≤ 3720
  · exact extract_from_block valid_rows_10 cover_rows_10 hq (by omega) (by omega) hcls
  by_cases hb_11 : q ≤ 4020
  · exact extract_from_block valid_rows_11 cover_rows_11 hq (by omega) (by omega) hcls
  by_cases hb_12 : q ≤ 4320
  · exact extract_from_block valid_rows_12 cover_rows_12 hq (by omega) (by omega) hcls
  by_cases hb_13 : q ≤ 4620
  · exact extract_from_block valid_rows_13 cover_rows_13 hq (by omega) (by omega) hcls
  by_cases hb_14 : q ≤ 4920
  · exact extract_from_block valid_rows_14 cover_rows_14 hq (by omega) (by omega) hcls
  exact extract_from_block valid_rows_15 cover_rows_15 hq (by omega) (by omega) hcls

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2.H1 := by
  intro q hq hlo hhi
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  have hmod8 : (q % 8 = 1 ∨ q % 8 = 3) ∨ (q % 8 = 5 ∨ q % 8 = 7) := by
    rw [Nat.odd_iff] at hodd
    omega
  rcases hmod8 with h13 | h57
  · obtain ⟨r, hrq, hchk⟩ := exists_valid_row hq hlo hhi h13
    exact witness_of_valid_row hq hlo hrq hchk
  · have hnf5 : ¬ 5 ∣ q := fun hd5 => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp hd5
      omega
    obtain ⟨x, y, hx3, hy3, hx5, hy5, hxy⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R2.aurifeuille q h57 hnf5
    exact ⟨1, x, y, by decide, by decide, hx3, hy3, hx5, hy5, by simpa using hxy⟩
