import OMAStatements.S_oeis_a248736

namespace OMA.S_oeis_a248736

private abbrev BoundedPartition (d m : ℕ) :=
  {p : Nat.Partition m // ∀ i ∈ p.parts, i ≤ d}

private noncomputable def boundedCount (d m : ℕ) : ℕ :=
  Nat.card (BoundedPartition d m)

private theorem boundedCount_zero (m : ℕ) :
    boundedCount 0 m = if m = 0 then 1 else 0 := by
  have emptyParts (p : BoundedPartition 0 m) : p.1.parts = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro i hi
    exact (p.1.parts_pos hi).not_ge (p.2 i hi)
  by_cases hm : m = 0
  · subst m
    let p : BoundedPartition 0 0 := ⟨default, by simp⟩
    let : Nonempty (BoundedPartition 0 0) := ⟨p⟩
    let : Subsingleton (BoundedPartition 0 0) := inferInstance
    simp only [boundedCount]
    exact Nat.card_unique
  · let : IsEmpty (BoundedPartition 0 m) := ⟨fun p =>
      hm (by simpa [emptyParts p] using p.1.parts_sum.symm)⟩
    simp [boundedCount, hm]

private theorem boundedCount_succ (d m : ℕ) :
    boundedCount (d + 1) m = boundedCount d m +
      (if d + 1 ≤ m then boundedCount (d + 1) (m - (d + 1)) else 0) := by
  classical
  let HasPart (p : BoundedPartition (d + 1) m) := d + 1 ∈ p.1.parts
  have without :
      {p : BoundedPartition (d + 1) m // ¬ HasPart p} ≃ BoundedPartition d m := by
    refine (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : Nat.Partition m => ∀ i ∈ p.parts, i ≤ d + 1)
      (fun p => d + 1 ∉ p.parts)).trans (Equiv.subtypeEquivRight fun p => ?_)
    constructor
    · rintro ⟨hle, hnot⟩ i hi
      have h := hle i hi
      have hne : i ≠ d + 1 := fun e => hnot (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => (h i hi).trans (Nat.le_succ _), fun hi => by
        have := h _ hi
        omega⟩
  have splitCount := Nat.card_congr (Equiv.sumCompl HasPart).symm
  rw [Nat.card_sum, Nat.card_congr without] at splitCount
  by_cases hm : d + 1 ≤ m
  · let e := Nat.Partition.partitionWithPartEquiv (by omega : 1 ≤ d + 1) hm
    have withPart :
        {p : BoundedPartition (d + 1) m // HasPart p} ≃
          BoundedPartition (d + 1) (m - (d + 1)) := by
      have reorder : {p : BoundedPartition (d + 1) m // HasPart p} ≃
          {p : {p : Nat.Partition m // d + 1 ∈ p.parts} // ∀ i ∈ p.1.parts, i ≤ d + 1} :=
        { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
          invFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
          left_inv := fun p => rfl
          right_inv := fun p => rfl }
      refine reorder.trans (e.subtypeEquiv fun p => ?_)
      have herase : (e p).parts = p.1.parts.erase (d + 1) := by simp [e]
      rw [herase]
      constructor
      · exact fun h i hi => h i (Multiset.erase_subset _ _ hi)
      · intro h i hi
        have hmem : i ∈ (d + 1) ::ₘ p.1.parts.erase (d + 1) :=
          (Multiset.cons_erase p.2).symm ▸ hi
        rcases Multiset.mem_cons.mp hmem with rfl | hi'
        · exact le_rfl
        · exact h i hi'
    rw [Nat.card_congr withPart] at splitCount
    simpa [boundedCount, hm, Nat.add_comm] using splitCount
  · let : IsEmpty {p : BoundedPartition (d + 1) m // HasPart p} :=
      ⟨fun p => hm (p.1.1.le_of_mem_parts p.2)⟩
    simpa [boundedCount, hm] using splitCount

private theorem boundedCount_self (m : ℕ) : boundedCount m m = partitionCount m := by
  rw [boundedCount, partitionCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun p => fun _ hi => p.le_of_mem_parts hi)

open Real in
private theorem exp_bounds :
    (60 : ℝ) * sqrt 48 * 10 ^ (6 : ℕ) < exp (π * sqrt 40) ∧
    exp (π * sqrt 40) < (60 : ℝ) * sqrt 48 * 10 ^ (7 : ℕ) := by
  have hsLower : (1581 / 250 : ℝ) < sqrt 40 :=
    (lt_sqrt (by norm_num)).2 (by norm_num)
  have hsUpper : sqrt 40 < (633 / 100 : ℝ) :=
    (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hxLower : (993 / 50 : ℝ) < π * sqrt 40 := calc
    _ < 3.1415 * (1581 / 250 : ℝ) := by norm_num
    _ < _ := by gcongr; exact pi_gt_d4
  have hxUpper : π * sqrt 40 < 20 := calc
    _ < 3.1416 * (633 / 100 : ℝ) := by gcongr; exact pi_lt_d4
    _ < _ := by norm_num
  have h48Lower : (6 : ℝ) < sqrt 48 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h48Upper : sqrt 48 < (7 : ℝ) := (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hSmall : (2699 / 1000 : ℝ) < exp (993 / 1000) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : 0 ≤ (993 / 1000 : ℝ)) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hLarge : exp 1 < (11 / 4 : ℝ) := exp_one_lt_d9.trans (by norm_num)
  constructor
  · calc
      _ < 60 * 7 * (10 : ℝ) ^ (6 : ℕ) := by gcongr
      _ < (2699 / 1000 : ℝ) ^ (20 : ℕ) := by norm_num
      _ < exp (993 / 1000) ^ (20 : ℕ) := by gcongr
      _ = exp (993 / 50) := by rw [← exp_nat_mul]; norm_num
      _ < _ := exp_lt_exp.mpr hxLower
  · calc
      _ < exp 20 := exp_lt_exp.mpr hxUpper
      _ = exp 1 ^ (20 : ℕ) := by rw [← exp_nat_mul]; norm_num
      _ < (11 / 4 : ℝ) ^ (20 : ℕ) := by gcongr
      _ < 60 * 6 * (10 : ℝ) ^ (7 : ℕ) := by norm_num
      _ < _ := by gcongr

open Real in
private theorem logThreshold (k : ℕ) :
    exp ((k : ℝ) * log 10 + log 48 / 2 + log 60) =
      (60 : ℝ) * sqrt 48 * 10 ^ k := by
  rw [exp_add, exp_add, exp_nat_mul, ← log_sqrt (by norm_num : (0 : ℝ) ≤ 48),
    exp_log (by norm_num : (0 : ℝ) < 10), exp_log (by positivity : 0 < sqrt 48),
    exp_log (by norm_num : (0 : ℝ) < 60)]
  ring

open Real in
private theorem predictedDigits_sixty : predictedDigits 60 1 = 7 := by
  have hmul : sqrt (2 / 3 : ℝ) * sqrt 60 = sqrt 40 := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  have hlog : 0 < log (10 : ℝ) := log_pos (by norm_num)
  obtain ⟨hl, hu⟩ := exp_bounds
  rw [← logThreshold 6, exp_lt_exp] at hl
  rw [← logThreshold 7, exp_lt_exp] at hu
  unfold predictedDigits
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, one_mul, mul_assoc, hmul]
  apply Int.ceil_eq_iff.mpr
  norm_num
  constructor
  · apply (lt_div_iff₀ hlog).2
    push_cast at hl
    linarith
  · apply (div_le_iff₀ hlog).2
    push_cast at hu
    linarith

/-- One cell of the new row, summing the old counts over possible copies of the new part. -/
private def includePart (part : ℕ) (previous : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, total =>
    previous[total]?.getD 0 +
      if part ≤ total then includePart part previous fuel (total - part) else 0

private theorem includePart_correct (d : ℕ) (previous : List ℕ)
    (hprevious : ∀ total < 61, previous[total]?.getD 0 = boundedCount d total)
    (fuel total : ℕ) (ht : total < 61) (hf : total < fuel) :
    includePart (d + 1) previous fuel total = boundedCount (d + 1) total := by
  induction fuel generalizing total with
  | zero => omega
  | succ fuel ih =>
    rw [includePart, boundedCount_succ, hprevious total ht]
    split_ifs
    · rw [ih (total - (d + 1)) (by omega) (by omega)]
    · rfl

private def initialRow : List ℕ :=
  (List.range 61).map fun total => if total = 0 then 1 else 0

private theorem initialRow_correct :
    ∀ total < 61, initialRow[total]?.getD 0 = boundedCount 0 total := by
  intro total ht
  simp [initialRow, List.getElem?_range ht, boundedCount_zero]

/-- Advance from part bound `start` by adding the next `steps` part sizes. -/
private def advanceRows (start : ℕ) (previous : List ℕ) : ℕ → List ℕ
  | 0 => previous
  | steps + 1 =>
    (List.range 61).map (includePart (start + steps + 1) (advanceRows start previous steps) 61)

private theorem advanceRows_correct (start steps : ℕ) (previous : List ℕ)
    (hprevious : ∀ total < 61, previous[total]?.getD 0 = boundedCount start total) :
    ∀ total < 61, (advanceRows start previous steps)[total]?.getD 0 =
      boundedCount (start + steps) total := by
  induction steps with
  | zero => simpa [advanceRows] using hprevious
  | succ steps ih =>
    intro total ht
    rw [advanceRows, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.getD_some, Nat.add_succ]
    exact includePart_correct (start + steps) (advanceRows start previous steps) ih 61 total ht ht

private theorem row_correct_of_check (start steps : ℕ) (previous row : List ℕ)
    (hprevious : ∀ total < 61, previous[total]?.getD 0 = boundedCount start total)
    (hrow : advanceRows start previous steps = row) :
    ∀ total < 61, row[total]?.getD 0 = boundedCount (start + steps) total := by
  rw [← hrow]
  exact advanceRows_correct start steps previous hprevious

-- The numerical certificate stores intermediate rows to keep kernel reduction small.
-- Each row is checked from the preceding row by the same recurrence.

private def row1 : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row1_correct :
    ∀ total < 61, row1[total]?.getD 0 = boundedCount 1 total :=
  row_correct_of_check 0 1 initialRow row1 initialRow_correct (by decide)

private def row2 : List ℕ :=
  [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14,
   14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25,
   25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row2_correct :
    ∀ total < 61, row2[total]?.getD 0 = boundedCount 2 total :=
  row_correct_of_check 1 1 row1 row2 row1_correct (by decide)

private def row3 : List ℕ :=
  [1, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 19, 21, 24, 27, 30, 33, 37, 40, 44, 48, 52, 56,
   61, 65, 70, 75, 80, 85, 91, 96, 102, 108, 114, 120, 127, 133, 140, 147, 154, 161, 169,
   176, 184, 192, 200, 208, 217, 225, 234, 243, 252, 261, 271, 280, 290, 300, 310, 320, 331]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row3_correct :
    ∀ total < 61, row3[total]?.getD 0 = boundedCount 3 total :=
  row_correct_of_check 2 1 row2 row3 row2_correct (by decide)

private def row4 : List ℕ :=
  [1, 1, 2, 3, 5, 6, 9, 11, 15, 18, 23, 27, 34, 39, 47, 54, 64, 72, 84, 94, 108, 120, 136,
   150, 169, 185, 206, 225, 249, 270, 297, 321, 351, 378, 411, 441, 478, 511, 551, 588, 632,
   672, 720, 764, 816, 864, 920, 972, 1033, 1089, 1154, 1215, 1285, 1350, 1425, 1495, 1575,
   1650, 1735, 1815, 1906]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row4_correct :
    ∀ total < 61, row4[total]?.getD 0 = boundedCount 4 total :=
  row_correct_of_check 3 1 row3 row4 row3_correct (by decide)

private def row6 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 14, 20, 26, 35, 44, 58, 71, 90, 110, 136, 163, 199, 235, 282, 331,
   391, 454, 532, 612, 709, 811, 931, 1057, 1206, 1360, 1540, 1729, 1945, 2172, 2432, 2702,
   3009, 3331, 3692, 4070, 4494, 4935, 5427, 5942, 6510, 7104, 7760, 8442, 9192, 9975,
   10829, 11720, 12692, 13702, 14800, 15944, 17180, 18467, 19858]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row6_correct :
    ∀ total < 61, row6[total]?.getD 0 = boundedCount 6 total :=
  row_correct_of_check 4 2 row4 row6 row4_correct (by decide)

private def row8 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 29, 40, 52, 70, 89, 116, 146, 186, 230, 288, 352, 434, 525,
   638, 764, 919, 1090, 1297, 1527, 1801, 2104, 2462, 2857, 3319, 3828, 4417, 5066, 5812,
   6630, 7564, 8588, 9749, 11018, 12450, 14012, 15765, 17674, 19805, 22122, 24699, 27493,
   30588, 33940, 37638, 41635, 46031, 50774, 55974, 61575, 67696, 74280, 81457]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row8_correct :
    ∀ total < 61, row8[total]?.getD 0 = boundedCount 8 total :=
  row_correct_of_check 6 2 row6 row8 row6_correct (by decide)

private def row10 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653,
   807, 984, 1204, 1455, 1761, 2112, 2534, 3015, 3590, 4242, 5013, 5888, 6912, 8070, 9418,
   10936, 12690, 14663, 16928, 19466, 22367, 25608, 29292, 33401, 38047, 43214, 49037,
   55494, 62740, 70760, 79725, 89623, 100654, 112804, 126299, 141136, 157564, 175586, 195491]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row10_correct :
    ∀ total < 61, row10[total]?.getD 0 = boundedCount 10 total :=
  row_correct_of_check 8 2 row8 row10 row8_correct (by decide)

private def row12 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 100, 133, 172, 224, 285, 366, 460, 582,
   725, 905, 1116, 1380, 1686, 2063, 2503, 3036, 3655, 4401, 5262, 6290, 7476, 8877, 10489,
   12384, 14552, 17084, 19978, 23334, 27156, 31570, 36578, 42333, 48849, 56297, 64707,
   74287, 85067, 97299, 111036, 126560, 143948, 163540, 185425, 210005, 237405, 268079,
   302196, 340293]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row12_correct :
    ∀ total < 61, row12[total]?.getD 0 = boundedCount 12 total :=
  row_correct_of_check 10 2 row10 row12 row10_correct (by decide)

private def row15 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 230, 295, 381, 483, 615,
   773, 972, 1210, 1508, 1861, 2297, 2815, 3446, 4192, 5096, 6158, 7434, 8932, 10715, 12801,
   15272, 18148, 21535, 25469, 30073, 35401, 41612, 48772, 57080, 66634, 77667, 90316,
   104875, 121510, 140587, 162331, 187175, 215415, 247587, 284054, 325472, 372311, 425349,
   485184, 552767]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row15_correct :
    ∀ total < 61, row15[total]?.getD 0 = boundedCount 15 total :=
  row_correct_of_check 12 3 row12 row15 row12_correct (by decide)

private def row18 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 489, 625,
   788, 995, 1243, 1556, 1928, 2391, 2943, 3621, 4426, 5409, 6570, 7976, 9635, 11626, 13968,
   16765, 20040, 23928, 28472, 33834, 40080, 47420, 55940, 65907, 77449, 90889, 106408,
   124418, 145149, 169120, 196648, 228364, 264691, 306421, 354091, 408687, 470914, 541971,
   622771, 714802]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row18_correct :
    ∀ total < 61, row18[total]?.getD 0 = boundedCount 18 total :=
  row_correct_of_check 15 3 row15 row18 row15_correct (by decide)

private def row21 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1001, 1253, 1571, 1951, 2424, 2991, 3688, 4520, 5537, 6745, 8210, 9948, 12038,
   14510, 17469, 20953, 25100, 29973, 35741, 42496, 50460, 59755, 70667, 83372, 98222,
   115463, 135550, 158800, 185794, 216965, 253033, 294574, 342505, 397566, 460915, 533523,
   616825, 712083, 821104]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row21_correct :
    ∀ total < 61, row21[total]?.getD 0 = boundedCount 21 total :=
  row_correct_of_check 18 3 row18 row21 row18_correct (by decide)

private def row25 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2435, 3008, 3714, 4558, 5592, 6823, 8319, 10098, 12243,
   14786, 17838, 21442, 25743, 30812, 36830, 43899, 52259, 62049, 73578, 87047, 102844,
   121248, 142765, 167762, 196888, 230647, 269857, 315190, 367697, 428256, 498203, 578700,
   671428, 777904, 900267]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row25_correct :
    ∀ total < 61, row25[total]?.getD 0 = boundedCount 25 total :=
  row_correct_of_check 21 4 row21 row25 row21_correct (by decide)

private def row30 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6841, 8347, 10139, 12303,
   14871, 17958, 21607, 25970, 31118, 37241, 44444, 52979, 62989, 74802, 88626, 104874,
   123839, 146061, 171928, 202139, 237229, 278083, 325423, 380392, 443938, 517527, 602422,
   700478, 813360, 943442]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row30_correct :
    ∀ total < 61, row30[total]?.getD 0 = boundedCount 30 total :=
  row_correct_of_check 25 5 row25 row30 row25_correct (by decide)

private def row36 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21636, 26013, 31181, 37331, 44571, 53155, 63231, 75130, 89067, 105461,
   124615, 147078, 173253, 203853, 239435, 280905, 329016, 384943, 449679, 524736, 611440,
   711714, 827312, 960704]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row36_correct :
    ∀ total < 61, row36[total]?.getD 0 = boundedCount 36 total :=
  row_correct_of_check 30 6 row30 row36 row30_correct (by decide)

private def row42 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63260, 75173, 89130, 105551,
   124742, 147254, 173495, 204181, 239876, 281492, 329792, 385960, 451004, 526450, 613646,
   714536, 830905, 965255]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row42_correct :
    ∀ total < 61, row42[total]?.getD 0 = boundedCount 42 total :=
  row_correct_of_check 36 6 row36 row42 row36_correct (by decide)

private def row48 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558,
   124754, 147273, 173524, 204224, 239939, 281582, 329919, 386136, 451246, 526778, 614087,
   715123, 831681, 966272]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row48_correct :
    ∀ total < 61, row48[total]?.getD 0 = boundedCount 48 total :=
  row_correct_of_check 42 6 row42 row48 row42_correct (by decide)

private def row54 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558,
   124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451275, 526821, 614150,
   715213, 831808, 966448]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row54_correct :
    ∀ total < 61, row54[total]?.getD 0 = boundedCount 54 total :=
  row_correct_of_check 48 6 row48 row54 row48_correct (by decide)

private def row60 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627,
   792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310,
   14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558,
   124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154,
   715220, 831820, 966467]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem row60_correct :
    ∀ total < 61, row60[total]?.getD 0 = boundedCount 60 total :=
  row_correct_of_check 54 6 row54 row60 row54_correct (by decide)

private theorem partitionCount_sixty : partitionCount 60 = 966467 := by
  rw [← boundedCount_self]
  exact (row60_correct 60 (by decide)).symm.trans (by decide)

private theorem partitionDigits_sixty : partitionDigits 60 1 = 6 := by
  rw [partitionDigits, pow_one, partitionCount_sixty]
  decide

end OMA.S_oeis_a248736

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a248736.main) := by
  intro h
  have he := h 60 1 (by decide)
  rw [OMA.S_oeis_a248736.partitionDigits_sixty, OMA.S_oeis_a248736.predictedDigits_sixty] at he
  norm_num at he
