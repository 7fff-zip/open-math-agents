import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1

-- Step RowlandSequence.rowland_generates_all_odd_primes.R1.H1: hypothesis H1 of reduction RowlandSequence.rowland_generates_all_odd_primes.R1
-- Credit: @dogaozden

theorem OMA.Rowland.table :
    RowlandSequence.rowlandSeq 6 = 18 ∧ RowlandSequence.rowlandSeq 5 = 15 ∧
    RowlandSequence.rowlandSeq 5 = 15 ∧ RowlandSequence.rowlandSeq 4 = 10 ∧
    RowlandSequence.rowlandSeq 105 = 315 ∧ RowlandSequence.rowlandSeq 104 = 308 ∧
    RowlandSequence.rowlandSeq 11 = 33 ∧ RowlandSequence.rowlandSeq 10 = 22 ∧
    RowlandSequence.rowlandSeq 117 = 351 ∧ RowlandSequence.rowlandSeq 116 = 338 := by
  have s1 : RowlandSequence.rowlandSeq 1 = 7 := rfl
  have s2 : RowlandSequence.rowlandSeq 2 = 8 := by
    rw [show RowlandSequence.rowlandSeq 2 = RowlandSequence.rowlandSeq 1 + Nat.gcd 2 (RowlandSequence.rowlandSeq 1) from rfl, s1]
    norm_num
  have s3 : RowlandSequence.rowlandSeq 3 = 9 := by
    rw [show RowlandSequence.rowlandSeq 3 = RowlandSequence.rowlandSeq 2 + Nat.gcd 3 (RowlandSequence.rowlandSeq 2) from rfl, s2]
    norm_num
  have s4 : RowlandSequence.rowlandSeq 4 = 10 := by
    rw [show RowlandSequence.rowlandSeq 4 = RowlandSequence.rowlandSeq 3 + Nat.gcd 4 (RowlandSequence.rowlandSeq 3) from rfl, s3]
    norm_num
  have s5 : RowlandSequence.rowlandSeq 5 = 15 := by
    rw [show RowlandSequence.rowlandSeq 5 = RowlandSequence.rowlandSeq 4 + Nat.gcd 5 (RowlandSequence.rowlandSeq 4) from rfl, s4]
    norm_num
  have s6 : RowlandSequence.rowlandSeq 6 = 18 := by
    rw [show RowlandSequence.rowlandSeq 6 = RowlandSequence.rowlandSeq 5 + Nat.gcd 6 (RowlandSequence.rowlandSeq 5) from rfl, s5]
    norm_num
  have s7 : RowlandSequence.rowlandSeq 7 = 19 := by
    rw [show RowlandSequence.rowlandSeq 7 = RowlandSequence.rowlandSeq 6 + Nat.gcd 7 (RowlandSequence.rowlandSeq 6) from rfl, s6]
    norm_num
  have s8 : RowlandSequence.rowlandSeq 8 = 20 := by
    rw [show RowlandSequence.rowlandSeq 8 = RowlandSequence.rowlandSeq 7 + Nat.gcd 8 (RowlandSequence.rowlandSeq 7) from rfl, s7]
    norm_num
  have s9 : RowlandSequence.rowlandSeq 9 = 21 := by
    rw [show RowlandSequence.rowlandSeq 9 = RowlandSequence.rowlandSeq 8 + Nat.gcd 9 (RowlandSequence.rowlandSeq 8) from rfl, s8]
    norm_num
  have s10 : RowlandSequence.rowlandSeq 10 = 22 := by
    rw [show RowlandSequence.rowlandSeq 10 = RowlandSequence.rowlandSeq 9 + Nat.gcd 10 (RowlandSequence.rowlandSeq 9) from rfl, s9]
    norm_num
  have s11 : RowlandSequence.rowlandSeq 11 = 33 := by
    rw [show RowlandSequence.rowlandSeq 11 = RowlandSequence.rowlandSeq 10 + Nat.gcd 11 (RowlandSequence.rowlandSeq 10) from rfl, s10]
    norm_num
  have s12 : RowlandSequence.rowlandSeq 12 = 36 := by
    rw [show RowlandSequence.rowlandSeq 12 = RowlandSequence.rowlandSeq 11 + Nat.gcd 12 (RowlandSequence.rowlandSeq 11) from rfl, s11]
    norm_num
  have s13 : RowlandSequence.rowlandSeq 13 = 37 := by
    rw [show RowlandSequence.rowlandSeq 13 = RowlandSequence.rowlandSeq 12 + Nat.gcd 13 (RowlandSequence.rowlandSeq 12) from rfl, s12]
    norm_num
  have s14 : RowlandSequence.rowlandSeq 14 = 38 := by
    rw [show RowlandSequence.rowlandSeq 14 = RowlandSequence.rowlandSeq 13 + Nat.gcd 14 (RowlandSequence.rowlandSeq 13) from rfl, s13]
    norm_num
  have s15 : RowlandSequence.rowlandSeq 15 = 39 := by
    rw [show RowlandSequence.rowlandSeq 15 = RowlandSequence.rowlandSeq 14 + Nat.gcd 15 (RowlandSequence.rowlandSeq 14) from rfl, s14]
    norm_num
  have s16 : RowlandSequence.rowlandSeq 16 = 40 := by
    rw [show RowlandSequence.rowlandSeq 16 = RowlandSequence.rowlandSeq 15 + Nat.gcd 16 (RowlandSequence.rowlandSeq 15) from rfl, s15]
    norm_num
  have s17 : RowlandSequence.rowlandSeq 17 = 41 := by
    rw [show RowlandSequence.rowlandSeq 17 = RowlandSequence.rowlandSeq 16 + Nat.gcd 17 (RowlandSequence.rowlandSeq 16) from rfl, s16]
    norm_num
  have s18 : RowlandSequence.rowlandSeq 18 = 42 := by
    rw [show RowlandSequence.rowlandSeq 18 = RowlandSequence.rowlandSeq 17 + Nat.gcd 18 (RowlandSequence.rowlandSeq 17) from rfl, s17]
    norm_num
  have s19 : RowlandSequence.rowlandSeq 19 = 43 := by
    rw [show RowlandSequence.rowlandSeq 19 = RowlandSequence.rowlandSeq 18 + Nat.gcd 19 (RowlandSequence.rowlandSeq 18) from rfl, s18]
    norm_num
  have s20 : RowlandSequence.rowlandSeq 20 = 44 := by
    rw [show RowlandSequence.rowlandSeq 20 = RowlandSequence.rowlandSeq 19 + Nat.gcd 20 (RowlandSequence.rowlandSeq 19) from rfl, s19]
    norm_num
  have s21 : RowlandSequence.rowlandSeq 21 = 45 := by
    rw [show RowlandSequence.rowlandSeq 21 = RowlandSequence.rowlandSeq 20 + Nat.gcd 21 (RowlandSequence.rowlandSeq 20) from rfl, s20]
    norm_num
  have s22 : RowlandSequence.rowlandSeq 22 = 46 := by
    rw [show RowlandSequence.rowlandSeq 22 = RowlandSequence.rowlandSeq 21 + Nat.gcd 22 (RowlandSequence.rowlandSeq 21) from rfl, s21]
    norm_num
  have s23 : RowlandSequence.rowlandSeq 23 = 69 := by
    rw [show RowlandSequence.rowlandSeq 23 = RowlandSequence.rowlandSeq 22 + Nat.gcd 23 (RowlandSequence.rowlandSeq 22) from rfl, s22]
    norm_num
  have s24 : RowlandSequence.rowlandSeq 24 = 72 := by
    rw [show RowlandSequence.rowlandSeq 24 = RowlandSequence.rowlandSeq 23 + Nat.gcd 24 (RowlandSequence.rowlandSeq 23) from rfl, s23]
    norm_num
  have s25 : RowlandSequence.rowlandSeq 25 = 73 := by
    rw [show RowlandSequence.rowlandSeq 25 = RowlandSequence.rowlandSeq 24 + Nat.gcd 25 (RowlandSequence.rowlandSeq 24) from rfl, s24]
    norm_num
  have s26 : RowlandSequence.rowlandSeq 26 = 74 := by
    rw [show RowlandSequence.rowlandSeq 26 = RowlandSequence.rowlandSeq 25 + Nat.gcd 26 (RowlandSequence.rowlandSeq 25) from rfl, s25]
    norm_num
  have s27 : RowlandSequence.rowlandSeq 27 = 75 := by
    rw [show RowlandSequence.rowlandSeq 27 = RowlandSequence.rowlandSeq 26 + Nat.gcd 27 (RowlandSequence.rowlandSeq 26) from rfl, s26]
    norm_num
  have s28 : RowlandSequence.rowlandSeq 28 = 76 := by
    rw [show RowlandSequence.rowlandSeq 28 = RowlandSequence.rowlandSeq 27 + Nat.gcd 28 (RowlandSequence.rowlandSeq 27) from rfl, s27]
    norm_num
  have s29 : RowlandSequence.rowlandSeq 29 = 77 := by
    rw [show RowlandSequence.rowlandSeq 29 = RowlandSequence.rowlandSeq 28 + Nat.gcd 29 (RowlandSequence.rowlandSeq 28) from rfl, s28]
    norm_num
  have s30 : RowlandSequence.rowlandSeq 30 = 78 := by
    rw [show RowlandSequence.rowlandSeq 30 = RowlandSequence.rowlandSeq 29 + Nat.gcd 30 (RowlandSequence.rowlandSeq 29) from rfl, s29]
    norm_num
  have s31 : RowlandSequence.rowlandSeq 31 = 79 := by
    rw [show RowlandSequence.rowlandSeq 31 = RowlandSequence.rowlandSeq 30 + Nat.gcd 31 (RowlandSequence.rowlandSeq 30) from rfl, s30]
    norm_num
  have s32 : RowlandSequence.rowlandSeq 32 = 80 := by
    rw [show RowlandSequence.rowlandSeq 32 = RowlandSequence.rowlandSeq 31 + Nat.gcd 32 (RowlandSequence.rowlandSeq 31) from rfl, s31]
    norm_num
  have s33 : RowlandSequence.rowlandSeq 33 = 81 := by
    rw [show RowlandSequence.rowlandSeq 33 = RowlandSequence.rowlandSeq 32 + Nat.gcd 33 (RowlandSequence.rowlandSeq 32) from rfl, s32]
    norm_num
  have s34 : RowlandSequence.rowlandSeq 34 = 82 := by
    rw [show RowlandSequence.rowlandSeq 34 = RowlandSequence.rowlandSeq 33 + Nat.gcd 34 (RowlandSequence.rowlandSeq 33) from rfl, s33]
    norm_num
  have s35 : RowlandSequence.rowlandSeq 35 = 83 := by
    rw [show RowlandSequence.rowlandSeq 35 = RowlandSequence.rowlandSeq 34 + Nat.gcd 35 (RowlandSequence.rowlandSeq 34) from rfl, s34]
    norm_num
  have s36 : RowlandSequence.rowlandSeq 36 = 84 := by
    rw [show RowlandSequence.rowlandSeq 36 = RowlandSequence.rowlandSeq 35 + Nat.gcd 36 (RowlandSequence.rowlandSeq 35) from rfl, s35]
    norm_num
  have s37 : RowlandSequence.rowlandSeq 37 = 85 := by
    rw [show RowlandSequence.rowlandSeq 37 = RowlandSequence.rowlandSeq 36 + Nat.gcd 37 (RowlandSequence.rowlandSeq 36) from rfl, s36]
    norm_num
  have s38 : RowlandSequence.rowlandSeq 38 = 86 := by
    rw [show RowlandSequence.rowlandSeq 38 = RowlandSequence.rowlandSeq 37 + Nat.gcd 38 (RowlandSequence.rowlandSeq 37) from rfl, s37]
    norm_num
  have s39 : RowlandSequence.rowlandSeq 39 = 87 := by
    rw [show RowlandSequence.rowlandSeq 39 = RowlandSequence.rowlandSeq 38 + Nat.gcd 39 (RowlandSequence.rowlandSeq 38) from rfl, s38]
    norm_num
  have s40 : RowlandSequence.rowlandSeq 40 = 88 := by
    rw [show RowlandSequence.rowlandSeq 40 = RowlandSequence.rowlandSeq 39 + Nat.gcd 40 (RowlandSequence.rowlandSeq 39) from rfl, s39]
    norm_num
  have s41 : RowlandSequence.rowlandSeq 41 = 89 := by
    rw [show RowlandSequence.rowlandSeq 41 = RowlandSequence.rowlandSeq 40 + Nat.gcd 41 (RowlandSequence.rowlandSeq 40) from rfl, s40]
    norm_num
  have s42 : RowlandSequence.rowlandSeq 42 = 90 := by
    rw [show RowlandSequence.rowlandSeq 42 = RowlandSequence.rowlandSeq 41 + Nat.gcd 42 (RowlandSequence.rowlandSeq 41) from rfl, s41]
    norm_num
  have s43 : RowlandSequence.rowlandSeq 43 = 91 := by
    rw [show RowlandSequence.rowlandSeq 43 = RowlandSequence.rowlandSeq 42 + Nat.gcd 43 (RowlandSequence.rowlandSeq 42) from rfl, s42]
    norm_num
  have s44 : RowlandSequence.rowlandSeq 44 = 92 := by
    rw [show RowlandSequence.rowlandSeq 44 = RowlandSequence.rowlandSeq 43 + Nat.gcd 44 (RowlandSequence.rowlandSeq 43) from rfl, s43]
    norm_num
  have s45 : RowlandSequence.rowlandSeq 45 = 93 := by
    rw [show RowlandSequence.rowlandSeq 45 = RowlandSequence.rowlandSeq 44 + Nat.gcd 45 (RowlandSequence.rowlandSeq 44) from rfl, s44]
    norm_num
  have s46 : RowlandSequence.rowlandSeq 46 = 94 := by
    rw [show RowlandSequence.rowlandSeq 46 = RowlandSequence.rowlandSeq 45 + Nat.gcd 46 (RowlandSequence.rowlandSeq 45) from rfl, s45]
    norm_num
  have s47 : RowlandSequence.rowlandSeq 47 = 141 := by
    rw [show RowlandSequence.rowlandSeq 47 = RowlandSequence.rowlandSeq 46 + Nat.gcd 47 (RowlandSequence.rowlandSeq 46) from rfl, s46]
    norm_num
  have s48 : RowlandSequence.rowlandSeq 48 = 144 := by
    rw [show RowlandSequence.rowlandSeq 48 = RowlandSequence.rowlandSeq 47 + Nat.gcd 48 (RowlandSequence.rowlandSeq 47) from rfl, s47]
    norm_num
  have s49 : RowlandSequence.rowlandSeq 49 = 145 := by
    rw [show RowlandSequence.rowlandSeq 49 = RowlandSequence.rowlandSeq 48 + Nat.gcd 49 (RowlandSequence.rowlandSeq 48) from rfl, s48]
    norm_num
  have s50 : RowlandSequence.rowlandSeq 50 = 150 := by
    rw [show RowlandSequence.rowlandSeq 50 = RowlandSequence.rowlandSeq 49 + Nat.gcd 50 (RowlandSequence.rowlandSeq 49) from rfl, s49]
    norm_num
  have s51 : RowlandSequence.rowlandSeq 51 = 153 := by
    rw [show RowlandSequence.rowlandSeq 51 = RowlandSequence.rowlandSeq 50 + Nat.gcd 51 (RowlandSequence.rowlandSeq 50) from rfl, s50]
    norm_num
  have s52 : RowlandSequence.rowlandSeq 52 = 154 := by
    rw [show RowlandSequence.rowlandSeq 52 = RowlandSequence.rowlandSeq 51 + Nat.gcd 52 (RowlandSequence.rowlandSeq 51) from rfl, s51]
    norm_num
  have s53 : RowlandSequence.rowlandSeq 53 = 155 := by
    rw [show RowlandSequence.rowlandSeq 53 = RowlandSequence.rowlandSeq 52 + Nat.gcd 53 (RowlandSequence.rowlandSeq 52) from rfl, s52]
    norm_num
  have s54 : RowlandSequence.rowlandSeq 54 = 156 := by
    rw [show RowlandSequence.rowlandSeq 54 = RowlandSequence.rowlandSeq 53 + Nat.gcd 54 (RowlandSequence.rowlandSeq 53) from rfl, s53]
    norm_num
  have s55 : RowlandSequence.rowlandSeq 55 = 157 := by
    rw [show RowlandSequence.rowlandSeq 55 = RowlandSequence.rowlandSeq 54 + Nat.gcd 55 (RowlandSequence.rowlandSeq 54) from rfl, s54]
    norm_num
  have s56 : RowlandSequence.rowlandSeq 56 = 158 := by
    rw [show RowlandSequence.rowlandSeq 56 = RowlandSequence.rowlandSeq 55 + Nat.gcd 56 (RowlandSequence.rowlandSeq 55) from rfl, s55]
    norm_num
  have s57 : RowlandSequence.rowlandSeq 57 = 159 := by
    rw [show RowlandSequence.rowlandSeq 57 = RowlandSequence.rowlandSeq 56 + Nat.gcd 57 (RowlandSequence.rowlandSeq 56) from rfl, s56]
    norm_num
  have s58 : RowlandSequence.rowlandSeq 58 = 160 := by
    rw [show RowlandSequence.rowlandSeq 58 = RowlandSequence.rowlandSeq 57 + Nat.gcd 58 (RowlandSequence.rowlandSeq 57) from rfl, s57]
    norm_num
  have s59 : RowlandSequence.rowlandSeq 59 = 161 := by
    rw [show RowlandSequence.rowlandSeq 59 = RowlandSequence.rowlandSeq 58 + Nat.gcd 59 (RowlandSequence.rowlandSeq 58) from rfl, s58]
    norm_num
  have s60 : RowlandSequence.rowlandSeq 60 = 162 := by
    rw [show RowlandSequence.rowlandSeq 60 = RowlandSequence.rowlandSeq 59 + Nat.gcd 60 (RowlandSequence.rowlandSeq 59) from rfl, s59]
    norm_num
  have s61 : RowlandSequence.rowlandSeq 61 = 163 := by
    rw [show RowlandSequence.rowlandSeq 61 = RowlandSequence.rowlandSeq 60 + Nat.gcd 61 (RowlandSequence.rowlandSeq 60) from rfl, s60]
    norm_num
  have s62 : RowlandSequence.rowlandSeq 62 = 164 := by
    rw [show RowlandSequence.rowlandSeq 62 = RowlandSequence.rowlandSeq 61 + Nat.gcd 62 (RowlandSequence.rowlandSeq 61) from rfl, s61]
    norm_num
  have s63 : RowlandSequence.rowlandSeq 63 = 165 := by
    rw [show RowlandSequence.rowlandSeq 63 = RowlandSequence.rowlandSeq 62 + Nat.gcd 63 (RowlandSequence.rowlandSeq 62) from rfl, s62]
    norm_num
  have s64 : RowlandSequence.rowlandSeq 64 = 166 := by
    rw [show RowlandSequence.rowlandSeq 64 = RowlandSequence.rowlandSeq 63 + Nat.gcd 64 (RowlandSequence.rowlandSeq 63) from rfl, s63]
    norm_num
  have s65 : RowlandSequence.rowlandSeq 65 = 167 := by
    rw [show RowlandSequence.rowlandSeq 65 = RowlandSequence.rowlandSeq 64 + Nat.gcd 65 (RowlandSequence.rowlandSeq 64) from rfl, s64]
    norm_num
  have s66 : RowlandSequence.rowlandSeq 66 = 168 := by
    rw [show RowlandSequence.rowlandSeq 66 = RowlandSequence.rowlandSeq 65 + Nat.gcd 66 (RowlandSequence.rowlandSeq 65) from rfl, s65]
    norm_num
  have s67 : RowlandSequence.rowlandSeq 67 = 169 := by
    rw [show RowlandSequence.rowlandSeq 67 = RowlandSequence.rowlandSeq 66 + Nat.gcd 67 (RowlandSequence.rowlandSeq 66) from rfl, s66]
    norm_num
  have s68 : RowlandSequence.rowlandSeq 68 = 170 := by
    rw [show RowlandSequence.rowlandSeq 68 = RowlandSequence.rowlandSeq 67 + Nat.gcd 68 (RowlandSequence.rowlandSeq 67) from rfl, s67]
    norm_num
  have s69 : RowlandSequence.rowlandSeq 69 = 171 := by
    rw [show RowlandSequence.rowlandSeq 69 = RowlandSequence.rowlandSeq 68 + Nat.gcd 69 (RowlandSequence.rowlandSeq 68) from rfl, s68]
    norm_num
  have s70 : RowlandSequence.rowlandSeq 70 = 172 := by
    rw [show RowlandSequence.rowlandSeq 70 = RowlandSequence.rowlandSeq 69 + Nat.gcd 70 (RowlandSequence.rowlandSeq 69) from rfl, s69]
    norm_num
  have s71 : RowlandSequence.rowlandSeq 71 = 173 := by
    rw [show RowlandSequence.rowlandSeq 71 = RowlandSequence.rowlandSeq 70 + Nat.gcd 71 (RowlandSequence.rowlandSeq 70) from rfl, s70]
    norm_num
  have s72 : RowlandSequence.rowlandSeq 72 = 174 := by
    rw [show RowlandSequence.rowlandSeq 72 = RowlandSequence.rowlandSeq 71 + Nat.gcd 72 (RowlandSequence.rowlandSeq 71) from rfl, s71]
    norm_num
  have s73 : RowlandSequence.rowlandSeq 73 = 175 := by
    rw [show RowlandSequence.rowlandSeq 73 = RowlandSequence.rowlandSeq 72 + Nat.gcd 73 (RowlandSequence.rowlandSeq 72) from rfl, s72]
    norm_num
  have s74 : RowlandSequence.rowlandSeq 74 = 176 := by
    rw [show RowlandSequence.rowlandSeq 74 = RowlandSequence.rowlandSeq 73 + Nat.gcd 74 (RowlandSequence.rowlandSeq 73) from rfl, s73]
    norm_num
  have s75 : RowlandSequence.rowlandSeq 75 = 177 := by
    rw [show RowlandSequence.rowlandSeq 75 = RowlandSequence.rowlandSeq 74 + Nat.gcd 75 (RowlandSequence.rowlandSeq 74) from rfl, s74]
    norm_num
  have s76 : RowlandSequence.rowlandSeq 76 = 178 := by
    rw [show RowlandSequence.rowlandSeq 76 = RowlandSequence.rowlandSeq 75 + Nat.gcd 76 (RowlandSequence.rowlandSeq 75) from rfl, s75]
    norm_num
  have s77 : RowlandSequence.rowlandSeq 77 = 179 := by
    rw [show RowlandSequence.rowlandSeq 77 = RowlandSequence.rowlandSeq 76 + Nat.gcd 77 (RowlandSequence.rowlandSeq 76) from rfl, s76]
    norm_num
  have s78 : RowlandSequence.rowlandSeq 78 = 180 := by
    rw [show RowlandSequence.rowlandSeq 78 = RowlandSequence.rowlandSeq 77 + Nat.gcd 78 (RowlandSequence.rowlandSeq 77) from rfl, s77]
    norm_num
  have s79 : RowlandSequence.rowlandSeq 79 = 181 := by
    rw [show RowlandSequence.rowlandSeq 79 = RowlandSequence.rowlandSeq 78 + Nat.gcd 79 (RowlandSequence.rowlandSeq 78) from rfl, s78]
    norm_num
  have s80 : RowlandSequence.rowlandSeq 80 = 182 := by
    rw [show RowlandSequence.rowlandSeq 80 = RowlandSequence.rowlandSeq 79 + Nat.gcd 80 (RowlandSequence.rowlandSeq 79) from rfl, s79]
    norm_num
  have s81 : RowlandSequence.rowlandSeq 81 = 183 := by
    rw [show RowlandSequence.rowlandSeq 81 = RowlandSequence.rowlandSeq 80 + Nat.gcd 81 (RowlandSequence.rowlandSeq 80) from rfl, s80]
    norm_num
  have s82 : RowlandSequence.rowlandSeq 82 = 184 := by
    rw [show RowlandSequence.rowlandSeq 82 = RowlandSequence.rowlandSeq 81 + Nat.gcd 82 (RowlandSequence.rowlandSeq 81) from rfl, s81]
    norm_num
  have s83 : RowlandSequence.rowlandSeq 83 = 185 := by
    rw [show RowlandSequence.rowlandSeq 83 = RowlandSequence.rowlandSeq 82 + Nat.gcd 83 (RowlandSequence.rowlandSeq 82) from rfl, s82]
    norm_num
  have s84 : RowlandSequence.rowlandSeq 84 = 186 := by
    rw [show RowlandSequence.rowlandSeq 84 = RowlandSequence.rowlandSeq 83 + Nat.gcd 84 (RowlandSequence.rowlandSeq 83) from rfl, s83]
    norm_num
  have s85 : RowlandSequence.rowlandSeq 85 = 187 := by
    rw [show RowlandSequence.rowlandSeq 85 = RowlandSequence.rowlandSeq 84 + Nat.gcd 85 (RowlandSequence.rowlandSeq 84) from rfl, s84]
    norm_num
  have s86 : RowlandSequence.rowlandSeq 86 = 188 := by
    rw [show RowlandSequence.rowlandSeq 86 = RowlandSequence.rowlandSeq 85 + Nat.gcd 86 (RowlandSequence.rowlandSeq 85) from rfl, s85]
    norm_num
  have s87 : RowlandSequence.rowlandSeq 87 = 189 := by
    rw [show RowlandSequence.rowlandSeq 87 = RowlandSequence.rowlandSeq 86 + Nat.gcd 87 (RowlandSequence.rowlandSeq 86) from rfl, s86]
    norm_num
  have s88 : RowlandSequence.rowlandSeq 88 = 190 := by
    rw [show RowlandSequence.rowlandSeq 88 = RowlandSequence.rowlandSeq 87 + Nat.gcd 88 (RowlandSequence.rowlandSeq 87) from rfl, s87]
    norm_num
  have s89 : RowlandSequence.rowlandSeq 89 = 191 := by
    rw [show RowlandSequence.rowlandSeq 89 = RowlandSequence.rowlandSeq 88 + Nat.gcd 89 (RowlandSequence.rowlandSeq 88) from rfl, s88]
    norm_num
  have s90 : RowlandSequence.rowlandSeq 90 = 192 := by
    rw [show RowlandSequence.rowlandSeq 90 = RowlandSequence.rowlandSeq 89 + Nat.gcd 90 (RowlandSequence.rowlandSeq 89) from rfl, s89]
    norm_num
  have s91 : RowlandSequence.rowlandSeq 91 = 193 := by
    rw [show RowlandSequence.rowlandSeq 91 = RowlandSequence.rowlandSeq 90 + Nat.gcd 91 (RowlandSequence.rowlandSeq 90) from rfl, s90]
    norm_num
  have s92 : RowlandSequence.rowlandSeq 92 = 194 := by
    rw [show RowlandSequence.rowlandSeq 92 = RowlandSequence.rowlandSeq 91 + Nat.gcd 92 (RowlandSequence.rowlandSeq 91) from rfl, s91]
    norm_num
  have s93 : RowlandSequence.rowlandSeq 93 = 195 := by
    rw [show RowlandSequence.rowlandSeq 93 = RowlandSequence.rowlandSeq 92 + Nat.gcd 93 (RowlandSequence.rowlandSeq 92) from rfl, s92]
    norm_num
  have s94 : RowlandSequence.rowlandSeq 94 = 196 := by
    rw [show RowlandSequence.rowlandSeq 94 = RowlandSequence.rowlandSeq 93 + Nat.gcd 94 (RowlandSequence.rowlandSeq 93) from rfl, s93]
    norm_num
  have s95 : RowlandSequence.rowlandSeq 95 = 197 := by
    rw [show RowlandSequence.rowlandSeq 95 = RowlandSequence.rowlandSeq 94 + Nat.gcd 95 (RowlandSequence.rowlandSeq 94) from rfl, s94]
    norm_num
  have s96 : RowlandSequence.rowlandSeq 96 = 198 := by
    rw [show RowlandSequence.rowlandSeq 96 = RowlandSequence.rowlandSeq 95 + Nat.gcd 96 (RowlandSequence.rowlandSeq 95) from rfl, s95]
    norm_num
  have s97 : RowlandSequence.rowlandSeq 97 = 199 := by
    rw [show RowlandSequence.rowlandSeq 97 = RowlandSequence.rowlandSeq 96 + Nat.gcd 97 (RowlandSequence.rowlandSeq 96) from rfl, s96]
    norm_num
  have s98 : RowlandSequence.rowlandSeq 98 = 200 := by
    rw [show RowlandSequence.rowlandSeq 98 = RowlandSequence.rowlandSeq 97 + Nat.gcd 98 (RowlandSequence.rowlandSeq 97) from rfl, s97]
    norm_num
  have s99 : RowlandSequence.rowlandSeq 99 = 201 := by
    rw [show RowlandSequence.rowlandSeq 99 = RowlandSequence.rowlandSeq 98 + Nat.gcd 99 (RowlandSequence.rowlandSeq 98) from rfl, s98]
    norm_num
  have s100 : RowlandSequence.rowlandSeq 100 = 202 := by
    rw [show RowlandSequence.rowlandSeq 100 = RowlandSequence.rowlandSeq 99 + Nat.gcd 100 (RowlandSequence.rowlandSeq 99) from rfl, s99]
    norm_num
  have s101 : RowlandSequence.rowlandSeq 101 = 303 := by
    rw [show RowlandSequence.rowlandSeq 101 = RowlandSequence.rowlandSeq 100 + Nat.gcd 101 (RowlandSequence.rowlandSeq 100) from rfl, s100]
    norm_num
  have s102 : RowlandSequence.rowlandSeq 102 = 306 := by
    rw [show RowlandSequence.rowlandSeq 102 = RowlandSequence.rowlandSeq 101 + Nat.gcd 102 (RowlandSequence.rowlandSeq 101) from rfl, s101]
    norm_num
  have s103 : RowlandSequence.rowlandSeq 103 = 307 := by
    rw [show RowlandSequence.rowlandSeq 103 = RowlandSequence.rowlandSeq 102 + Nat.gcd 103 (RowlandSequence.rowlandSeq 102) from rfl, s102]
    norm_num
  have s104 : RowlandSequence.rowlandSeq 104 = 308 := by
    rw [show RowlandSequence.rowlandSeq 104 = RowlandSequence.rowlandSeq 103 + Nat.gcd 104 (RowlandSequence.rowlandSeq 103) from rfl, s103]
    norm_num
  have s105 : RowlandSequence.rowlandSeq 105 = 315 := by
    rw [show RowlandSequence.rowlandSeq 105 = RowlandSequence.rowlandSeq 104 + Nat.gcd 105 (RowlandSequence.rowlandSeq 104) from rfl, s104]
    norm_num
  have s106 : RowlandSequence.rowlandSeq 106 = 316 := by
    rw [show RowlandSequence.rowlandSeq 106 = RowlandSequence.rowlandSeq 105 + Nat.gcd 106 (RowlandSequence.rowlandSeq 105) from rfl, s105]
    norm_num
  have s107 : RowlandSequence.rowlandSeq 107 = 317 := by
    rw [show RowlandSequence.rowlandSeq 107 = RowlandSequence.rowlandSeq 106 + Nat.gcd 107 (RowlandSequence.rowlandSeq 106) from rfl, s106]
    norm_num
  have s108 : RowlandSequence.rowlandSeq 108 = 318 := by
    rw [show RowlandSequence.rowlandSeq 108 = RowlandSequence.rowlandSeq 107 + Nat.gcd 108 (RowlandSequence.rowlandSeq 107) from rfl, s107]
    norm_num
  have s109 : RowlandSequence.rowlandSeq 109 = 319 := by
    rw [show RowlandSequence.rowlandSeq 109 = RowlandSequence.rowlandSeq 108 + Nat.gcd 109 (RowlandSequence.rowlandSeq 108) from rfl, s108]
    norm_num
  have s110 : RowlandSequence.rowlandSeq 110 = 330 := by
    rw [show RowlandSequence.rowlandSeq 110 = RowlandSequence.rowlandSeq 109 + Nat.gcd 110 (RowlandSequence.rowlandSeq 109) from rfl, s109]
    norm_num
  have s111 : RowlandSequence.rowlandSeq 111 = 333 := by
    rw [show RowlandSequence.rowlandSeq 111 = RowlandSequence.rowlandSeq 110 + Nat.gcd 111 (RowlandSequence.rowlandSeq 110) from rfl, s110]
    norm_num
  have s112 : RowlandSequence.rowlandSeq 112 = 334 := by
    rw [show RowlandSequence.rowlandSeq 112 = RowlandSequence.rowlandSeq 111 + Nat.gcd 112 (RowlandSequence.rowlandSeq 111) from rfl, s111]
    norm_num
  have s113 : RowlandSequence.rowlandSeq 113 = 335 := by
    rw [show RowlandSequence.rowlandSeq 113 = RowlandSequence.rowlandSeq 112 + Nat.gcd 113 (RowlandSequence.rowlandSeq 112) from rfl, s112]
    norm_num
  have s114 : RowlandSequence.rowlandSeq 114 = 336 := by
    rw [show RowlandSequence.rowlandSeq 114 = RowlandSequence.rowlandSeq 113 + Nat.gcd 114 (RowlandSequence.rowlandSeq 113) from rfl, s113]
    norm_num
  have s115 : RowlandSequence.rowlandSeq 115 = 337 := by
    rw [show RowlandSequence.rowlandSeq 115 = RowlandSequence.rowlandSeq 114 + Nat.gcd 115 (RowlandSequence.rowlandSeq 114) from rfl, s114]
    norm_num
  have s116 : RowlandSequence.rowlandSeq 116 = 338 := by
    rw [show RowlandSequence.rowlandSeq 116 = RowlandSequence.rowlandSeq 115 + Nat.gcd 116 (RowlandSequence.rowlandSeq 115) from rfl, s115]
    norm_num
  have s117 : RowlandSequence.rowlandSeq 117 = 351 := by
    rw [show RowlandSequence.rowlandSeq 117 = RowlandSequence.rowlandSeq 116 + Nat.gcd 117 (RowlandSequence.rowlandSeq 116) from rfl, s116]
    norm_num
  exact ⟨s6, s5, s5, s4, s105, s104, s11, s10, s117, s116⟩

theorem OMA.solution : OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H1 := by
  intro p hp hodd hle
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := OMA.Rowland.table
  interval_cases p
  · exact absurd hodd (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd hodd (by decide)
  · exact ⟨6, by norm_num, by unfold RowlandSequence.rowlandDiff; rw [show 6 - 1 = 5 from rfl]; omega⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, by norm_num, by unfold RowlandSequence.rowlandDiff; rw [show 5 - 1 = 4 from rfl]; omega⟩
  · exact absurd hodd (by decide)
  · exact ⟨105, by norm_num, by unfold RowlandSequence.rowlandDiff; rw [show 105 - 1 = 104 from rfl]; omega⟩
  · exact absurd hodd (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd hodd (by decide)
  · exact ⟨11, by norm_num, by unfold RowlandSequence.rowlandDiff; rw [show 11 - 1 = 10 from rfl]; omega⟩
  · exact absurd hodd (by decide)
  · exact ⟨117, by norm_num, by unfold RowlandSequence.rowlandDiff; rw [show 117 - 1 = 116 from rfl]; omega⟩
