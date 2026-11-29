import OMAStatements.S_oeis_a110194

open OMA.S_oeis_a110194

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110194.main) := by
  rintro ⟨b, start, blocks⟩
  have s0 : s 0 = 0 := rfl
  have s1 : s 1 = 1 := by
    change s 0 + gap (s 0) = 1
    rw [s0]
    decide
  have s2 : s 2 = 9 := by
    change s 1 + gap (s 1) = 9
    rw [s1]
    decide
  have s3 : s 3 = 10 := by
    change s 2 + gap (s 2) = 10
    rw [s2]
    decide
  have s4 : s 4 = 14 := by
    change s 3 + gap (s 3) = 14
    rw [s3]
    decide
  have s5 : s 5 = 15 := by
    change s 4 + gap (s 4) = 15
    rw [s4]
    decide
  have s6 : s 6 = 16 := by
    change s 5 + gap (s 5) = 16
    rw [s5]
    decide
  have s7 : s 7 = 20 := by
    change s 6 + gap (s 6) = 20
    rw [s6]
    decide
  have s8 : s 8 = 21 := by
    change s 7 + gap (s 7) = 21
    rw [s7]
    decide
  have s9 : s 9 = 22 := by
    change s 8 + gap (s 8) = 22
    rw [s8]
    decide
  have s10 : s 10 = 26 := by
    change s 9 + gap (s 9) = 26
    rw [s9]
    decide
  have s11 : s 11 = 27 := by
    change s 10 + gap (s 10) = 27
    rw [s10]
    decide
  have s12 : s 12 = 28 := by
    change s 11 + gap (s 11) = 28
    rw [s11]
    decide
  have s13 : s 13 = 32 := by
    change s 12 + gap (s 12) = 32
    rw [s12]
    decide
  have s14 : s 14 = 33 := by
    change s 13 + gap (s 13) = 33
    rw [s13]
    decide
  have s15 : s 15 = 34 := by
    change s 14 + gap (s 14) = 34
    rw [s14]
    decide
  have s16 : s 16 = 35 := by
    change s 15 + gap (s 15) = 35
    rw [s15]
    decide
  have s17 : s 17 = 36 := by
    change s 16 + gap (s 16) = 36
    rw [s16]
    decide
  have s18 : s 18 = 40 := by
    change s 17 + gap (s 17) = 40
    rw [s17]
    decide
  have s19 : s 19 = 44 := by
    change s 18 + gap (s 18) = 44
    rw [s18]
    decide
  have s20 : s 20 = 45 := by
    change s 19 + gap (s 19) = 45
    rw [s19]
    decide
  have s21 : s 21 = 46 := by
    change s 20 + gap (s 20) = 46
    rw [s20]
    decide
  have s22 : s 22 = 50 := by
    change s 21 + gap (s 21) = 50
    rw [s21]
    decide
  have s23 : s 23 = 51 := by
    change s 22 + gap (s 22) = 51
    rw [s22]
    decide
  have s24 : s 24 = 52 := by
    change s 23 + gap (s 23) = 52
    rw [s23]
    decide
  have s25 : s 25 = 56 := by
    change s 24 + gap (s 24) = 56
    rw [s24]
    decide
  have s26 : s 26 = 57 := by
    change s 25 + gap (s 25) = 57
    rw [s25]
    decide
  have s27 : s 27 = 58 := by
    change s 26 + gap (s 26) = 58
    rw [s26]
    decide
  have s28 : s 28 = 62 := by
    change s 27 + gap (s 27) = 62
    rw [s27]
    decide
  have s29 : s 29 = 63 := by
    change s 28 + gap (s 28) = 63
    rw [s28]
    decide
  have s30 : s 30 = 64 := by
    change s 29 + gap (s 29) = 64
    rw [s29]
    decide
  have s31 : s 31 = 65 := by
    change s 30 + gap (s 30) = 65
    rw [s30]
    decide
  have s32 : s 32 = 66 := by
    change s 31 + gap (s 31) = 66
    rw [s31]
    decide
  have s33 : s 33 = 70 := by
    change s 32 + gap (s 32) = 70
    rw [s32]
    decide
  have s34 : s 34 = 74 := by
    change s 33 + gap (s 33) = 74
    rw [s33]
    decide
  have s35 : s 35 = 75 := by
    change s 34 + gap (s 34) = 75
    rw [s34]
    decide
  have s36 : s 36 = 76 := by
    change s 35 + gap (s 35) = 76
    rw [s35]
    decide
  have s37 : s 37 = 77 := by
    change s 36 + gap (s 36) = 77
    rw [s36]
    decide
  have s38 : s 38 = 78 := by
    change s 37 + gap (s 37) = 78
    rw [s37]
    decide
  have s39 : s 39 = 82 := by
    change s 38 + gap (s 38) = 82
    rw [s38]
    decide
  have s40 : s 40 = 86 := by
    change s 39 + gap (s 39) = 86
    rw [s39]
    decide
  have s41 : s 41 = 87 := by
    change s 40 + gap (s 40) = 87
    rw [s40]
    decide
  have s42 : s 42 = 88 := by
    change s 41 + gap (s 41) = 88
    rw [s41]
    decide
  have s43 : s 43 = 92 := by
    change s 42 + gap (s 42) = 92
    rw [s42]
    decide
  have s44 : s 44 = 93 := by
    change s 43 + gap (s 43) = 93
    rw [s43]
    decide
  have s45 : s 45 = 94 := by
    change s 44 + gap (s 44) = 94
    rw [s44]
    decide
  have s46 : s 46 = 95 := by
    change s 45 + gap (s 45) = 95
    rw [s45]
    decide
  have s47 : s 47 = 96 := by
    change s 46 + gap (s 46) = 96
    rw [s46]
    decide
  have s48 : s 48 = 100 := by
    change s 47 + gap (s 47) = 100
    rw [s47]
    decide
  have s49 : s 49 = 104 := by
    change s 48 + gap (s 48) = 104
    rw [s48]
    decide
  have s50 : s 50 = 105 := by
    change s 49 + gap (s 49) = 105
    rw [s49]
    decide
  have s51 : s 51 = 106 := by
    change s 50 + gap (s 50) = 106
    rw [s50]
    decide
  have s52 : s 52 = 110 := by
    change s 51 + gap (s 51) = 110
    rw [s51]
    decide
  have s53 : s 53 = 111 := by
    change s 52 + gap (s 52) = 111
    rw [s52]
    decide
  have s54 : s 54 = 112 := by
    change s 53 + gap (s 53) = 112
    rw [s53]
    decide
  have s55 : s 55 = 116 := by
    change s 54 + gap (s 54) = 116
    rw [s54]
    decide
  have s56 : s 56 = 117 := by
    change s 55 + gap (s 55) = 117
    rw [s55]
    decide
  have s57 : s 57 = 118 := by
    change s 56 + gap (s 56) = 118
    rw [s56]
    decide
  have s58 : s 58 = 119 := by
    change s 57 + gap (s 57) = 119
    rw [s57]
    decide
  have s59 : s 59 = 120 := by
    change s 58 + gap (s 58) = 120
    rw [s58]
    decide
  have a9 : a 9 = 1 := by
    change gap (s 8) = 1
    rw [s8]
    decide
  have b1 : b 1 = 8 := by
    have h := blocks 0
    rw [start] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a12 : a 12 = 1 := by
    change gap (s 11) = 1
    rw [s11]
    decide
  have b2 : b 2 = 11 := by
    have h := blocks 1
    rw [b1] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a15 : a 15 = 1 := by
    change gap (s 14) = 1
    rw [s14]
    decide
  have b3 : b 3 = 14 := by
    have h := blocks 2
    rw [b2] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a16 : a 16 = 1 := by
    change gap (s 15) = 1
    rw [s15]
    decide
  have b4 : b 4 = 20 := by
    have h := blocks 3
    rw [b3] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a24 : a 24 = 1 := by
    change gap (s 23) = 1
    rw [s23]
    decide
  have b5 : b 5 = 23 := by
    have h := blocks 4
    rw [b4] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a27 : a 27 = 1 := by
    change gap (s 26) = 1
    rw [s26]
    decide
  have b6 : b 6 = 26 := by
    have h := blocks 5
    rw [b5] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a30 : a 30 = 1 := by
    change gap (s 29) = 1
    rw [s29]
    decide
  have b7 : b 7 = 29 := by
    have h := blocks 6
    rw [b6] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a31 : a 31 = 1 := by
    change gap (s 30) = 1
    rw [s30]
    decide
  have b8 : b 8 = 35 := by
    have h := blocks 7
    rw [b7] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a37 : a 37 = 1 := by
    change gap (s 36) = 1
    rw [s36]
    decide
  have b9 : b 9 = 41 := by
    have h := blocks 8
    rw [b8] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a45 : a 45 = 1 := by
    change gap (s 44) = 1
    rw [s44]
    decide
  have b10 : b 10 = 44 := by
    have h := blocks 9
    rw [b9] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a46 : a 46 = 1 := by
    change gap (s 45) = 1
    rw [s45]
    decide
  have b11 : b 11 = 50 := by
    have h := blocks 10
    rw [b10] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a54 : a 54 = 1 := by
    change gap (s 53) = 1
    rw [s53]
    decide
  have b12 : b 12 = 53 := by
    have h := blocks 11
    rw [b11] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a57 : a 57 = 1 := by
    change gap (s 56) = 1
    rw [s56]
    decide
  have b13 : b 13 = 56 := by
    have h := blocks 12
    rw [b12] at h
    unfold Block at h
    rcases h with ⟨he, _, _, h2⟩ | ⟨he, _, _, _, _, h4, _⟩
    · simp only [Nat.reduceAdd] at he h2
      omega
    · simp only [Nat.reduceAdd] at he h4
      omega
  have a58 : a 58 = 1 := by
    change gap (s 57) = 1
    rw [s57]
    decide
  have a60 : a 60 = 1 := by
    change gap (s 59) = 1
    rw [s59]
    decide
  have h := blocks 13
  rw [b13] at h
  unfold Block at h
  rcases h with ⟨_, _, _, h2⟩ | ⟨_, _, _, _, _, h4, _⟩
  · simp only [Nat.reduceAdd] at h2
    omega
  · simp only [Nat.reduceAdd] at h4
    omega