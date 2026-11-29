import OMAReductions.R_OeisA242775_conjecture_R1

-- Step OeisA242775.conjecture.R1.H1: hypothesis H1 of reduction OeisA242775.conjecture.R1
-- Credit: @dogaozden

theorem OMA.A242775.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A242775.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]

theorem OMA.A242775.pc0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
theorem OMA.A242775.pc1 : Nat.primeCounting 1 = 0 := OMA.A242775.sN 0 1 0 rfl (by norm_num) OMA.A242775.pc0
theorem OMA.A242775.pc2 : Nat.primeCounting 2 = 1 := OMA.A242775.sP 1 2 0 rfl (by norm_num) OMA.A242775.pc1
theorem OMA.A242775.pc3 : Nat.primeCounting 3 = 2 := OMA.A242775.sP 2 3 1 rfl (by norm_num) OMA.A242775.pc2
theorem OMA.A242775.pc4 : Nat.primeCounting 4 = 2 := OMA.A242775.sN 3 4 2 rfl (by norm_num) OMA.A242775.pc3
theorem OMA.A242775.pc5 : Nat.primeCounting 5 = 3 := OMA.A242775.sP 4 5 2 rfl (by norm_num) OMA.A242775.pc4
theorem OMA.A242775.pc6 : Nat.primeCounting 6 = 3 := OMA.A242775.sN 5 6 3 rfl (by norm_num) OMA.A242775.pc5
theorem OMA.A242775.pc7 : Nat.primeCounting 7 = 4 := OMA.A242775.sP 6 7 3 rfl (by norm_num) OMA.A242775.pc6
theorem OMA.A242775.pc8 : Nat.primeCounting 8 = 4 := OMA.A242775.sN 7 8 4 rfl (by norm_num) OMA.A242775.pc7
theorem OMA.A242775.pc9 : Nat.primeCounting 9 = 4 := OMA.A242775.sN 8 9 4 rfl (by norm_num) OMA.A242775.pc8
theorem OMA.A242775.pc10 : Nat.primeCounting 10 = 4 := OMA.A242775.sN 9 10 4 rfl (by norm_num) OMA.A242775.pc9
theorem OMA.A242775.pc11 : Nat.primeCounting 11 = 5 := OMA.A242775.sP 10 11 4 rfl (by norm_num) OMA.A242775.pc10
theorem OMA.A242775.pc12 : Nat.primeCounting 12 = 5 := OMA.A242775.sN 11 12 5 rfl (by norm_num) OMA.A242775.pc11
theorem OMA.A242775.pc13 : Nat.primeCounting 13 = 6 := OMA.A242775.sP 12 13 5 rfl (by norm_num) OMA.A242775.pc12
theorem OMA.A242775.pc14 : Nat.primeCounting 14 = 6 := OMA.A242775.sN 13 14 6 rfl (by norm_num) OMA.A242775.pc13
theorem OMA.A242775.pc15 : Nat.primeCounting 15 = 6 := OMA.A242775.sN 14 15 6 rfl (by norm_num) OMA.A242775.pc14
theorem OMA.A242775.pc16 : Nat.primeCounting 16 = 6 := OMA.A242775.sN 15 16 6 rfl (by norm_num) OMA.A242775.pc15
theorem OMA.A242775.pc17 : Nat.primeCounting 17 = 7 := OMA.A242775.sP 16 17 6 rfl (by norm_num) OMA.A242775.pc16
theorem OMA.A242775.pc18 : Nat.primeCounting 18 = 7 := OMA.A242775.sN 17 18 7 rfl (by norm_num) OMA.A242775.pc17
theorem OMA.A242775.pc19 : Nat.primeCounting 19 = 8 := OMA.A242775.sP 18 19 7 rfl (by norm_num) OMA.A242775.pc18
theorem OMA.A242775.pc20 : Nat.primeCounting 20 = 8 := OMA.A242775.sN 19 20 8 rfl (by norm_num) OMA.A242775.pc19
theorem OMA.A242775.pc21 : Nat.primeCounting 21 = 8 := OMA.A242775.sN 20 21 8 rfl (by norm_num) OMA.A242775.pc20
theorem OMA.A242775.pc22 : Nat.primeCounting 22 = 8 := OMA.A242775.sN 21 22 8 rfl (by norm_num) OMA.A242775.pc21
theorem OMA.A242775.pc23 : Nat.primeCounting 23 = 9 := OMA.A242775.sP 22 23 8 rfl (by norm_num) OMA.A242775.pc22
theorem OMA.A242775.pc24 : Nat.primeCounting 24 = 9 := OMA.A242775.sN 23 24 9 rfl (by norm_num) OMA.A242775.pc23
theorem OMA.A242775.pc25 : Nat.primeCounting 25 = 9 := OMA.A242775.sN 24 25 9 rfl (by norm_num) OMA.A242775.pc24
theorem OMA.A242775.pc26 : Nat.primeCounting 26 = 9 := OMA.A242775.sN 25 26 9 rfl (by norm_num) OMA.A242775.pc25
theorem OMA.A242775.pc27 : Nat.primeCounting 27 = 9 := OMA.A242775.sN 26 27 9 rfl (by norm_num) OMA.A242775.pc26
theorem OMA.A242775.pc28 : Nat.primeCounting 28 = 9 := OMA.A242775.sN 27 28 9 rfl (by norm_num) OMA.A242775.pc27
theorem OMA.A242775.pc29 : Nat.primeCounting 29 = 10 := OMA.A242775.sP 28 29 9 rfl (by norm_num) OMA.A242775.pc28
theorem OMA.A242775.pc30 : Nat.primeCounting 30 = 10 := OMA.A242775.sN 29 30 10 rfl (by norm_num) OMA.A242775.pc29
theorem OMA.A242775.pc31 : Nat.primeCounting 31 = 11 := OMA.A242775.sP 30 31 10 rfl (by norm_num) OMA.A242775.pc30
theorem OMA.A242775.pc32 : Nat.primeCounting 32 = 11 := OMA.A242775.sN 31 32 11 rfl (by norm_num) OMA.A242775.pc31
theorem OMA.A242775.pc33 : Nat.primeCounting 33 = 11 := OMA.A242775.sN 32 33 11 rfl (by norm_num) OMA.A242775.pc32
theorem OMA.A242775.pc34 : Nat.primeCounting 34 = 11 := OMA.A242775.sN 33 34 11 rfl (by norm_num) OMA.A242775.pc33
theorem OMA.A242775.pc35 : Nat.primeCounting 35 = 11 := OMA.A242775.sN 34 35 11 rfl (by norm_num) OMA.A242775.pc34
theorem OMA.A242775.pc36 : Nat.primeCounting 36 = 11 := OMA.A242775.sN 35 36 11 rfl (by norm_num) OMA.A242775.pc35
theorem OMA.A242775.pc37 : Nat.primeCounting 37 = 12 := OMA.A242775.sP 36 37 11 rfl (by norm_num) OMA.A242775.pc36
theorem OMA.A242775.pc38 : Nat.primeCounting 38 = 12 := OMA.A242775.sN 37 38 12 rfl (by norm_num) OMA.A242775.pc37
theorem OMA.A242775.pc39 : Nat.primeCounting 39 = 12 := OMA.A242775.sN 38 39 12 rfl (by norm_num) OMA.A242775.pc38
theorem OMA.A242775.pc40 : Nat.primeCounting 40 = 12 := OMA.A242775.sN 39 40 12 rfl (by norm_num) OMA.A242775.pc39
theorem OMA.A242775.pc41 : Nat.primeCounting 41 = 13 := OMA.A242775.sP 40 41 12 rfl (by norm_num) OMA.A242775.pc40
theorem OMA.A242775.pc42 : Nat.primeCounting 42 = 13 := OMA.A242775.sN 41 42 13 rfl (by norm_num) OMA.A242775.pc41
theorem OMA.A242775.pc43 : Nat.primeCounting 43 = 14 := OMA.A242775.sP 42 43 13 rfl (by norm_num) OMA.A242775.pc42
theorem OMA.A242775.pc44 : Nat.primeCounting 44 = 14 := OMA.A242775.sN 43 44 14 rfl (by norm_num) OMA.A242775.pc43
theorem OMA.A242775.pc45 : Nat.primeCounting 45 = 14 := OMA.A242775.sN 44 45 14 rfl (by norm_num) OMA.A242775.pc44
theorem OMA.A242775.pc46 : Nat.primeCounting 46 = 14 := OMA.A242775.sN 45 46 14 rfl (by norm_num) OMA.A242775.pc45
theorem OMA.A242775.pc47 : Nat.primeCounting 47 = 15 := OMA.A242775.sP 46 47 14 rfl (by norm_num) OMA.A242775.pc46
theorem OMA.A242775.pc48 : Nat.primeCounting 48 = 15 := OMA.A242775.sN 47 48 15 rfl (by norm_num) OMA.A242775.pc47
theorem OMA.A242775.pc49 : Nat.primeCounting 49 = 15 := OMA.A242775.sN 48 49 15 rfl (by norm_num) OMA.A242775.pc48
theorem OMA.A242775.pc50 : Nat.primeCounting 50 = 15 := OMA.A242775.sN 49 50 15 rfl (by norm_num) OMA.A242775.pc49
theorem OMA.A242775.pc51 : Nat.primeCounting 51 = 15 := OMA.A242775.sN 50 51 15 rfl (by norm_num) OMA.A242775.pc50
theorem OMA.A242775.pc52 : Nat.primeCounting 52 = 15 := OMA.A242775.sN 51 52 15 rfl (by norm_num) OMA.A242775.pc51
theorem OMA.A242775.pc53 : Nat.primeCounting 53 = 16 := OMA.A242775.sP 52 53 15 rfl (by norm_num) OMA.A242775.pc52
theorem OMA.A242775.pc54 : Nat.primeCounting 54 = 16 := OMA.A242775.sN 53 54 16 rfl (by norm_num) OMA.A242775.pc53
theorem OMA.A242775.pc55 : Nat.primeCounting 55 = 16 := OMA.A242775.sN 54 55 16 rfl (by norm_num) OMA.A242775.pc54
theorem OMA.A242775.pc56 : Nat.primeCounting 56 = 16 := OMA.A242775.sN 55 56 16 rfl (by norm_num) OMA.A242775.pc55
theorem OMA.A242775.pc57 : Nat.primeCounting 57 = 16 := OMA.A242775.sN 56 57 16 rfl (by norm_num) OMA.A242775.pc56
theorem OMA.A242775.pc58 : Nat.primeCounting 58 = 16 := OMA.A242775.sN 57 58 16 rfl (by norm_num) OMA.A242775.pc57
theorem OMA.A242775.pc59 : Nat.primeCounting 59 = 17 := OMA.A242775.sP 58 59 16 rfl (by norm_num) OMA.A242775.pc58
theorem OMA.A242775.pc60 : Nat.primeCounting 60 = 17 := OMA.A242775.sN 59 60 17 rfl (by norm_num) OMA.A242775.pc59
theorem OMA.A242775.pc61 : Nat.primeCounting 61 = 18 := OMA.A242775.sP 60 61 17 rfl (by norm_num) OMA.A242775.pc60
theorem OMA.A242775.pc62 : Nat.primeCounting 62 = 18 := OMA.A242775.sN 61 62 18 rfl (by norm_num) OMA.A242775.pc61
theorem OMA.A242775.pc63 : Nat.primeCounting 63 = 18 := OMA.A242775.sN 62 63 18 rfl (by norm_num) OMA.A242775.pc62
theorem OMA.A242775.pc64 : Nat.primeCounting 64 = 18 := OMA.A242775.sN 63 64 18 rfl (by norm_num) OMA.A242775.pc63
theorem OMA.A242775.pc65 : Nat.primeCounting 65 = 18 := OMA.A242775.sN 64 65 18 rfl (by norm_num) OMA.A242775.pc64
theorem OMA.A242775.pc66 : Nat.primeCounting 66 = 18 := OMA.A242775.sN 65 66 18 rfl (by norm_num) OMA.A242775.pc65
theorem OMA.A242775.pc67 : Nat.primeCounting 67 = 19 := OMA.A242775.sP 66 67 18 rfl (by norm_num) OMA.A242775.pc66
theorem OMA.A242775.pc68 : Nat.primeCounting 68 = 19 := OMA.A242775.sN 67 68 19 rfl (by norm_num) OMA.A242775.pc67
theorem OMA.A242775.pc69 : Nat.primeCounting 69 = 19 := OMA.A242775.sN 68 69 19 rfl (by norm_num) OMA.A242775.pc68
theorem OMA.A242775.pc70 : Nat.primeCounting 70 = 19 := OMA.A242775.sN 69 70 19 rfl (by norm_num) OMA.A242775.pc69
theorem OMA.A242775.pc71 : Nat.primeCounting 71 = 20 := OMA.A242775.sP 70 71 19 rfl (by norm_num) OMA.A242775.pc70
theorem OMA.A242775.pc72 : Nat.primeCounting 72 = 20 := OMA.A242775.sN 71 72 20 rfl (by norm_num) OMA.A242775.pc71
theorem OMA.A242775.pc73 : Nat.primeCounting 73 = 21 := OMA.A242775.sP 72 73 20 rfl (by norm_num) OMA.A242775.pc72
theorem OMA.A242775.pc74 : Nat.primeCounting 74 = 21 := OMA.A242775.sN 73 74 21 rfl (by norm_num) OMA.A242775.pc73
theorem OMA.A242775.pc75 : Nat.primeCounting 75 = 21 := OMA.A242775.sN 74 75 21 rfl (by norm_num) OMA.A242775.pc74
theorem OMA.A242775.pc76 : Nat.primeCounting 76 = 21 := OMA.A242775.sN 75 76 21 rfl (by norm_num) OMA.A242775.pc75
theorem OMA.A242775.pc77 : Nat.primeCounting 77 = 21 := OMA.A242775.sN 76 77 21 rfl (by norm_num) OMA.A242775.pc76
theorem OMA.A242775.pc78 : Nat.primeCounting 78 = 21 := OMA.A242775.sN 77 78 21 rfl (by norm_num) OMA.A242775.pc77
theorem OMA.A242775.pc79 : Nat.primeCounting 79 = 22 := OMA.A242775.sP 78 79 21 rfl (by norm_num) OMA.A242775.pc78
theorem OMA.A242775.pc80 : Nat.primeCounting 80 = 22 := OMA.A242775.sN 79 80 22 rfl (by norm_num) OMA.A242775.pc79
theorem OMA.A242775.pc81 : Nat.primeCounting 81 = 22 := OMA.A242775.sN 80 81 22 rfl (by norm_num) OMA.A242775.pc80
theorem OMA.A242775.pc82 : Nat.primeCounting 82 = 22 := OMA.A242775.sN 81 82 22 rfl (by norm_num) OMA.A242775.pc81
theorem OMA.A242775.pc83 : Nat.primeCounting 83 = 23 := OMA.A242775.sP 82 83 22 rfl (by norm_num) OMA.A242775.pc82
theorem OMA.A242775.pc84 : Nat.primeCounting 84 = 23 := OMA.A242775.sN 83 84 23 rfl (by norm_num) OMA.A242775.pc83
theorem OMA.A242775.pc85 : Nat.primeCounting 85 = 23 := OMA.A242775.sN 84 85 23 rfl (by norm_num) OMA.A242775.pc84
theorem OMA.A242775.pc86 : Nat.primeCounting 86 = 23 := OMA.A242775.sN 85 86 23 rfl (by norm_num) OMA.A242775.pc85
theorem OMA.A242775.pc87 : Nat.primeCounting 87 = 23 := OMA.A242775.sN 86 87 23 rfl (by norm_num) OMA.A242775.pc86
theorem OMA.A242775.pc88 : Nat.primeCounting 88 = 23 := OMA.A242775.sN 87 88 23 rfl (by norm_num) OMA.A242775.pc87
theorem OMA.A242775.pc89 : Nat.primeCounting 89 = 24 := OMA.A242775.sP 88 89 23 rfl (by norm_num) OMA.A242775.pc88
theorem OMA.A242775.pc90 : Nat.primeCounting 90 = 24 := OMA.A242775.sN 89 90 24 rfl (by norm_num) OMA.A242775.pc89
theorem OMA.A242775.pc91 : Nat.primeCounting 91 = 24 := OMA.A242775.sN 90 91 24 rfl (by norm_num) OMA.A242775.pc90
theorem OMA.A242775.pc92 : Nat.primeCounting 92 = 24 := OMA.A242775.sN 91 92 24 rfl (by norm_num) OMA.A242775.pc91
theorem OMA.A242775.pc93 : Nat.primeCounting 93 = 24 := OMA.A242775.sN 92 93 24 rfl (by norm_num) OMA.A242775.pc92
theorem OMA.A242775.pc94 : Nat.primeCounting 94 = 24 := OMA.A242775.sN 93 94 24 rfl (by norm_num) OMA.A242775.pc93
theorem OMA.A242775.pc95 : Nat.primeCounting 95 = 24 := OMA.A242775.sN 94 95 24 rfl (by norm_num) OMA.A242775.pc94
theorem OMA.A242775.pc96 : Nat.primeCounting 96 = 24 := OMA.A242775.sN 95 96 24 rfl (by norm_num) OMA.A242775.pc95
theorem OMA.A242775.pc97 : Nat.primeCounting 97 = 25 := OMA.A242775.sP 96 97 24 rfl (by norm_num) OMA.A242775.pc96
theorem OMA.A242775.pc98 : Nat.primeCounting 98 = 25 := OMA.A242775.sN 97 98 25 rfl (by norm_num) OMA.A242775.pc97
theorem OMA.A242775.pc99 : Nat.primeCounting 99 = 25 := OMA.A242775.sN 98 99 25 rfl (by norm_num) OMA.A242775.pc98
theorem OMA.A242775.pc100 : Nat.primeCounting 100 = 25 := OMA.A242775.sN 99 100 25 rfl (by norm_num) OMA.A242775.pc99
theorem OMA.A242775.pc101 : Nat.primeCounting 101 = 26 := OMA.A242775.sP 100 101 25 rfl (by norm_num) OMA.A242775.pc100
theorem OMA.A242775.pc102 : Nat.primeCounting 102 = 26 := OMA.A242775.sN 101 102 26 rfl (by norm_num) OMA.A242775.pc101
theorem OMA.A242775.pc103 : Nat.primeCounting 103 = 27 := OMA.A242775.sP 102 103 26 rfl (by norm_num) OMA.A242775.pc102
theorem OMA.A242775.pc104 : Nat.primeCounting 104 = 27 := OMA.A242775.sN 103 104 27 rfl (by norm_num) OMA.A242775.pc103
theorem OMA.A242775.pc105 : Nat.primeCounting 105 = 27 := OMA.A242775.sN 104 105 27 rfl (by norm_num) OMA.A242775.pc104
theorem OMA.A242775.pc106 : Nat.primeCounting 106 = 27 := OMA.A242775.sN 105 106 27 rfl (by norm_num) OMA.A242775.pc105
theorem OMA.A242775.pc107 : Nat.primeCounting 107 = 28 := OMA.A242775.sP 106 107 27 rfl (by norm_num) OMA.A242775.pc106
theorem OMA.A242775.pc108 : Nat.primeCounting 108 = 28 := OMA.A242775.sN 107 108 28 rfl (by norm_num) OMA.A242775.pc107
theorem OMA.A242775.pc109 : Nat.primeCounting 109 = 29 := OMA.A242775.sP 108 109 28 rfl (by norm_num) OMA.A242775.pc108
theorem OMA.A242775.pc110 : Nat.primeCounting 110 = 29 := OMA.A242775.sN 109 110 29 rfl (by norm_num) OMA.A242775.pc109
theorem OMA.A242775.pc111 : Nat.primeCounting 111 = 29 := OMA.A242775.sN 110 111 29 rfl (by norm_num) OMA.A242775.pc110
theorem OMA.A242775.pc112 : Nat.primeCounting 112 = 29 := OMA.A242775.sN 111 112 29 rfl (by norm_num) OMA.A242775.pc111

theorem OMA.A242775.nthP (q i : ℕ) (hq : q.Prime) (h : Nat.primeCounting (q - 1) = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

theorem OMA.A242775.key (n k q c : ℕ) (hn : n ≠ 0) (hq : Nat.nth Nat.Prime (n - 1) = q) (hk : 0 < k)
    (hc : OeisA242775.concatThrees k q = c) (hp : c.Prime) : 0 < OeisA242775.a n := by
  unfold OeisA242775.a
  rw [if_neg hn, hq]
  have hS : ({k : ℕ | 0 < k ∧ Nat.Prime (OeisA242775.concatThrees k q)} : Set ℕ).Nonempty :=
    ⟨k, hk, hc ▸ hp⟩
  exact (Nat.sInf_mem hS).1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · have e0 := OMA.A242775.nthP 7 3 (by norm_num) OMA.A242775.pc6; exact OMA.A242775.key 4 1 7 37 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 11 4 (by norm_num) OMA.A242775.pc10; exact OMA.A242775.key 5 1 11 311 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 13 5 (by norm_num) OMA.A242775.pc12; exact OMA.A242775.key 6 1 13 313 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 17 6 (by norm_num) OMA.A242775.pc16; exact OMA.A242775.key 7 1 17 317 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 19 7 (by norm_num) OMA.A242775.pc18; exact OMA.A242775.key 8 2 19 3319 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 23 8 (by norm_num) OMA.A242775.pc22; exact OMA.A242775.key 9 2 23 3323 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 29 9 (by norm_num) OMA.A242775.pc28; exact OMA.A242775.key 10 2 29 3329 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 31 10 (by norm_num) OMA.A242775.pc30; exact OMA.A242775.key 11 1 31 331 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 37 11 (by norm_num) OMA.A242775.pc36; exact OMA.A242775.key 12 1 37 337 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 41 12 (by norm_num) OMA.A242775.pc40; exact OMA.A242775.key 13 4 41 333341 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 43 13 (by norm_num) OMA.A242775.pc42; exact OMA.A242775.key 14 2 43 3343 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 47 14 (by norm_num) OMA.A242775.pc46; exact OMA.A242775.key 15 1 47 347 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 53 15 (by norm_num) OMA.A242775.pc52; exact OMA.A242775.key 16 1 53 353 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 59 16 (by norm_num) OMA.A242775.pc58; exact OMA.A242775.key 17 1 59 359 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 61 17 (by norm_num) OMA.A242775.pc60; exact OMA.A242775.key 18 2 61 3361 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 67 18 (by norm_num) OMA.A242775.pc66; exact OMA.A242775.key 19 1 67 367 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 71 19 (by norm_num) OMA.A242775.pc70; exact OMA.A242775.key 20 2 71 3371 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 73 20 (by norm_num) OMA.A242775.pc72; exact OMA.A242775.key 21 1 73 373 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 79 21 (by norm_num) OMA.A242775.pc78; exact OMA.A242775.key 22 1 79 379 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 83 22 (by norm_num) OMA.A242775.pc82; exact OMA.A242775.key 23 1 83 383 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 89 23 (by norm_num) OMA.A242775.pc88; exact OMA.A242775.key 24 1 89 389 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 97 24 (by norm_num) OMA.A242775.pc96; exact OMA.A242775.key 25 1 97 397 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 101 25 (by norm_num) OMA.A242775.pc100; exact OMA.A242775.key 26 3 101 333101 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 103 26 (by norm_num) OMA.A242775.pc102; exact OMA.A242775.key 27 3 103 333103 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 107 27 (by norm_num) OMA.A242775.pc106; exact OMA.A242775.key 28 2 107 33107 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 109 28 (by norm_num) OMA.A242775.pc108; exact OMA.A242775.key 29 1 109 3109 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
  · have e0 := OMA.A242775.nthP 113 29 (by norm_num) OMA.A242775.pc112; exact OMA.A242775.key 30 2 113 33113 (by norm_num) e0 (by norm_num) (by norm_num [OeisA242775.concatThrees]) (by norm_num)
