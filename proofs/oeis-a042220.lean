import OMAStatements.S_oeis_a042220

namespace OMA.Proof_oeis_a042220

open OMA.S_oeis_a042220

private noncomputable def s : ℝ := Real.sqrt 636

private lemma hs2 : s ^ 2 = 636 := Real.sq_sqrt (by norm_num)

private lemma hs_bounds : 25 < s ∧ s < 26 := by
  have hnn : 0 ≤ s := Real.sqrt_nonneg 636
  constructor <;> nlinarith [hs2]

private lemma step_pair (v w : ℝ) (k : ℤ) (hk1 : (k : ℝ) ≤ v) (hk2 : v < (k : ℝ) + 1)
    (hmul : (v - (k : ℝ)) * w = 1) :
    (GenContFract.of v).s.head = some ⟨1, (⌊w⌋ : ℝ)⟩ ∧
      ∀ n : ℕ, (GenContFract.of v).s.get? (n + 1) = (GenContFract.of w).s.get? n := by
  have hfl : ⌊v⌋ = k := Int.floor_eq_iff.mpr ⟨hk1, hk2⟩
  have hfr_eq : Int.fract v = v - (k : ℝ) := by simp [Int.fract, hfl]
  have hfr_ne : Int.fract v ≠ 0 := by
    rw [hfr_eq]
    exact left_ne_zero_of_mul_eq_one hmul
  have hinv : (Int.fract v)⁻¹ = w := by
    rw [hfr_eq]
    exact inv_eq_of_mul_eq_one_right hmul
  constructor
  · rw [GenContFract.of_s_head hfr_ne, hinv]
  · intro n
    rw [GenContFract.of_s_succ v n, hinv]

private noncomputable def x0 : ℝ := s
private noncomputable def x1 : ℝ := (s + 25) / 11
private noncomputable def x2 : ℝ := (s + 19) / 25
private noncomputable def x3 : ℝ := (s + 6) / 24
private noncomputable def x4 : ℝ := (s + 18) / 13
private noncomputable def x5 : ℝ := (s + 21) / 15
private noncomputable def x6 : ℝ := (s + 24) / 4
private noncomputable def x7 : ℝ := (s + 24) / 15
private noncomputable def x8 : ℝ := (s + 21) / 13
private noncomputable def x9 : ℝ := (s + 18) / 24
private noncomputable def x10 : ℝ := (s + 6) / 25
private noncomputable def x11 : ℝ := (s + 19) / 11
private noncomputable def x12 : ℝ := s + 25

private lemma fl_x1 : ⌊x1⌋ = 4 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x1]; linarith [hs_bounds.1],
    by simp only [x1]; linarith [hs_bounds.2]⟩

private lemma fl_x2 : ⌊x2⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x2]; linarith [hs_bounds.1],
    by simp only [x2]; linarith [hs_bounds.2]⟩

private lemma fl_x3 : ⌊x3⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x3]; linarith [hs_bounds.1],
    by simp only [x3]; linarith [hs_bounds.2]⟩

private lemma fl_x4 : ⌊x4⌋ = 3 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x4]; linarith [hs_bounds.1],
    by simp only [x4]; linarith [hs_bounds.2]⟩

private lemma fl_x5 : ⌊x5⌋ = 3 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x5]; linarith [hs_bounds.1],
    by simp only [x5]; linarith [hs_bounds.2]⟩

private lemma fl_x6 : ⌊x6⌋ = 12 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x6]; linarith [hs_bounds.1],
    by simp only [x6]; linarith [hs_bounds.2]⟩

private lemma fl_x7 : ⌊x7⌋ = 3 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x7]; linarith [hs_bounds.1],
    by simp only [x7]; linarith [hs_bounds.2]⟩

private lemma fl_x8 : ⌊x8⌋ = 3 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x8]; linarith [hs_bounds.1],
    by simp only [x8]; linarith [hs_bounds.2]⟩

private lemma fl_x9 : ⌊x9⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x9]; linarith [hs_bounds.1],
    by simp only [x9]; linarith [hs_bounds.2]⟩

private lemma fl_x10 : ⌊x10⌋ = 1 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x10]; linarith [hs_bounds.1],
    by simp only [x10]; linarith [hs_bounds.2]⟩

private lemma fl_x11 : ⌊x11⌋ = 4 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x11]; linarith [hs_bounds.1],
    by simp only [x11]; linarith [hs_bounds.2]⟩

private lemma fl_x12 : ⌊x12⌋ = 50 :=
  Int.floor_eq_iff.mpr ⟨by simp only [x12]; push_cast; linarith [hs_bounds.1],
    by simp only [x12]; push_cast; linarith [hs_bounds.2]⟩

private lemma step_0 : (GenContFract.of x0).s.head = some ⟨1, 4⟩ ∧
    ∀ n : ℕ, (GenContFract.of x0).s.get? (n + 1) = (GenContFract.of x1).s.get? n := by
  have h := step_pair x0 x1 25
    (by simp only [x0]; push_cast; linarith [hs_bounds.1])
    (by simp only [x0]; push_cast; linarith [hs_bounds.2])
    (by simp only [x0, x1]; field_simp; linear_combination hs2)
  simpa [fl_x1] using h

private lemma step_1 : (GenContFract.of x1).s.head = some ⟨1, 1⟩ ∧
    ∀ n : ℕ, (GenContFract.of x1).s.get? (n + 1) = (GenContFract.of x2).s.get? n := by
  have h := step_pair x1 x2 4
    (by simp only [x1]; linarith [hs_bounds.1])
    (by simp only [x1]; linarith [hs_bounds.2])
    (by simp only [x1, x2]; field_simp; linear_combination hs2)
  simpa [fl_x2] using h

private lemma step_2 : (GenContFract.of x2).s.head = some ⟨1, 1⟩ ∧
    ∀ n : ℕ, (GenContFract.of x2).s.get? (n + 1) = (GenContFract.of x3).s.get? n := by
  have h := step_pair x2 x3 1
    (by simp only [x2]; linarith [hs_bounds.1])
    (by simp only [x2]; linarith [hs_bounds.2])
    (by simp only [x2, x3]; field_simp; linear_combination hs2)
  simpa [fl_x3] using h

private lemma step_3 : (GenContFract.of x3).s.head = some ⟨1, 3⟩ ∧
    ∀ n : ℕ, (GenContFract.of x3).s.get? (n + 1) = (GenContFract.of x4).s.get? n := by
  have h := step_pair x3 x4 1
    (by simp only [x3]; linarith [hs_bounds.1])
    (by simp only [x3]; linarith [hs_bounds.2])
    (by simp only [x3, x4]; field_simp; linear_combination hs2)
  simpa [fl_x4] using h

private lemma step_4 : (GenContFract.of x4).s.head = some ⟨1, 3⟩ ∧
    ∀ n : ℕ, (GenContFract.of x4).s.get? (n + 1) = (GenContFract.of x5).s.get? n := by
  have h := step_pair x4 x5 3
    (by simp only [x4]; linarith [hs_bounds.1])
    (by simp only [x4]; linarith [hs_bounds.2])
    (by simp only [x4, x5]; field_simp; linear_combination hs2)
  simpa [fl_x5] using h

private lemma step_5 : (GenContFract.of x5).s.head = some ⟨1, 12⟩ ∧
    ∀ n : ℕ, (GenContFract.of x5).s.get? (n + 1) = (GenContFract.of x6).s.get? n := by
  have h := step_pair x5 x6 3
    (by simp only [x5]; linarith [hs_bounds.1])
    (by simp only [x5]; linarith [hs_bounds.2])
    (by simp only [x5, x6]; field_simp; linear_combination hs2)
  simpa [fl_x6] using h

private lemma step_6 : (GenContFract.of x6).s.head = some ⟨1, 3⟩ ∧
    ∀ n : ℕ, (GenContFract.of x6).s.get? (n + 1) = (GenContFract.of x7).s.get? n := by
  have h := step_pair x6 x7 12
    (by simp only [x6]; linarith [hs_bounds.1])
    (by simp only [x6]; linarith [hs_bounds.2])
    (by simp only [x6, x7]; field_simp; linear_combination hs2)
  simpa [fl_x7] using h

private lemma step_7 : (GenContFract.of x7).s.head = some ⟨1, 3⟩ ∧
    ∀ n : ℕ, (GenContFract.of x7).s.get? (n + 1) = (GenContFract.of x8).s.get? n := by
  have h := step_pair x7 x8 3
    (by simp only [x7]; linarith [hs_bounds.1])
    (by simp only [x7]; linarith [hs_bounds.2])
    (by simp only [x7, x8]; field_simp; linear_combination hs2)
  simpa [fl_x8] using h

private lemma step_8 : (GenContFract.of x8).s.head = some ⟨1, 1⟩ ∧
    ∀ n : ℕ, (GenContFract.of x8).s.get? (n + 1) = (GenContFract.of x9).s.get? n := by
  have h := step_pair x8 x9 3
    (by simp only [x8]; linarith [hs_bounds.1])
    (by simp only [x8]; linarith [hs_bounds.2])
    (by simp only [x8, x9]; field_simp; linear_combination hs2)
  simpa [fl_x9] using h

private lemma step_9 : (GenContFract.of x9).s.head = some ⟨1, 1⟩ ∧
    ∀ n : ℕ, (GenContFract.of x9).s.get? (n + 1) = (GenContFract.of x10).s.get? n := by
  have h := step_pair x9 x10 1
    (by simp only [x9]; linarith [hs_bounds.1])
    (by simp only [x9]; linarith [hs_bounds.2])
    (by simp only [x9, x10]; field_simp; linear_combination hs2)
  simpa [fl_x10] using h

private lemma step_10 : (GenContFract.of x10).s.head = some ⟨1, 4⟩ ∧
    ∀ n : ℕ, (GenContFract.of x10).s.get? (n + 1) = (GenContFract.of x11).s.get? n := by
  have h := step_pair x10 x11 1
    (by simp only [x10]; linarith [hs_bounds.1])
    (by simp only [x10]; linarith [hs_bounds.2])
    (by simp only [x10, x11]; field_simp; linear_combination hs2)
  simpa [fl_x11] using h

private lemma step_11 : (GenContFract.of x11).s.head = some ⟨1, 50⟩ ∧
    ∀ n : ℕ, (GenContFract.of x11).s.get? (n + 1) = (GenContFract.of x12).s.get? n := by
  have h := step_pair x11 x12 4
    (by simp only [x11]; linarith [hs_bounds.1])
    (by simp only [x11]; linarith [hs_bounds.2])
    (by simp only [x11, x12]; field_simp; linear_combination hs2)
  simpa [fl_x12] using h

private lemma step_12 : (GenContFract.of x12).s.head = some ⟨1, 4⟩ ∧
    ∀ n : ℕ, (GenContFract.of x12).s.get? (n + 1) = (GenContFract.of x1).s.get? n := by
  have h := step_pair x12 x1 50
    (by simp only [x12]; push_cast; linarith [hs_bounds.1])
    (by simp only [x12]; push_cast; linarith [hs_bounds.2])
    (by simp only [x12, x1]; field_simp; linear_combination hs2)
  simpa [fl_x1] using h

private def p (r : ℕ) : ℝ :=
  match r % 12 with
  | 0 => 4
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 3
  | 5 => 12
  | 6 => 3
  | 7 => 3
  | 8 => 1
  | 9 => 1
  | 10 => 4
  | _ => 50

private lemma s_get?_periodic (k : ℕ) :
    (GenContFract.of x0).s.get? (k + 12) = (GenContFract.of x0).s.get? k := by
  cases k with
  | zero =>
    calc
      (GenContFract.of x0).s.get? 12 = (GenContFract.of x1).s.get? 11 := step_0.2 11
      _ = (GenContFract.of x2).s.get? 10 := step_1.2 10
      _ = (GenContFract.of x3).s.get? 9 := step_2.2 9
      _ = (GenContFract.of x4).s.get? 8 := step_3.2 8
      _ = (GenContFract.of x5).s.get? 7 := step_4.2 7
      _ = (GenContFract.of x6).s.get? 6 := step_5.2 6
      _ = (GenContFract.of x7).s.get? 5 := step_6.2 5
      _ = (GenContFract.of x8).s.get? 4 := step_7.2 4
      _ = (GenContFract.of x9).s.get? 3 := step_8.2 3
      _ = (GenContFract.of x10).s.get? 2 := step_9.2 2
      _ = (GenContFract.of x11).s.get? 1 := step_10.2 1
      _ = (GenContFract.of x12).s.get? 0 := step_11.2 0
      _ = some ⟨1, 4⟩ := step_12.1
      _ = (GenContFract.of x0).s.get? 0 := step_0.1.symm
  | succ m =>
    calc
      (GenContFract.of x0).s.get? (m + 1 + 12) = (GenContFract.of x1).s.get? (m + 12) := step_0.2 _
      _ = (GenContFract.of x2).s.get? (m + 11) := step_1.2 _
      _ = (GenContFract.of x3).s.get? (m + 10) := step_2.2 _
      _ = (GenContFract.of x4).s.get? (m + 9) := step_3.2 _
      _ = (GenContFract.of x5).s.get? (m + 8) := step_4.2 _
      _ = (GenContFract.of x6).s.get? (m + 7) := step_5.2 _
      _ = (GenContFract.of x7).s.get? (m + 6) := step_6.2 _
      _ = (GenContFract.of x8).s.get? (m + 5) := step_7.2 _
      _ = (GenContFract.of x9).s.get? (m + 4) := step_8.2 _
      _ = (GenContFract.of x10).s.get? (m + 3) := step_9.2 _
      _ = (GenContFract.of x11).s.get? (m + 2) := step_10.2 _
      _ = (GenContFract.of x12).s.get? (m + 1) := step_11.2 _
      _ = (GenContFract.of x1).s.get? m := step_12.2 m
      _ = (GenContFract.of x0).s.get? (m + 1) := (step_0.2 m).symm

private lemma s_get?_base (r : ℕ) (hr : r < 12) :
    (GenContFract.of x0).s.get? r = some ⟨1, p r⟩ := by
  interval_cases r
  · exact step_0.1
  · rw [step_0.2 0]; exact step_1.1
  · rw [step_0.2 1, step_1.2 0]; exact step_2.1
  · rw [step_0.2 2, step_1.2 1, step_2.2 0]; exact step_3.1
  · rw [step_0.2 3, step_1.2 2, step_2.2 1, step_3.2 0]; exact step_4.1
  · rw [step_0.2 4, step_1.2 3, step_2.2 2, step_3.2 1, step_4.2 0]; exact step_5.1
  · rw [step_0.2 5, step_1.2 4, step_2.2 3, step_3.2 2, step_4.2 1, step_5.2 0]; exact step_6.1
  · rw [step_0.2 6, step_1.2 5, step_2.2 4, step_3.2 3, step_4.2 2, step_5.2 1, step_6.2 0]
    exact step_7.1
  · rw [step_0.2 7, step_1.2 6, step_2.2 5, step_3.2 4, step_4.2 3, step_5.2 2, step_6.2 1,
      step_7.2 0]
    exact step_8.1
  · rw [step_0.2 8, step_1.2 7, step_2.2 6, step_3.2 5, step_4.2 4, step_5.2 3, step_6.2 2,
      step_7.2 1, step_8.2 0]
    exact step_9.1
  · rw [step_0.2 9, step_1.2 8, step_2.2 7, step_3.2 6, step_4.2 5, step_5.2 4, step_6.2 3,
      step_7.2 2, step_8.2 1, step_9.2 0]
    exact step_10.1
  · rw [step_0.2 10, step_1.2 9, step_2.2 8, step_3.2 7, step_4.2 6, step_5.2 5, step_6.2 4,
      step_7.2 3, step_8.2 2, step_9.2 1, step_10.2 0]
    exact step_11.1

private lemma s_get?_eq (k : ℕ) : (GenContFract.of x0).s.get? k = some ⟨1, p k⟩ := by
  have hshift : ∀ q r : ℕ, (GenContFract.of x0).s.get? (12 * q + r) =
      (GenContFract.of x0).s.get? r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 12 * (q + 1) + r = 12 * q + r + 12 by ring, s_get?_periodic, ih]
  rw [← Nat.div_add_mod k 12, hshift (k / 12) (k % 12),
    s_get?_base (k % 12) (Nat.mod_lt k (by omega))]
  simp [p]

private noncomputable def u (m : ℕ) : ℝ := ((GenContFract.of x0).contsAux m).a

private lemma u_rec (k : ℕ) : u (k + 2) = p k * u (k + 1) + u k := by
  have h := GenContFract.contsAux_recurrence (g := GenContFract.of x0) (n := k)
    (s_get?_eq k) rfl rfl
  have ha := congrArg GenContFract.Pair.a h
  simpa [u] using ha

private lemma p_add_12 (k : ℕ) : p (k + 12) = p k := by
  simp [p]

private lemma p_mul_12_add (q r : ℕ) : p (12 * q + r) = p r := by
  simp [p]

private lemma block_step (q : ℕ) :
    u (12 * q + 12) = 139020 * u (12 * q + 1) + 30451 * u (12 * q) ∧
      u (12 * q + 13) = 6981451 * u (12 * q + 1) + 1529220 * u (12 * q) := by
  have h0 : u (12 * q + 2) = 4 * u (12 * q + 1) + u (12 * q) := by
    simpa [p] using u_rec (12 * q)
  have h1 : u (12 * q + 3) = 1 * u (12 * q + 2) + u (12 * q + 1) := by
    simpa [p, add_assoc] using u_rec (12 * q + 1)
  have h2 : u (12 * q + 4) = 1 * u (12 * q + 3) + u (12 * q + 2) := by
    simpa [p, add_assoc] using u_rec (12 * q + 2)
  have h3 : u (12 * q + 5) = 3 * u (12 * q + 4) + u (12 * q + 3) := by
    simpa [p, add_assoc] using u_rec (12 * q + 3)
  have h4 : u (12 * q + 6) = 3 * u (12 * q + 5) + u (12 * q + 4) := by
    simpa [p, add_assoc] using u_rec (12 * q + 4)
  have h5 : u (12 * q + 7) = 12 * u (12 * q + 6) + u (12 * q + 5) := by
    simpa [p, add_assoc] using u_rec (12 * q + 5)
  have h6 : u (12 * q + 8) = 3 * u (12 * q + 7) + u (12 * q + 6) := by
    simpa [p, add_assoc] using u_rec (12 * q + 6)
  have h7 : u (12 * q + 9) = 3 * u (12 * q + 8) + u (12 * q + 7) := by
    simpa [p, add_assoc] using u_rec (12 * q + 7)
  have h8 : u (12 * q + 10) = 1 * u (12 * q + 9) + u (12 * q + 8) := by
    simpa [p, add_assoc] using u_rec (12 * q + 8)
  have h9 : u (12 * q + 11) = 1 * u (12 * q + 10) + u (12 * q + 9) := by
    simpa [p, add_assoc] using u_rec (12 * q + 9)
  have h10 : u (12 * q + 12) = 4 * u (12 * q + 11) + u (12 * q + 10) := by
    simpa [p, add_assoc] using u_rec (12 * q + 10)
  have h11 : u (12 * q + 13) = 50 * u (12 * q + 12) + u (12 * q + 11) := by
    simpa [p, add_assoc] using u_rec (12 * q + 11)
  constructor
  · rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
    ring
  · rw [h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
    ring

private noncomputable def w (m : ℕ) : ℝ := u (m + 24) - 7011902 * u (m + 12) + u m

private lemma w_block_zero (q : ℕ) : w (12 * q) = 0 ∧ w (12 * q + 1) = 0 := by
  have bq := block_step q
  have bq1 := block_step (q + 1)
  simp only [mul_add, mul_one, add_assoc] at bq1
  constructor
  · simp only [w]
    rw [show 12 * q + 24 = 12 * q + (12 + 12) by ring, bq1.1,
      show 12 * q + (12 + 1) = 12 * q + 13 by ring, bq.1, bq.2]
    ring
  · simp only [w]
    rw [show 12 * q + 1 + 24 = 12 * q + (12 + 13) by ring, bq1.2,
      show 12 * q + (12 + 1) = 12 * q + 13 by ring,
      show 12 * q + 1 + 12 = 12 * q + 13 by ring, bq.1, bq.2]
    ring

private lemma w_rec (m : ℕ) : w (m + 2) = p m * w (m + 1) + w m := by
  have hm := u_rec m
  have hm12 := u_rec (m + 12)
  have hm24 := u_rec (m + 24)
  rw [p_add_12] at hm12
  rw [p_add_12, p_add_12] at hm24
  simp only [w]
  rw [show m + 2 + 24 = m + 24 + 2 by ring, show m + 2 + 12 = m + 12 + 2 by ring,
    show m + 1 + 24 = m + 24 + 1 by ring, show m + 1 + 12 = m + 12 + 1 by ring]
  rw [hm, hm12, hm24]
  ring

private lemma w_zero (m : ℕ) : w m = 0 := by
  have hqr : ∀ q r : ℕ, w (12 * q + r) = 0 ∧ w (12 * q + r + 1) = 0 := by
    intro q r
    induction r with
    | zero => simpa using w_block_zero q
    | succ r ih =>
      refine ⟨ih.2, ?_⟩
      rw [show 12 * q + (r + 1) + 1 = 12 * q + r + 2 by ring, w_rec, ih.2, ih.1]
      ring
  have h := (hqr (m / 12) (m % 12)).1
  rwa [Nat.div_add_mod] at h

private theorem solution_main : ∀ n : ℕ, a (n + 24) = 7011902 * a (n + 12) - a n := by
  intro n
  have ha : ∀ k : ℕ, a k = u (k + 1) := fun k => rfl
  have hw := w_zero (n + 1)
  simp only [w] at hw
  rw [ha (n + 24), ha (n + 12), ha n]
  linarith

end OMA.Proof_oeis_a042220

theorem OMA.solution : type_of% @OMA.S_oeis_a042220.main :=
  OMA.Proof_oeis_a042220.solution_main
