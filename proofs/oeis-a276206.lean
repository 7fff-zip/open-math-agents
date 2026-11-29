import OMAStatements.S_oeis_a276206

/-!
Proof of OEIS A276206 conjectures:
1. `a n` equals `A051039 ((Nat.digits 5 n).idxOf 4 + 1)` if `4 ∈ Nat.digits 5 n`, and `0` otherwise.
2. For all `j` and `n < 5 ^ j`, `a n = (gen j).getD n 0`.
-/

namespace OMA.S_oeis_a276206.Proof

private def all4 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3
private def all5 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4
private def any4 (f : ℕ → Bool) : Bool := f 0 || f 1 || f 2 || f 3
private def any5 (f : ℕ → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4
private def all16 (f : ℕ → Bool) : Bool := all4 fun i => all4 fun j => f (4 * i + j)
private def all64 (f : ℕ → Bool) : Bool := all4 fun i => all16 fun j => f (16 * i + j)
private def all256 (f : ℕ → Bool) : Bool := all16 fun i => all16 fun j => f (16 * i + j)
private def all15 (f : ℕ → Bool) : Bool := all16 fun i => i == 15 || f i
private def all40 (f : ℕ → Bool) : Bool :=
  all16 f && all16 (fun i => f (16 + i)) && all4 (fun i => f (32 + i)) && all4 (fun i => f (36 + i))

private lemma all4_iff (f : ℕ → Bool) : all4 f = true ↔ ∀ i < 4, f i = true := by
  simp only [all4, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩

private lemma all5_iff (f : ℕ → Bool) : all5 f = true ↔ ∀ i < 5, f i = true := by
  simp only [all5, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩

private lemma any4_iff (f : ℕ → Bool) : any4 f = true ↔ ∃ i < 4, f i = true := by
  simp only [any4, Bool.or_eq_true]
  constructor
  · rintro (((h0 | h1) | h2) | h3)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
  · rintro ⟨i, hi, h⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · left; left; left; exact h
    · left; left; right; exact h
    · left; right; exact h
    · right; exact h

private lemma any5_iff (f : ℕ → Bool) : any5 f = true ↔ ∃ i < 5, f i = true := by
  simp only [any5, Bool.or_eq_true]
  constructor
  · rintro ((((h0 | h1) | h2) | h3) | h4)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  · rintro ⟨i, hi, h⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl
    · left; left; left; left; exact h
    · left; left; left; right; exact h
    · left; left; right; exact h
    · left; right; exact h
    · right; exact h

private lemma all16_iff (f : ℕ → Bool) : all16 f = true ↔ ∀ i < 16, f i = true := by
  rw [all16, all4_iff]
  constructor
  · intro h k hk
    have := (all4_iff _).mp (h (k / 4) (by omega)) (k % 4) (by omega)
    simpa [show 4 * (k / 4) + k % 4 = k by omega] using this
  · intro h i hi
    rw [all4_iff]
    intro j hj
    exact h _ (by omega)

private lemma all64_iff (f : ℕ → Bool) : all64 f = true ↔ ∀ i < 64, f i = true := by
  rw [all64, all4_iff]
  constructor
  · intro h k hk
    have := (all16_iff _).mp (h (k / 16) (by omega)) (k % 16) (by omega)
    simpa [show 16 * (k / 16) + k % 16 = k by omega] using this
  · intro h i hi
    rw [all16_iff]
    intro j hj
    exact h _ (by omega)

private lemma all256_iff (f : ℕ → Bool) : all256 f = true ↔ ∀ i < 256, f i = true := by
  rw [all256, all16_iff]
  constructor
  · intro h k hk
    have := (all16_iff _).mp (h (k / 16) (by omega)) (k % 16) (by omega)
    simpa [show 16 * (k / 16) + k % 16 = k by omega] using this
  · intro h i hi
    rw [all16_iff]
    intro j hj
    exact h _ (by omega)

private lemma all15_iff (f : ℕ → Bool) : all15 f = true ↔ ∀ i < 15, f i = true := by
  rw [all15, all16_iff]
  constructor
  · intro h i hi
    have := h i (by omega)
    simpa [show (i == 15) = false from beq_false_of_ne (by omega)] using this
  · intro h i hi
    by_cases h15 : i = 15
    · simp [h15]
    · simp [h i (by omega)]

private lemma all40_iff (f : ℕ → Bool) : all40 f = true ↔ ∀ i < 40, f i = true := by
  simp only [all40, Bool.and_eq_true, all16_iff, all4_iff]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi
    rcases (by omega : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 36) ∨ (36 ≤ i ∧ i < 40)) with
      h | h | h | h
    · exact h0 i h
    · simpa [show 16 + (i - 16) = i by omega] using h1 (i - 16) (by omega)
    · simpa [show 32 + (i - 32) = i by omega] using h2 (i - 32) (by omega)
    · simpa [show 36 + (i - 36) = i by omega] using h3 (i - 36) (by omega)
  · intro h
    exact ⟨⟨⟨fun i hi => h i (by omega), fun i hi => h (16 + i) (by omega)⟩,
      fun i hi => h (32 + i) (by omega)⟩, fun i hi => h (36 + i) (by omega)⟩

-- Section 1: Closed form c for A051039
private def c (i : ℕ) : ℕ := if i ≤ 5 then 2 ^ (i - 1) else 15 * i - 59

private lemma c_cases (i : ℕ) :
    (i ≤ 5 ∧ c i = 2 ^ (i - 1)) ∨ (6 ≤ i ∧ c i = 15 * i - 59) := by
  unfold c
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

private lemma c_pos {i : ℕ} (_hi : 1 ≤ i) : 0 < c i := by
  rcases c_cases i with ⟨h, eq⟩ | ⟨h, eq⟩
  · rw [eq]; exact Nat.pow_pos (by omega)
  · omega

private lemma c_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : c i < c j := by
  rcases c_cases i with ⟨_, hci⟩ | ⟨_, hci⟩ <;>
    rcases c_cases j with ⟨_, hcj⟩ | ⟨_, hcj⟩
  · rw [hci, hcj]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · have : 2 ^ (i - 1) ≤ 16 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : i - 1 ≤ 4)
      simpa using this
    omega
  · omega
  · omega

private lemma c_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : c i = c j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (c_strictMono hi hij).ne
  · rfl
  · exact absurd h.symm (c_strictMono hj hij).ne

private def isSmallC (x : ℕ) : Bool := x == 0 || x == 1 || x == 2 || x == 4 || x == 8

private def all9 (f : ℕ → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

private lemma all9_iff (f : ℕ → Bool) : all9 f = true ↔ ∀ i < 9, f i = true := by
  simp only [all9, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩

private lemma small3_ne_15_dec :
    all9 (fun a => all9 fun b => all9 fun d =>
      !(isSmallC a && isSmallC b && isSmallC d) || (a + b + d != 15)) = true := by
  decide

private lemma small2_ne_14_dec :
    all9 (fun a => all9 fun b =>
      !(isSmallC a && isSmallC b) || (a + b != 14)) = true := by
  decide

private lemma small3_ne_15 {a b d : ℕ} (ha : isSmallC a = true) (hb : isSmallC b = true)
    (hd : isSmallC d = true) : a + b + d ≠ 15 := by
  have ha9 : a < 9 := by simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at ha; omega
  have hb9 : b < 9 := by simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at hb; omega
  have hd9 : d < 9 := by simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at hd; omega
  have h := (all9_iff _).mp ((all9_iff _).mp ((all9_iff _).mp small3_ne_15_dec a ha9) b hb9) d hd9
  simp [ha, hb, hd] at h
  exact h

private lemma small2_ne_14 {a b : ℕ} (ha : isSmallC a = true) (hb : isSmallC b = true) :
    a + b ≠ 14 := by
  have ha9 : a < 9 := by simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at ha; omega
  have hb9 : b < 9 := by simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at hb; omega
  have h := (all9_iff _).mp ((all9_iff _).mp small2_ne_14_dec a ha9) b hb9
  simp [ha, hb] at h
  exact h

private lemma c_split_ge6 {i x : ℕ} (hx : x = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ x = c j) :
    isSmallC x = true ∨ ∃ k, 1 ≤ k ∧ k + 4 < i ∧ x = 15 * k + 1 := by
  rcases hx with rfl | ⟨j, hj1, hjlt, rfl⟩
  · left; simp [isSmallC]
  · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ 6 ≤ j) with
      rfl | rfl | rfl | rfl | rfl | hj6
    · left; simp [c, isSmallC]
    · left; simp [c, isSmallC]
    · left; simp [c, isSmallC]
    · left; simp [c, isSmallC]
    · right; refine ⟨1, by omega, by omega, ?_⟩; simp [c]
    · right; refine ⟨j - 4, by omega, by omega, ?_⟩
      rcases c_cases j with ⟨_, _⟩ | ⟨_, hc⟩ <;> omega

private lemma isSmallC_le8 {x : ℕ} (hx : isSmallC x = true) : x ≤ 8 := by
  simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at hx
  omega

private lemma c_no_sum_ge6 {i : ℕ} (hi : 6 ≤ i) {x1 x2 x3 x4 : ℕ}
    (h1 : x1 = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ x1 = c j)
    (h2 : x2 = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ x2 = c j)
    (h3 : x3 = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ x3 = c j)
    (h4 : x4 = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ x4 = c j) :
    x1 + x2 + x3 + x4 ≠ c i := by
  have hci : c i = 15 * (i - 4) + 1 := by
    rcases c_cases i with ⟨_, _⟩ | ⟨_, eq⟩ <;> omega
  rw [hci]
  have step3 : ∀ a b d : ℕ, isSmallC a = true → isSmallC b = true → isSmallC d = true →
      ∀ y : ℕ, (∃ k, 1 ≤ k ∧ k + 4 < i ∧ y = 15 * k + 1) →
      a + b + d + y ≠ 15 * (i - 4) + 1 := by
    intro a b d ha hb hd y ⟨k, _, hki, hy⟩ heq
    have ha8 := isSmallC_le8 ha
    have hb8 := isSmallC_le8 hb
    have hd8 := isSmallC_le8 hd
    have h15 : a + b + d = 0 ∨ a + b + d = 15 := by omega
    rcases h15 with h0 | h15'
    · omega
    · exact small3_ne_15 ha hb hd h15'
  have step2 : ∀ a b : ℕ, isSmallC a = true → isSmallC b = true →
      ∀ y z : ℕ, (∃ k, 1 ≤ k ∧ k + 4 < i ∧ y = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ z = 15 * k + 1) →
      a + b + y + z ≠ 15 * (i - 4) + 1 := by
    intro a b ha hb y z ⟨k1, _, _, hy⟩ ⟨k2, _, _, hz⟩ heq
    have ha8 := isSmallC_le8 ha
    have hb8 := isSmallC_le8 hb
    have h14 : a + b = 14 := by omega
    exact small2_ne_14 ha hb h14
  have step1 : ∀ a : ℕ, isSmallC a = true →
      ∀ y z w : ℕ, (∃ k, 1 ≤ k ∧ k + 4 < i ∧ y = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ z = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ w = 15 * k + 1) →
      a + y + z + w ≠ 15 * (i - 4) + 1 := by
    intro a ha y z w ⟨k1, _, _, hy⟩ ⟨k2, _, _, hz⟩ ⟨k3, _, _, hw⟩ heq
    have ha8 := isSmallC_le8 ha
    omega
  have step0 : ∀ x y z w : ℕ,
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ x = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ y = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ z = 15 * k + 1) →
      (∃ k, 1 ≤ k ∧ k + 4 < i ∧ w = 15 * k + 1) →
      x + y + z + w ≠ 15 * (i - 4) + 1 := by
    intro x y z w ⟨k1, _, _, hx⟩ ⟨k2, _, _, hy⟩ ⟨k3, _, _, hz⟩ ⟨k4, _, _, hw⟩ heq
    omega
  rcases c_split_ge6 h1 with s1 | l1 <;>
    rcases c_split_ge6 h2 with s2 | l2 <;>
    rcases c_split_ge6 h3 with s3 | l3 <;>
    rcases c_split_ge6 h4 with s4 | l4
  · have hle8 : ∀ x, isSmallC x = true → x ≤ 8 := @isSmallC_le8
    have h1 := hle8 _ s1; have h2 := hle8 _ s2; have h3 := hle8 _ s3; have h4 := hle8 _ s4
    by_cases hi6 : i = 6
    · subst hi6
      intro heq
      have hodd : x1 % 2 = 1 ∨ x2 % 2 = 1 ∨ x3 % 2 = 1 ∨ x4 % 2 = 1 := by omega
      have hone : ∀ x, isSmallC x = true → x % 2 = 1 → x = 1 := by
        intro x hx ho; simp only [isSmallC, Bool.or_eq_true, beq_iff_eq] at hx; omega
      rcases hodd with ho | ho | ho | ho
      · have := hone _ s1 ho; omega
      · have := hone _ s2 ho; omega
      · have := hone _ s3 ho; omega
      · have := hone _ s4 ho; omega
    · omega
  · exact step3 _ _ _ s1 s2 s3 _ l4
  · intro h; exact step3 _ _ _ s1 s2 s4 _ l3 (by omega)
  · exact step2 _ _ s1 s2 _ _ l3 l4
  · intro h; exact step3 _ _ _ s1 s3 s4 _ l2 (by omega)
  · intro h; exact step2 _ _ s1 s3 _ _ l2 l4 (by omega)
  · intro h; exact step2 _ _ s1 s4 _ _ l2 l3 (by omega)
  · exact step1 _ s1 _ _ _ l2 l3 l4
  · intro h; exact step3 _ _ _ s2 s3 s4 _ l1 (by omega)
  · intro h; exact step2 _ _ s2 s3 _ _ l1 l4 (by omega)
  · intro h; exact step2 _ _ s2 s4 _ _ l1 l3 (by omega)
  · intro h; exact step1 _ s2 _ _ _ l1 l3 l4 (by omega)
  · intro h; exact step2 _ _ s3 s4 _ _ l1 l2 (by omega)
  · intro h; exact step1 _ s3 _ _ _ l1 l2 l4 (by omega)
  · intro h; exact step1 _ s4 _ _ _ l1 l2 l3 (by omega)
  · exact step0 _ _ _ _ l1 l2 l3 l4

private lemma c_no_sum_le5 {i t : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (ht : t + 1 < i)
    {b1 b2 b3 : ℕ}
    (hb1 : b1 = 0 ∨ ∃ j, t + 2 ≤ j ∧ j < i ∧ b1 = 2 ^ (j - 1))
    (hb2 : b2 = 0 ∨ ∃ j, t + 2 ≤ j ∧ j < i ∧ b2 = 2 ^ (j - 1))
    (hb3 : b3 = 0 ∨ ∃ j, t + 2 ≤ j ∧ j < i ∧ b3 = 2 ^ (j - 1)) :
    2 ^ t + b1 + b2 + b3 ≠ 2 ^ (i - 1) := by
  have hdvd : ∀ b, (b = 0 ∨ ∃ j, t + 2 ≤ j ∧ j < i ∧ b = 2 ^ (j - 1)) → 2 ^ (t + 1) ∣ b := by
    intro b hb
    rcases hb with rfl | ⟨j, hj1, _, rfl⟩
    · exact dvd_zero _
    · exact Nat.pow_dvd_pow 2 (by omega)
  have h1 := hdvd b1 hb1
  have h2 := hdvd b2 hb2
  have h3 := hdvd b3 hb3
  have hi_dvd : 2 ^ (t + 1) ∣ 2 ^ (i - 1) := Nat.pow_dvd_pow 2 (by omega)
  intro heq
  have hsum_dvd : 2 ^ (t + 1) ∣ b1 + b2 + b3 := dvd_add (dvd_add h1 h2) h3
  have ht_dvd : 2 ^ (t + 1) ∣ 2 ^ t := by
    have hsub : 2 ^ (i - 1) - (b1 + b2 + b3) = 2 ^ t := by omega
    rw [← hsub]
    exact Nat.dvd_sub hi_dvd hsum_dvd
  have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) ht_dvd
  have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private lemma sum_sub_1_to_14 (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 14) :
    ∃ s ⊆ ({1, 2, 4, 8} : Finset ℕ), 1 ≤ s.card ∧ s.card ≤ 3 ∧ ∑ x ∈ s, x = r := by
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{1}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 2}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 4}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2, 4}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 2, 4}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2, 8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 2, 8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{4, 8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{1, 4, 8}, by decide, by decide, by decide, by decide⟩
  · exact ⟨{2, 4, 8}, by decide, by decide, by decide, by decide⟩

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD, List.getElem?_append_right hi]

private lemma list_getLastD_append {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => simp [List.getLastD]
  | cons _ t ih =>
    cases t with
    | nil => simp [List.getLastD]
    | cons _ _ => simp [List.getLastD]

private lemma finset_card_le_four_sum {s : Finset ℕ} (hs1 : 1 ≤ s.card) (hs4 : s.card ≤ 4) :
    ∃ x1 x2 x3 x4 : ℕ,
      (x1 = 0 ∨ x1 ∈ s) ∧ (x2 = 0 ∨ x2 ∈ s) ∧ (x3 = 0 ∨ x3 ∈ s) ∧ (x4 = 0 ∨ x4 ∈ s) ∧
      ∑ x ∈ s, x = x1 + x2 + x3 + x4 := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨a, ha⟩
  let s1 := s.erase a
  have hsum1 : ∑ x ∈ s, x = a + ∑ x ∈ s1, x := (Finset.add_sum_erase s id ha).symm
  have hcard1 : s1.card = s.card - 1 := Finset.card_erase_of_mem ha
  by_cases hs1e : s1.Nonempty
  · rcases hs1e with ⟨b, hb⟩
    let s2 := s1.erase b
    have hsum2 : ∑ x ∈ s1, x = b + ∑ x ∈ s2, x := (Finset.add_sum_erase s1 id hb).symm
    have hcard2 : s2.card = s1.card - 1 := Finset.card_erase_of_mem hb
    have hb_s : b ∈ s := Finset.mem_of_mem_erase hb
    by_cases hs2e : s2.Nonempty
    · rcases hs2e with ⟨d, hd⟩
      let s3 := s2.erase d
      have hsum3 : ∑ x ∈ s2, x = d + ∑ x ∈ s3, x := (Finset.add_sum_erase s2 id hd).symm
      have hcard3 : s3.card = s2.card - 1 := Finset.card_erase_of_mem hd
      have hd_s : d ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)
      by_cases hs3e : s3.Nonempty
      · rcases hs3e with ⟨e, he⟩
        have hcard4 : (s3.erase e).card = 0 := by rw [Finset.card_erase_of_mem he]; omega
        have hs4e : s3.erase e = ∅ := Finset.card_eq_zero.mp hcard4
        have hsum4 : ∑ x ∈ s3, x = e := by
          have := (Finset.add_sum_erase s3 id he).symm
          rw [hs4e, Finset.sum_empty, add_zero] at this
          exact this
        have he_s : e ∈ s :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
        refine ⟨a, b, d, e, Or.inr ha, Or.inr hb_s, Or.inr hd_s, Or.inr he_s, ?_⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs3e, Finset.sum_empty] at hsum3
        refine ⟨a, b, d, 0, Or.inr ha, Or.inr hb_s, Or.inr hd_s, Or.inl rfl, ?_⟩
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs2e, Finset.sum_empty] at hsum2
      refine ⟨a, b, 0, 0, Or.inr ha, Or.inr hb_s, Or.inl rfl, Or.inl rfl, ?_⟩
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs1e, Finset.sum_empty] at hsum1
    refine ⟨a, 0, 0, 0, Or.inr ha, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    omega

private lemma znext_spec (k : ℕ) (L : List ℕ) (hlen : L.length = k + 1)
    (hget : ∀ j ≤ k, L.getD j 0 = c (j + 1)) (hlast : L.getLastD 0 = c (k + 1)) :
    znext L = c (k + 2) := by
  have hmem_L : ∀ x ∈ L, ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ x = c i := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    have := hget j (by omega)
    simpa [List.getD, hj] using this
  have hget_mem : ∀ j ≤ k, c (j + 1) ∈ L := fun j hj => by
    have hjlt : j < L.length := by omega
    have := hget j hj
    simp only [List.getD, List.getElem?_eq_getElem hjlt, Option.getD_some] at this
    rw [← this]
    exact List.getElem_mem hjlt
  have hmem_set : c (k + 2) ∈ {m | L.getLastD 0 < m ∧
      ¬ ∃ s ⊆ L.toFinset, 1 ≤ s.card ∧ s.card ≤ 4 ∧ ∑ x ∈ s, x = m} := by
    rw [hlast]
    refine ⟨c_strictMono (by omega) (by omega), ?_⟩
    rintro ⟨s, hs_sub, hs1, hs4, hsum⟩
    by_cases hk4 : k < 4
    · have hle_sum : ∑ x ∈ s, x ≤ ∑ x ∈ L.toFinset, x :=
        Finset.sum_le_sum_of_subset hs_sub
      have hL_sum : ∑ x ∈ L.toFinset, x ≤ 15 := by
        have hsub15 : L.toFinset ⊆ ({1, 2, 4, 8} : Finset ℕ) := by
          intro x hx
          rcases hmem_L x (List.mem_toFinset.mp hx) with ⟨i, hi1, hi2, rfl⟩
          rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
            simp [c]
        have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub15
        have h15 : ∑ x ∈ ({1, 2, 4, 8} : Finset ℕ), x = 15 := by decide
        omega
      have hsum_le : ∑ x ∈ s, x ≤ c (k + 1) * 2 - 1 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
        · have hsub1 : L.toFinset ⊆ ({1} : Finset ℕ) := fun x hx => by
            rcases hmem_L x (List.mem_toFinset.mp hx) with ⟨i, hi1, hi2, rfl⟩
            have : i = 1 := by omega
            subst this; simp [c]
          have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) (hs_sub.trans hsub1)
          simp [c] at this ⊢; omega
        · have hsub2 : L.toFinset ⊆ ({1, 2} : Finset ℕ) := fun x hx => by
            rcases hmem_L x (List.mem_toFinset.mp hx) with ⟨i, hi1, hi2, rfl⟩
            rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> simp [c]
          have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) (hs_sub.trans hsub2)
          have h3 : ∑ x ∈ ({1, 2} : Finset ℕ), x = 3 := by decide
          simp [c] at this ⊢; omega
        · have hsub3 : L.toFinset ⊆ ({1, 2, 4} : Finset ℕ) := fun x hx => by
            rcases hmem_L x (List.mem_toFinset.mp hx) with ⟨i, hi1, hi2, rfl⟩
            rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> simp [c]
          have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) (hs_sub.trans hsub3)
          have h7 : ∑ x ∈ ({1, 2, 4} : Finset ℕ), x = 7 := by decide
          simp [c] at this ⊢; omega
        · simp [c] at hsum ⊢; omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · simp [c] at hsum hsum_le; omega
      · simp [c] at hsum hsum_le; omega
      · simp [c] at hsum hsum_le; omega
      · simp [c] at hsum hsum_le; omega
    · rcases finset_card_le_four_sum hs1 hs4 with ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hsum4⟩
      have conv : ∀ x, (x = 0 ∨ x ∈ s) → (x = 0 ∨ ∃ j, 1 ≤ j ∧ j < k + 2 ∧ x = c j) := by
        intro x hx
        rcases hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmem_L x (List.mem_toFinset.mp (hs_sub hxs)) with ⟨j, hj1, hj2, rfl⟩
          exact Or.inr ⟨j, hj1, by omega, rfl⟩
      exact c_no_sum_ge6 (by omega) (conv x1 hx1) (conv x2 hx2) (conv x3 hx3) (conv x4 hx4)
        (by omega)
  have hlb : ∀ m ∈ {m | L.getLastD 0 < m ∧
      ¬ ∃ s ⊆ L.toFinset, 1 ≤ s.card ∧ s.card ≤ 4 ∧ ∑ x ∈ s, x = m},
      c (k + 2) ≤ m := by
    rintro m ⟨hgt, hno⟩
    rw [hlast] at hgt
    by_contra hlt
    have hm_lt : m < c (k + 2) := by omega
    by_cases hk0 : k = 0
    · subst hk0; simp [c] at hgt hm_lt; omega
    · by_cases hk4 : k < 4
      · have hm_range : 1 ≤ m ∧ m ≤ 15 := by
          rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
          · simp [c] at hgt hm_lt; omega
          · simp [c] at hgt hm_lt; omega
          · simp [c] at hgt hm_lt; omega
        by_cases hm15 : m = 15
        · subst hm15
          have hk3 : k = 3 := by
            rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
            · simp [c] at hm_lt
            · simp [c] at hm_lt
            · rfl
          subst hk3
          apply hno
          refine ⟨{1, 2, 4, 8}, ?_, by decide, by decide, by decide⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | rfl | rfl | rfl
          · simpa [c] using hget_mem 0 (by omega)
          · simpa [c] using hget_mem 1 (by omega)
          · simpa [c] using hget_mem 2 (by omega)
          · simpa [c] using hget_mem 3 (by omega)
        · rcases sum_sub_1_to_14 m hm_range.1 (by omega) with ⟨s, hs_sub, hs1, hs3, hsum⟩
          apply hno
          refine ⟨s, ?_, hs1, by omega, hsum⟩
          intro x hx
          have hxm := hs_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
          rw [List.mem_toFinset]
          rcases hxm with rfl | rfl | rfl | rfl
          · simpa [c] using hget_mem 0 (by omega)
          · simpa [c] using hget_mem 1 (by omega)
          · have hk2 : 2 ≤ k := by
              by_contra hlt
              have hk1 : k = 1 := by omega
              have h4 : 4 ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := fun x : ℕ => x)
                (fun _ _ => Nat.zero_le _) hx
              rw [hk1] at hm_lt
              simp [c] at hm_lt
              omega
            simpa [c] using hget_mem 2 hk2
          · have hk3 : 3 ≤ k := by
              by_contra hlt
              have h8 : 8 ≤ ∑ x ∈ s, x := Finset.single_le_sum (f := fun x : ℕ => x)
                (fun _ _ => Nat.zero_le _) hx
              rcases (by omega : k = 1 ∨ k = 2) with hk1 | hk2
              · rw [hk1] at hm_lt; simp [c] at hm_lt; omega
              · rw [hk2] at hm_lt; simp [c] at hm_lt; omega
            simpa [c] using hget_mem 3 hk3
      · have hck1 : c (k + 1) = if k = 4 then 16 else 15 * (k + 1) - 59 := by
          by_cases hk4eq : k = 4
          · subst hk4eq; simp [c]
          · rcases c_cases (k + 1) with ⟨hk5, _⟩ | ⟨_, eq⟩
            · omega
            · rw [if_neg hk4eq, eq]
        have hck2 : c (k + 2) = 15 * (k + 2) - 59 := by
          rcases c_cases (k + 2) with ⟨hk5, _⟩ | ⟨_, eq⟩
          · omega
          · exact eq
        have hdiff : 1 ≤ m - c (k + 1) ∧ m - c (k + 1) ≤ 14 := by
          by_cases hk4eq : k = 4
          · subst hk4eq; simp only [↓reduceIte] at hck1; rw [hck1] at hgt; rw [hck2] at hm_lt; omega
          · rw [if_neg hk4eq] at hck1; rw [hck1] at hgt; rw [hck2] at hm_lt; omega
        rcases sum_sub_1_to_14 (m - c (k + 1)) hdiff.1 hdiff.2 with ⟨s, hs_sub, hs1, hs3, hsum⟩
        have hck_not_mem : c (k + 1) ∉ s := by
          intro hmem
          have hx := hs_sub hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          have hge16 : 16 ≤ c (k + 1) := by
            by_cases hk4eq : k = 4
            · subst hk4eq; simp [c]
            · rw [hck1, if_neg hk4eq]; omega
          omega
        apply hno
        refine ⟨insert (c (k + 1)) s, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rw [List.mem_toFinset]
          rcases hx with rfl | hxs
          · exact hget_mem k le_rfl
          · have hxm := hs_sub hxs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
            rcases hxm with rfl | rfl | rfl | rfl
            · simpa [c] using hget_mem 0 (by omega)
            · simpa [c] using hget_mem 1 (by omega)
            · simpa [c] using hget_mem 2 (by omega)
            · simpa [c] using hget_mem 3 (by omega)
        · rw [Finset.card_insert_of_notMem hck_not_mem]; omega
        · rw [Finset.card_insert_of_notMem hck_not_mem]; omega
        · rw [Finset.sum_insert hck_not_mem, hsum]; omega
  unfold znext
  exact le_antisymm (Nat.sInf_le hmem_set) (hlb _ (Nat.sInf_mem ⟨_, hmem_set⟩))

private lemma zterms_spec (k : ℕ) :
    (zterms k).length = k + 1 ∧
      (∀ j ≤ k, (zterms k).getD j 0 = c (j + 1)) ∧
      (zterms k).getLastD 0 = c (k + 1) ∧
      znext (zterms k) = c (k + 2) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, by simp [zterms, c], ?_⟩
    · intro j hj; rcases Nat.le_zero.mp hj with rfl; simp [zterms, c]
    · exact znext_spec 0 [1] rfl (fun j hj => by rcases Nat.le_zero.mp hj with rfl; simp [c])
        (by simp [c])
  | succ k ih =>
    rcases ih with ⟨hlen, hget, hlast, hnext⟩
    have hlen1 : (zterms (k + 1)).length = k + 2 := by simp [zterms, hlen]
    have hget1 : ∀ j ≤ k + 1, (zterms (k + 1)).getD j 0 = c (j + 1) := by
      intro j hj
      rw [zterms]
      by_cases hjk : j ≤ k
      · rw [list_getD_append_left _ _ _ (by omega)]
        exact hget j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        rw [list_getD_append_right _ _ _ (by omega), hlen, Nat.sub_self]
        simpa [List.getD] using hnext
    have hlast1 : (zterms (k + 1)).getLastD 0 = c (k + 2) := by
      rw [zterms, list_getLastD_append, hnext]
    exact ⟨hlen1, hget1, hlast1, znext_spec (k + 1) (zterms (k + 1)) hlen1 hget1 hlast1⟩

private lemma A051039_eq {i : ℕ} (hi : 1 ≤ i) : A051039 i = c i := by
  have := (zterms_spec (i - 1)).2.1 (i - 1) le_rfl
  rw [A051039, this, Nat.sub_add_cancel hi]

-- Section 2: Base-5 digits and B
private def has4 : ℕ → Bool
  | 0 => false
  | n + 1 => ((n + 1) % 5 == 4) || has4 ((n + 1) / 5)

private def pos4 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 5 = 4 then 0 else pos4 ((n + 1) / 5) + 1

private lemma has4_step {n : ℕ} (hn : 0 < n) :
    has4 n = ((n % 5 == 4) || has4 (n / 5)) := by
  cases n with
  | zero => omega
  | succ m => rw [has4.eq_2]

private lemma pos4_step {n : ℕ} (hn : 0 < n) :
    pos4 n = if n % 5 = 4 then 0 else pos4 (n / 5) + 1 := by
  cases n with
  | zero => omega
  | succ m => rw [pos4.eq_2]

private lemma has4_iff_mem_digits (n : ℕ) : has4 n = true ↔ 4 ∈ Nat.digits 5 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [has4]
    | succ m =>
      rw [has4_step (Nat.succ_pos m), Nat.digits_def' (by decide) (Nat.succ_pos m)]
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      rw [ih ((m + 1) / 5) (Nat.div_lt_self (Nat.succ_pos m) (by decide)), eq_comm]

private lemma pos4_eq_idxOf {n : ℕ} (h : has4 n = true) :
    (Nat.digits 5 n).idxOf 4 = pos4 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [has4] at h
    | succ m =>
      rw [pos4_step (Nat.succ_pos m), Nat.digits_def' (by decide) (Nat.succ_pos m)]
      by_cases h4 : (m + 1) % 5 = 4
      · rw [if_pos h4, h4, List.idxOf_cons_self]
      · rw [if_neg h4, List.idxOf_cons_ne _ (by omega)]
        rw [has4_step (Nat.succ_pos m), Bool.or_eq_true, beq_iff_eq] at h
        have hsub : has4 ((m + 1) / 5) = true := h.resolve_left h4
        rw [ih ((m + 1) / 5) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) hsub]

private def B (n : ℕ) : ℕ := if has4 n then c (pos4 n + 1) else 0

private lemma B_eq_stmt (n : ℕ) :
    B n = if 4 ∈ Nat.digits 5 n then A051039 ((Nat.digits 5 n).idxOf 4 + 1) else 0 := by
  by_cases h : has4 n = true
  · have hm : 4 ∈ Nat.digits 5 n := (has4_iff_mem_digits n).mp h
    rw [B, if_pos h, if_pos hm, pos4_eq_idxOf h, A051039_eq (by omega)]
  · have hfalse : has4 n = false := Bool.eq_false_iff.mpr h
    have hm : 4 ∉ Nat.digits 5 n := fun hm' => h ((has4_iff_mem_digits n).mpr hm')
    rw [B, if_neg (by simp [hfalse]), if_neg hm]

private lemma B_pos_of_has4 {n : ℕ} (h : has4 n = true) : 0 < B n := by
  rw [B, if_pos h]
  exact c_pos (by omega)

private lemma has4_mul_pow_add (t q r : ℕ) (hr : r < 5 ^ t) :
    has4 (q * 5 ^ t + r) = (has4 r || has4 q) := by
  induction t generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [has4]
  | succ t ih =>
    have hpow : 5 ^ (t + 1) = 5 * 5 ^ t := by ring
    have hlt : r / 5 < 5 ^ t := by rw [hpow] at hr; omega
    have hmod : (q * 5 ^ (t + 1) + r) % 5 = r % 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring, Nat.add_mul_mod_self_left]
    have hdiv : (q * 5 ^ (t + 1) + r) / 5 = q * 5 ^ t + r / 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring,
        Nat.add_mul_div_left _ _ (by omega), add_comm]
    by_cases htot : q * 5 ^ (t + 1) + r = 0
    · have hq0 : q = 0 := by
        by_contra hq
        have : 5 ^ (t + 1) ≤ q * 5 ^ (t + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hq)
        have : 0 < 5 ^ (t + 1) := Nat.pow_pos (by omega)
        omega
      have hr0 : r = 0 := by omega
      simp [hq0, hr0, has4]
    · have hpos : 0 < q * 5 ^ (t + 1) + r := Nat.pos_of_ne_zero htot
      rw [has4_step hpos, hmod, hdiv, ih q (r / 5) hlt]
      by_cases hr0 : r = 0
      · subst hr0
        simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hr0), Bool.or_assoc]

private lemma pos4_mul_pow_add_of_has4 (t q r : ℕ) (hr : r < 5 ^ t) (h : has4 r = true) :
    pos4 (q * 5 ^ t + r) = pos4 r ∧ pos4 r < t := by
  induction t generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [has4] at h
  | succ t ih =>
    have hr_pos : 0 < r := by
      cases r with
      | zero => simp [has4] at h
      | succ _ => omega
    have htot_pos : 0 < q * 5 ^ (t + 1) + r := Nat.add_pos_right _ hr_pos
    have hpow : 5 ^ (t + 1) = 5 * 5 ^ t := by ring
    have hmod : (q * 5 ^ (t + 1) + r) % 5 = r % 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring, Nat.add_mul_mod_self_left]
    have hdiv : (q * 5 ^ (t + 1) + r) / 5 = q * 5 ^ t + r / 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring,
        Nat.add_mul_div_left _ _ (by omega), add_comm]
    rw [pos4_step htot_pos, pos4_step hr_pos, hmod, hdiv]
    by_cases hr5 : r % 5 = 4
    · rw [if_pos hr5, if_pos hr5]
      exact ⟨rfl, Nat.succ_pos t⟩
    · rw [if_neg hr5, if_neg hr5]
      rw [has4_step hr_pos, Bool.or_eq_true, beq_iff_eq] at h
      have hsub := ih q (r / 5) (by rw [hpow] at hr; omega) (h.resolve_left hr5)
      exact ⟨by omega, by omega⟩

private lemma pos4_mul_pow_add_of_no4 (t q r : ℕ) (hr : r < 5 ^ t) (h : has4 r = false)
    (hq : has4 q = true) :
    pos4 (q * 5 ^ t + r) = pos4 q + t := by
  induction t generalizing q r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ t ih =>
    have hq_pos : 0 < q := by
      cases q with
      | zero => simp [has4] at hq
      | succ _ => omega
    have htot_pos : 0 < q * 5 ^ (t + 1) + r :=
      Nat.add_pos_left (Nat.mul_pos hq_pos (Nat.pow_pos (by omega))) r
    have hpow : 5 ^ (t + 1) = 5 * 5 ^ t := by ring
    have hmod : (q * 5 ^ (t + 1) + r) % 5 = r % 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring, Nat.add_mul_mod_self_left]
    have hdiv : (q * 5 ^ (t + 1) + r) / 5 = q * 5 ^ t + r / 5 := by
      rw [hpow, show q * (5 * 5 ^ t) + r = r + 5 * (q * 5 ^ t) by ring,
        Nat.add_mul_div_left _ _ (by omega), add_comm]
    have hr5 : r % 5 ≠ 4 := by
      intro h4
      have hr_pos : 0 < r := by
        cases r with | zero => omega | succ _ => omega
      rw [has4_step hr_pos, h4] at h
      simp at h
    have hr_div : has4 (r / 5) = false := by
      by_cases hr0 : r = 0
      · subst hr0; simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hr0), Bool.or_eq_false_iff] at h
        exact h.2
    rw [pos4_step htot_pos, hmod, hdiv, if_neg hr5, ih q (r / 5) (by rw [hpow] at hr; omega) hr_div hq]
    omega

private lemma B_mul_pow_add (t q r : ℕ) (hr : r < 5 ^ t) :
    B (q * 5 ^ t + r) =
      if has4 r then B r else if has4 q then c (pos4 q + t + 1) else 0 := by
  by_cases hr4 : has4 r = true
  · have htot : has4 (q * 5 ^ t + r) = true := by
      rw [has4_mul_pow_add t q r hr, hr4, Bool.true_or]
    have hp := (pos4_mul_pow_add_of_has4 t q r hr hr4).1
    simp [B, hr4, htot, hp]
  · have hr4f : has4 r = false := Bool.eq_false_iff.mpr hr4
    rw [if_neg (by simp [hr4f])]
    by_cases hq4 : has4 q = true
    · have htot : has4 (q * 5 ^ t + r) = true := by
        rw [has4_mul_pow_add t q r hr, hr4f, Bool.false_or, hq4]
      have hp := pos4_mul_pow_add_of_no4 t q r hr hr4f hq4
      simp [B, hq4, htot, hp]
    · have hq4f : has4 q = false := Bool.eq_false_iff.mpr hq4
      have htot : has4 (q * 5 ^ t + r) = false := by
        rw [has4_mul_pow_add t q r hr, hr4f, hq4f, Bool.false_or]
      simp [B, hq4f, htot]

-- Section 3: Non-conflict of B
private lemma factor_5_pow (d : ℕ) (hd : 0 < d) :
    ∃ t u : ℕ, 0 < u ∧ ¬ (5 ∣ u) ∧ d = 5 ^ t * u := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h5 : 5 ∣ d
    · rcases h5 with ⟨d', rfl⟩
      have hd' : 0 < d' := by omega
      rcases ih d' (by omega) hd' with ⟨t, u, hu, hnd, heq⟩
      refine ⟨t + 1, u, hu, hnd, ?_⟩
      rw [heq]; ring
    · exact ⟨0, d, hd, h5, by simp⟩

private lemma no_ap_B {n d : ℕ} (hd : 1 ≤ d) (h4d : 4 * d ≤ n) :
    B (n - 4 * d) + B (n - 3 * d) + B (n - 2 * d) + B (n - d) ≠ B n := by
  rcases factor_5_pow d (by omega) with ⟨t, u, hu_pos, hu5, rfl⟩
  set q := n / 5 ^ t
  set r0 := n % 5 ^ t
  have hpow_pos : 0 < 5 ^ t := Nat.pow_pos (by omega)
  have hr0_lt : r0 < 5 ^ t := Nat.mod_lt n hpow_pos
  have hqn : q * 5 ^ t + r0 = n := by
    dsimp only [q, r0]
    rw [mul_comm]
    exact Nat.div_add_mod n (5 ^ t)
  have h4u_le : 4 * u ≤ q := by
    exact (Nat.le_div_iff_mul_le hpow_pos).mpr (by nlinarith)
  have hsplit : ∀ r : ℕ, r ≤ 4 → n - r * (5 ^ t * u) = (q - r * u) * 5 ^ t + r0 := by
    intro r hr
    have hru : r * u ≤ q := calc
      r * u ≤ 4 * u := Nat.mul_le_mul_right u hr
      _ ≤ q := h4u_le
    have hmul : r * (5 ^ t * u) = r * u * 5 ^ t := by ring
    have hle : r * u * 5 ^ t ≤ q * 5 ^ t := Nat.mul_le_mul_right _ hru
    rw [hmul, ← hqn]
    have := Nat.sub_mul q (r * u) (5 ^ t)
    omega
  by_cases hr04 : has4 r0 = true
  · have hpos_B : 0 < B r0 := B_pos_of_has4 hr04
    have hBn : B n = B r0 := by
      rw [← hqn, B_mul_pow_add t q r0 hr0_lt, if_pos hr04]
    have hBr : ∀ r ≤ 4, B (n - r * (5 ^ t * u)) = B r0 := fun r hr => by
      rw [hsplit r hr, B_mul_pow_add t (q - r * u) r0 hr0_lt, if_pos hr04]
    have h1 := hBr 1 (by omega)
    rw [one_mul] at h1
    rw [hBr 4 (by omega), hBr 3 (by omega), hBr 2 (by omega), h1, hBn]
    omega
  · have hr0f : has4 r0 = false := Bool.eq_false_iff.mpr hr04
    have hBn_eq : B n = if has4 q then c (pos4 q + t + 1) else 0 := by
      rw [← hqn, B_mul_pow_add t q r0 hr0_lt, if_neg (by simp [hr0f])]
    have hBr_eq : ∀ r ≤ 4,
        B (n - r * (5 ^ t * u)) = if has4 (q - r * u) then c (pos4 (q - r * u) + t + 1) else 0 :=
      fun r hr => by
      rw [hsplit r hr, B_mul_pow_add t (q - r * u) r0 hr0_lt, if_neg (by simp [hr0f])]
    have hu_mod : u % 5 ≠ 0 := fun h => hu5 (Nat.dvd_of_mod_eq_zero h)
    have hdistinct : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → a ≠ b →
        (q - a * u) % 5 ≠ (q - b * u) % 5 := by
      intro a b ha hb hab heq
      have hqa : a * u ≤ q := calc
        a * u ≤ 4 * u := Nat.mul_le_mul_right u ha
        _ ≤ q := h4u_le
      have hqb : b * u ≤ q := calc
        b * u ≤ 4 * u := Nat.mul_le_mul_right u hb
        _ ≤ q := h4u_le
      rcases (by omega : a < b ∨ b < a) with hlt | hlt
      · have hsub : b * u - a * u = (b - a) * u := (Nat.sub_mul b a u).symm
        have hdiff : (q - a * u) - (q - b * u) = (b - a) * u := by omega
        have h5 : 5 ∣ (b - a) * u := by rw [← hdiff]; exact Nat.dvd_of_mod_eq_zero (by omega)
        rcases Nat.Prime.dvd_mul Nat.prime_five |>.mp h5 with hba | hu5'
        · have : b - a < 5 := by omega
          have : 0 < b - a := by omega
          exact absurd (Nat.le_of_dvd (by omega) hba) (by omega)
        · exact hu5 hu5'
      · have hsub : a * u - b * u = (a - b) * u := (Nat.sub_mul a b u).symm
        have hdiff : (q - b * u) - (q - a * u) = (a - b) * u := by omega
        have h5 : 5 ∣ (a - b) * u := by rw [← hdiff]; exact Nat.dvd_of_mod_eq_zero (by omega)
        rcases Nat.Prime.dvd_mul Nat.prime_five |>.mp h5 with hab' | hu5'
        · have : a - b < 5 := by omega
          have : 0 < a - b := by omega
          exact absurd (Nat.le_of_dvd (by omega) hab') (by omega)
        · exact hu5 hu5'
    have hexists4 : ∃ r_hit ≤ 4, (q - r_hit * u) % 5 = 4 := by
      let f : Fin 5 → Fin 5 := fun x => ⟨(q - x.1 * u) % 5, Nat.mod_lt _ (by omega)⟩
      have hinj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        have : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
        exact hdistinct x.1 y.1 (by omega) (by omega) this (congrArg Fin.val hxy)
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      rcases hsurj ⟨4, by omega⟩ with ⟨r, hr⟩
      exact ⟨r.1, by omega, congrArg Fin.val hr⟩
    rcases hexists4 with ⟨r_hit, hr_hit_le, hr_hit_mod⟩
    have hr_hit_pos : 0 < q - r_hit * u := by omega
    have hr_hit_has4 : has4 (q - r_hit * u) = true := by
      rw [has4_step hr_hit_pos, hr_hit_mod]; simp
    have hr_hit_pos4 : pos4 (q - r_hit * u) = 0 := by
      rw [pos4_step hr_hit_pos, if_pos hr_hit_mod]
    have hB_hit : B (n - r_hit * (5 ^ t * u)) = c (t + 1) := by
      rw [hBr_eq r_hit hr_hit_le, if_pos hr_hit_has4, hr_hit_pos4]
      simp
    have hne_mod : ∀ r ≤ 4, r ≠ r_hit → (q - r * u) % 5 ≠ 4 := fun r hr hne heq =>
      hdistinct r r_hit hr hr_hit_le hne (heq.trans hr_hit_mod.symm)
    have hB_other : ∀ r ≤ 4, r ≠ r_hit →
        B (n - r * (5 ^ t * u)) = 0 ∨
        ∃ j, t + 2 ≤ j ∧ B (n - r * (5 ^ t * u)) = c j := by
      intro r hr hne
      rw [hBr_eq r hr]
      by_cases h4 : has4 (q - r * u) = true
      · right
        have hpos : 0 < q - r * u := by
          cases hq_eq : q - r * u with
          | zero => simp [hq_eq, has4] at h4
          | succ _ => omega
        have hp_ge : 1 ≤ pos4 (q - r * u) := by
          rw [pos4_step hpos, if_neg (hne_mod r hr hne)]
          omega
        refine ⟨pos4 (q - r * u) + t + 1, by omega, by rw [if_pos h4]⟩
      · left; simp [h4]
    by_cases hr_zero : r_hit = 0
    · subst hr_zero
      have hBn_val : B n = c (t + 1) := by simpa using hB_hit
      rw [hBn_val]
      rcases hB_other 4 (by omega) (by omega) with h4 | ⟨j4, hj4, h4⟩ <;>
        rcases hB_other 3 (by omega) (by omega) with h3 | ⟨j3, hj3, h3⟩ <;>
        rcases hB_other 2 (by omega) (by omega) with h2 | ⟨j2, hj2, h2⟩ <;>
        rcases hB_other 1 (by omega) (by omega) with h1 | ⟨j1, hj1, h1⟩
      · rw [one_mul] at h1
        simp only [h4, h3, h2, h1, add_zero]
        exact (c_pos (by omega)).ne
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j1); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j2); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j2); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j3); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j3); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j3); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j3); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
      · rw [one_mul] at h1; have := c_strictMono (by omega : 1 ≤ t + 1) (by omega : t + 1 < j4); omega
    · have hsum_lb : c (t + 1) ≤
          B (n - 4 * (5 ^ t * u)) + B (n - 3 * (5 ^ t * u)) +
            B (n - 2 * (5 ^ t * u)) + B (n - (5 ^ t * u)) := by
        rcases (by omega : r_hit = 1 ∨ r_hit = 2 ∨ r_hit = 3 ∨ r_hit = 4) with
          rfl | rfl | rfl | rfl <;>
        · try rw [one_mul] at hB_hit
          try rw [hB_hit]
          omega
      have hct_pos : 0 < c (t + 1) := c_pos (by omega)
      rcases hB_other 0 (by omega) (by omega) with h0 | ⟨i, hi_ge, hi_eq⟩
      · have hBn0 : B n = 0 := by simpa using h0
        rw [hBn0]; omega
      · have hBn_eq' : B n = c i := by simpa using hi_eq
        rw [hBn_eq']
        have hlt_ci : ∀ r ≤ 4, r ≠ r_hit → B (n - r * (5 ^ t * u)) < c i →
            B (n - r * (5 ^ t * u)) = 0 ∨
            ∃ j, t + 2 ≤ j ∧ j < i ∧ B (n - r * (5 ^ t * u)) = c j := by
          intro r hr hne hlt
          rcases hB_other r hr hne with h0 | ⟨j, hj_ge, hj_eq⟩
          · exact Or.inl h0
          · right
            have hjlt : j < i := by
              by_contra hge
              have : c i ≤ c j := by
                rcases lt_trichotomy i j with hij | rfl | hij
                · exact (c_strictMono (by omega) hij).le
                · exact le_rfl
                · omega
              omega
            exact ⟨j, hj_ge, hjlt, hj_eq⟩
        by_contra heq
        have hall_lt : ∀ r, 1 ≤ r → r ≤ 4 → r ≠ r_hit → B (n - r * (5 ^ t * u)) < c i := by
          intro r hr1 hr4 hne
          have hge_other : c (t + 1) + B (n - r * (5 ^ t * u)) ≤
              B (n - 4 * (5 ^ t * u)) + B (n - 3 * (5 ^ t * u)) +
              B (n - 2 * (5 ^ t * u)) + B (n - (5 ^ t * u)) := by
            have hhit1 := hB_hit
            rcases (by omega : r_hit = 1 ∨ r_hit = 2 ∨ r_hit = 3 ∨ r_hit = 4) with
              rfl | rfl | rfl | rfl <;>
              rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
                rfl | rfl | rfl | rfl <;>
              (try exact absurd rfl hne) <;>
              (try rw [one_mul] at hhit1) <;>
              (try rw [one_mul]) <;>
              (try rw [hhit1]) <;>
              omega
          try rw [one_mul]
          omega
        by_cases hi6 : 6 ≤ i
        · have hterm : ∀ r, 1 ≤ r → r ≤ 4 →
              B (n - r * (5 ^ t * u)) = 0 ∨ ∃ j, 1 ≤ j ∧ j < i ∧ B (n - r * (5 ^ t * u)) = c j := by
            intro r hr1 hr4
            by_cases hhit : r = r_hit
            · subst hhit
              right; exact ⟨t + 1, by omega, by omega, hB_hit⟩
            · rcases hlt_ci r hr4 hhit (hall_lt r hr1 hr4 hhit) with h0 | ⟨j, hj1, hj2, hjeq⟩
              · exact Or.inl h0
              · right; exact ⟨j, by omega, hj2, hjeq⟩
          have ht1 := hterm 1 (by omega) (by omega)
          rw [one_mul] at ht1
          exact c_no_sum_ge6 hi6 (hterm 4 (by omega) (by omega)) (hterm 3 (by omega) (by omega))
            (hterm 2 (by omega) (by omega)) ht1 heq
        · have hi5 : i ≤ 5 := by omega
          have hci_pow : c i = 2 ^ (i - 1) := by
            rcases c_cases i with ⟨_, eq⟩ | ⟨_, _⟩ <;> omega
          have hterm_pow : ∀ r, 1 ≤ r → r ≤ 4 → r ≠ r_hit →
              B (n - r * (5 ^ t * u)) = 0 ∨
              ∃ j, t + 2 ≤ j ∧ j < i ∧ B (n - r * (5 ^ t * u)) = 2 ^ (j - 1) := by
            intro r hr1 hr4 hne
            rcases hlt_ci r hr4 hne (hall_lt r hr1 hr4 hne) with h0 | ⟨j, hj1, hj2, hjeq⟩
            · exact Or.inl h0
            · right; refine ⟨j, hj1, hj2, ?_⟩
              rw [hjeq]
              rcases c_cases j with ⟨_, eq⟩ | ⟨_, _⟩ <;> omega
          have hhit_pow : c (t + 1) = 2 ^ t := by
            have ht5 : t + 1 ≤ 5 := by omega
            rcases c_cases (t + 1) with ⟨_, eq⟩ | ⟨_, _⟩
            · rw [eq]; simp
            · omega
          rcases (by omega : r_hit = 1 ∨ r_hit = 2 ∨ r_hit = 3 ∨ r_hit = 4) with
            rfl | rfl | rfl | rfl
          · have h2 := hterm_pow 2 (by omega) (by omega) (by omega)
            have h3 := hterm_pow 3 (by omega) (by omega) (by omega)
            have h4 := hterm_pow 4 (by omega) (by omega) (by omega)
            rw [one_mul] at hB_hit
            exact c_no_sum_le5 (by omega) hi5 (by omega) h4 h3 h2 (by omega)
          · have h1 := hterm_pow 1 (by omega) (by omega) (by omega)
            have h3 := hterm_pow 3 (by omega) (by omega) (by omega)
            have h4 := hterm_pow 4 (by omega) (by omega) (by omega)
            rw [one_mul] at h1
            exact c_no_sum_le5 (by omega) hi5 (by omega) h4 h3 h1 (by omega)
          · have h1 := hterm_pow 1 (by omega) (by omega) (by omega)
            have h2 := hterm_pow 2 (by omega) (by omega) (by omega)
            have h4 := hterm_pow 4 (by omega) (by omega) (by omega)
            rw [one_mul] at h1
            exact c_no_sum_le5 (by omega) hi5 (by omega) h4 h2 h1 (by omega)
          · have h1 := hterm_pow 1 (by omega) (by omega) (by omega)
            have h2 := hterm_pow 2 (by omega) (by omega) (by omega)
            have h3 := hterm_pow 3 (by omega) (by omega) (by omega)
            rw [one_mul] at h1
            exact c_no_sum_le5 (by omega) hi5 (by omega) h3 h2 h1 (by omega)
private def sMask : ℕ := 0xffffffffffffffffffffffffffffff000000000000000fffffffffffffff00000ffffffffff00000ffffffffff0000000000000000000000000fffff07fff07fff07fff07fff07fff07fff0000000000000000001f0001f0001f0000007fff07fff0000007fff07fff00000000000000000000000000001f7bdef7bdef7bdef7bdef7bdef7bdef000000000000000084210842108421000007bdef7bdef000007bdef7bdef00000000000000000000000000842103def03def03def03def03def03def0000000000000000000100001000010000003deb03def0000003deb03def000000000000000000000000000001
private def baseS : List (List ℕ) := [[0x860781de0d1d0730e87d0602305c1901c0500400, 0x8b4781d60d1d8730e07d0e42302c1901c0500400, 0x860782c60d0e4731887d0902305c190180500400, 0x478782ba0d0e0730e47d08823044190180500400, 0x2cd1d1de0d1d0371bc7d08823044190100500400, 0x2b51d1da0d1d4370e07d08023038190100500400, 0x2d91d1d60d210370bc7d08023034190100500400, 0x2d51d22a0d1c8371607d07c230341900c0500400, 0x470b42260d0d87315c7d07c1e0301900c0500400, 0x7b0b42b20d1d8730887d0b81e00c190100500400, 0x2c4b42220d1d4731587d0841e024190080500400, 0x2acb42ba0d1d0730847d0741e020190080500400, 0x2ccaa2ae0d1c85515c7d0741e0081900c0500400, 0x2c8aa29e0d200551507d0701e008190040502400, 0x2d4aa1fe0d204550707d07c1e004190100502000, 0x2c8aa1fe0d200550d07d0041e0081900c0501800], [0x2acaa1ecaf1485505c7d0581404c1901c0500400, 0x2a0aa1ecaf1dc5505c7d04c1402c1901c0500400, 0x29caa288af144551247d04c1405c190180500400, 0x284aa298af1d8550a87d04814044190180500400, 0x298a0284af11c4610c7d04814044190100500400, 0x29ca022caf1e4460a47d05414038190100500400, 0x3bca0288af1dc460987d04c14034190100500400, 0x290a0228af114461107d054140341900c0500400, 0x27ca0224af1d8411087d048140301900c0500400, 0x3b0a0274af10c410947d0481400c190100500400, 0x278a0220af110410887d04414024190080500400, 0x27ca0270af138410fc7d04014020190080500400, 0x2709b27caf108410847d04c0f0081900c0500400, 0x2749b288af100410f87d0400f008190040502400, 0x2749b1fcaf204410f47d0740f004190100502000, 0x2689b1fcaf0fc411347d0040f0081900c0501800], [0x2b09b1ecaf0f43c0447d0540f0341901c0500400, 0x2a49b1ecaf1dc3c0587d0480f02c1901c0500400, 0x2ac9b260af0f43c0407d0440f030190180500400, 0x2a09b254af0bc3c0407d0480f030190180500400, 0x268e6254af0bc0f0447d03814030190100500400, 0x250e61c8af0b80f0387d0341402c190100500400, 0x420e6250af0b00f0407d0381402c190100500400, 0x2a4e61c4af1c00f0347d0301402c1900c0500400, 0x2a4a51c0af0ac2d0307d0340a0401900c0500400, 0x29ca524caf1bc2d0347d02c0a00c190100500400, 0x260a51bcaf1c02d02c7d0300a024190080500400, 0x248a5254af0a82d0347d02c0a020190080500400, 0x29891248af1dc280307d0380a0081900c0500400, 0x2909124caf0a4280347d0380a008190040506000, 0x394911fcaf2042802c7d0480a004190100502000, 0x28c911fcaf0ac2802c7d0040a0081900c0501800], [0x248911ec961ac0a0247d01c0f020190580500400, 0x23c911ec961dc0a0207d0480f0181901c0500400, 0x2389125c961a80a0307d0180f020190540500400, 0x240912349602c0a0207d0180f01c190480500400, 0x2348c238960240a01c7d02005030190102d00400, 0x2388c1c8960200a0247d01c05018190102d00400, 0x2788c2349601c0a0187d0200502c190102d00400, 0x22c8c1c4960180a0207d01c050341900c2d00400, 0x24c9b1c0960240501c7d010140301900c2800400, 0x2389b020961a00501c7d0101400c190482800400, 0x23c9b01c96020050187d0101402c190082800400, 0x2689b0189601c050207d00c14034190082800400, 0x22c05224960100a0207d00c0f0081904c1e00400, 0x22c052289600c0a0247d0380f008190041e05c00, 0x6ec05020960100a0087d0480f004190741e04400, 0x228050189600c0a0087d0040f02c190701e04000], [0x1ac6e188641845f0e9770602305c1901c0500400, 0x3a06e188641785f0e1770e42302c1901c0500400, 0x1a86e194640e45f189770902305c190180500400, 0x1846e198640e05f0e57708823044190180500400, 0x1845f19864174371797708823044190100500400, 0x1805f178641b0370e17708023038190100500400, 0x1785f18c641ac370bd7708023034190100500400, 0x1ac5f17064180371617707c230341900c0500400, 0x1745f170640d87315d7707c1e0301900c0500400, 0x1a05f16c6417473089770b81e00c190100500400, 0x1a05f16c6417073159770841e024190080500400, 0x1705f1746416c73085770741e020190080500400, 0x19c5a170641785515d770741e0081900c0500400, 0x16c5a1806417455151770701e008190040502400, 0x1a05a16c641a8550717707c1e004190100502000, 0x1745a1706419c550d1770041e0081900c0501800], [0x24c5a160641485505d770581404c1901c0500400, 0x2405a164641785505d7704c1402c1901c0500400, 0x1ac5a16464144551257704c1405c190180500400, 0x1a85a15c64174550a97704814044190180500400, 0x1b46915c6411c4610d7704814044190100500400, 0x1b06915864160460a57705414038190100500400, 0x1ac6915864164460997704c14034190100500400, 0x18069160641144611177054140341900c0500400, 0x1a05f15c641604110977048140301900c0500400, 0x23c5f1886410c41095770481400c190100500400, 0x2385f15864110410897704414024190080500400, 0x2345f18464138410fd7704014020190080500400, 0x1786917464108410857704c0f0081900c0500400, 0x1746918064100410f9770400f008190040502400, 0x1a869170641a0410f5770740f004190100502000, 0x19c6916c640fc41135770040f0081900c0501800], [0x2fc5a160640f43c045770540f0341901c0500400, 0x1805a160641783c059770480f02c1901c0500400, 0x1785a15c640f43c041770440f030190180500400, 0x2e85a15c640bc3c041770480f030190180500400, 0x1645a160640bc0f0457703814030190100500400, 0x1605a158640b80f039770341402c190100500400, 0x1645a150640b00f041770381402c190100500400, 0x15c5a158641440f035770301402c1900c0500400, 0x1605514c640ac2d031770340a0401900c0500400, 0x1585514c6413c2d0357702c0a00c190100500400, 0x15c551486413c2d02d770300a024190080500400, 0x14855144640a82d0357702c0a020190080500400, 0x1a0501506413828031770380a0081900c0500400, 0x14450158640a428035770380a008190040506000, 0x13c50134641442802d770480a004190100502000, 0x19c50134640ac2802d770040a0081900c0501800], [0x1845f1384b1480a0257701c0f020190580500400, 0x1785f1304b1800a021770480f0181901c0500400, 0x1485f1344b1440a031770180f020190540500400, 0x1445f1304b02c0a021770180f01c190480500400, 0x250501284b0240a01d7702005030190102d00400, 0x24c501304b0200a0257701c05018190102d00400, 0x268501284b01c0a019770200502c190102d00400, 0x24c501304b0180a0217701c050341900c2d00400, 0x13c911244b0240501d77010140301900c2800400, 0x174910204b13c0501d770101400c190482800400, 0x1709101c4b02005019770101402c190082800400, 0x16c910184b01c050217700c14034190082800400, 0x554051244b0100a0217700c0f0081904c1e00400, 0x25c0511c4b00c0a025770380f008190041e05c00, 0x23c050204b0100a009770480f004190741e04400, 0x4f8050184b00c0a009770040f02c190701e04000], [0x1bc691244b120410e8fa0602305c1901c0500400, 0x4cc691244b114410e0fa0e42302c1901c0500400, 0x1bc691304b0e4410f8fa0902305c190180500400, 0x1b4691304b0e0410e4fa08823044190180500400, 0x1805a1284b100370f8fa08823044190100500400, 0x1a05a1004b0fc370e0fa08023038190100500400, 0x1b05a1304b100370bcfa08023034190100500400, 0x1785a0fc4b0f8370f4fa07c230341900c0500400, 0x184550f84b0d83c100fa07c1e0301900c0500400, 0x170551244b0f43c088fa0b81e00c190100500400, 0x174550f44b0f83c100fa0841e024190080500400, 0x1a0551244b0f43c084fa0741e020190080500400, 0x16c5a1204b1143c0ecfa0741e0081900c0500400, 0x1645a1244b1083c0ecfa0701e008190040502400, 0x1ac5a11c4b13c3c070fa07c1e004190100502000, 0x1605a11c4b1103c0d0fa0041e0081900c0501800], [0x1204610d130e43c05cfa0581404c1901c0500400, 0x114461251311c3c05cfa04c1402c1901c0500400, 0x11c46109130e03c0f8fa04c1405c190180500400, 0x11046109130e03c0a8fa04814044190180500400, 0x12041115130e8370e4fa04814044190100500400, 0x11c41101130e8370a4fa05414038190100500400, 0x1144110d130e437098fa04c14034190100500400, 0x138410fd130e0370e8fa054140341900c0500400, 0x110460f9130d8370e4fa048140301900c0500400, 0x110460fd130d837094fa0481400c190100500400, 0x10c460f5130d837088fa04414024190080500400, 0x108460f9130d4370e0fa04014020190080500400, 0x13c3c0fd130d437084fa04c0f0081900c0500400, 0x1083c0ed130d4370f8fa0400f008190040502400, 0x1443c0d1130d8370fcfa0740f004190100502000, 0x1103c0d1130d4370e0fa0040f0081900c0501800], [0xe4410d0320f450044fa0540f0341901c0500400, 0x174410cc3211050058fa0480f02c1901c0500400, 0xe0410cc320e450040fa0440f030190180500400, 0x158410d0320bc50040fa0480f030190180500400, 0xe8370d0320bc0f044fa03814030190100500400, 0xe8370c4320b80f038fa0341402c190100500400, 0xe4370c4320b00f040fa0381402c190100500400, 0xe0370c0320f80f034fa0301402c1900c0500400, 0x1503c0c0320ac2d030fa0340a0401900c0500400, 0xd83c0c4320f42d034fa02c0a00c190100500400, 0xd83c0c4320f82d02cfa0300a024190080500400, 0xd43c0bc320a82d034fa02c0a020190080500400, 0xd4370bc3210028030fa0380a0081900c0500400, 0xd4370b8320a428034fa0380a008190040506000, 0xe0370b8320d82802cfa0480a004190100502000, 0xd4370bc320ac2802cfa0040a0081900c0501800], [0x120460c0320bc0a024fa01c0f020190580500400, 0x114460c0320b00a020fa0480f0181901c0500400, 0x11c460cc320b00a030fa0180f020190540500400, 0x110460cc3202c0a020fa0180f01c190480500400, 0x13c460c4320240a01cfa0200503019010be00400, 0x124460c4320200a024fa01c0501819010be00400, 0x308460cc3201c0a018fa0200502c19010be00400, 0x164460c0320180a020fa01c050341900cbe00400, 0x1145a0c4320240501cfa010140301900c2800400, 0x1105a020320ac0501cfa0101400c190482800400, 0x10c5a01c3202005018fa0101402c190082800400, 0x1085a0183201c05020fa00c14034190082800400, 0x164050bc320100a020fa00c0f0081904c1e00400, 0x2fc050c03200c0a024fa0380f008190041e05c00, 0x30405020320100a008fa0480f004190741e04400, 0x304050183200c0a008fa0040f02c190701e04000], [0x2842308864080280847d0606e05c1901c0500400, 0x1ac23084640ac2807c7d0e46e02c1901c0500400, 0x18c230946407c2809c7d0906e05c190180500400, 0x1e8230846407c280807d0886e044190180500400, 0x885a080640841e0987d0c023044190100500400, 0x845a088640981e07c7d08023038190100500400, 0x805a07c6409c1e0887d08423034190100500400, 0x7c5a084640801e0a87d0bc230341900c0500400, 0x1601e08064074280847d07c690301900c0500400, 0x1581e08464074280887d0b86900c190100500400, 0xd01e07c64074280987d08469024190080500400, 0xb81e07c64070280847d07469020190080500400, 0x741e08864070230987d07c5a0081900c0500400, 0x701e0886407c230907d0805a008190040502400, 0x7c1e06c64074230707d0805a004190100502000, 0x701e06c64098230947d0045a0081900c0501800], [0xb82806c190805505c7d0581404d4501c0500400, 0xac28070190e45505c7d04c1402d4501c0500400, 0xa8280681907c550747d04c1405d450180500400, 0x90280681907c5506c7d04814045450180500400, 0x9c23060190841e0707d04814045450100500400, 0x9823060190801e0687d05414039450100500400, 0x9c23068190841e0607d04c14035450100500400, 0x942305c190801e06c7d054140354500c0500400, 0x8828060190745005c7d048140314500c0500400, 0x902805c19074500687d0481400d450100500400, 0x842805819074500607d04414025450080500400, 0x802805c19070500587d04014021450080500400, 0x7c23058190704105c7d04c0f0094500c0500400, 0x7c2305c1909c410547d0400f009450040502400, 0x7423054190ac410607d1440f005450100502000, 0x742305419098410587d0040f0094500c0501800], [0x581404c640803c0447d0540f0352c01c0500400, 0x4c1405c640543c0587d0480f02d2c01c0500400, 0x54140706404c3c0407d0440f0312c0180500400, 0x4814060640583c0407d04c0f0312c0180500400, 0x741404c640480f0447d0385a0312c0100500400, 0x5c14048640540f0387d0345a02d2c0100500400, 0xd8140446404c0f0407d0385a02d2c0100500400, 0x5414048640700f0347d0305a02d2c00c0500400, 0x4c1404464048370307d0340a0412c00c0500400, 0x481404c64074370347d02c0a00d2c0100500400, 0x4414040640543702c7d0300a0252c0080500400, 0x401404864044370347d02c0a0212c0080500400, 0x4c0f04464070410307d0380a0092c00c0500400, 0x480f05464040410347d0380a0092c004051c400, 0xac0f040640d84102c7d0480a0052c0100502000, 0x800f044640484102c7d0040a0092c00c0501800], [0x540f0344b0bc0a0247d01c5f020961e40500400, 0x480f0384b0b00a0207d1145f0189601c0500400, 0x440f0384b0b00a0347d0185f020961780500400, 0x4c0f0304b02c0a0207d0185f01c961580500400, 0x38460304b0240a01c7d0200510c960107300400, 0x344602c4b0200a0247d01c05018960107300400, 0x384602c4b01c0a0187d02005108960107300400, 0x30460344b0180a0207d01c050fc9600c7300400, 0x345a0304b0240501c7d010910f89600c5500400, 0x2c5a0204b0ac0501c7d0109100c961585500400, 0x305a01c4b020050187d010910f4960085500400, 0x2c5a0184b01c050207d00c910e8960085500400, 0x38050844b010370207d00c8c008960d85000400, 0x38050c04b00c3706c7d22c8c00896004501c400, 0x48050204b010370087d23c8c004960e0501c000, 0x34050184b00c370087d0048c0d0960d45014400]]
private def basePreIdx : List (List ℕ) := [[0x81871851440c2081081040, 0x8187185144242081081040, 0x81871851440c2081081040, 0x81871851440c2081081040, 0xb1872851440c2081081040, 0xb1872851440c2081081040, 0xb1872851440c2081081040, 0xb1872851440c2081081040, 0x81871851440c2081081040, 0x81871851440c2081081040, 0x81871851440c2081081040, 0x81871851440c2081081040, 0x81872851440c2081081040, 0x81872851440c2081081040, 0x81872851440c2081081040, 0x81873051440c2081081040], [0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040, 0x618d1851440c2081081040], [0x818e3051440c2081081040, 0x818e2851440c2081081040, 0x818e2851440c2081081040, 0x818e2851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040, 0x818e2851440c2081081040, 0x818e2851440c2081081040, 0x818e2851440c2081081040, 0x818e2851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040, 0x818e1851440c2081081040], [0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f1851440c2081081040, 0x618f185144242081081040, 0x618f1851440c2081081040], [0xc285185152291090081040, 0xc285185152251090081040, 0xc285185152291090081040, 0xc285185152291090081040, 0xa2851931520c5090081040, 0xa2851931520c5090081040, 0xa2851931520c5090081040, 0xa2851931520c5090081040, 0xa285193152294090081040, 0xa285193152294090081040, 0xa285193152294090081040, 0xa285193152294090081040, 0xc2851851520d4090081040, 0xc2851851520d4090081040, 0xc2851851520d4090081040, 0xc2851851520d4090081040], [0xa2851851520c2081092040, 0xa2851851520c2081092040, 0xa2851851520c2081092040, 0xa2851851520c2081092040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa285185152282081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040], [0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040, 0xa2851851520d4081081040], [0x152851851520c2081081040, 0x152851851520c2081081040, 0x152851851520c2081081040, 0x152851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xa2851851520c2081081040, 0xc2851851520c2081081040, 0xc2851851520c2081081040, 0xc285185152242081081040, 0xc2851851520c2081081040], [0x6185185156191092081040, 0x61851851565d1092081040, 0x6185185156191092081040, 0x6185185156191092081040, 0x61851851560d3092081040, 0x61851851560d3092081040, 0x61851851560d3092081040, 0x61851851560d3092081040, 0x6185185156194092081040, 0x6185185156194092081040, 0x6185185156194092081040, 0x6185185156194092081040, 0x61851851560d4092081040, 0x61851851560d4092081040, 0x61851851560d4092081040, 0x61851851560d4092081040], [0xc185185156602092092040, 0xc1851851560c2092092040, 0xc1851851560c2092092040, 0xc185185156182092092040, 0xc1852851560c2092081480, 0xc1852851560c2092081040, 0xc1852851560c2092081040, 0xc1852851560c2092081040, 0xc1851851560c2092081040, 0xc1851851560c2092081040, 0xc1851851560c2092081040, 0xc1851851560c2092081040, 0x6185285156182092081040, 0x61851851560c2092081040, 0x61851851560c2092081040, 0x6185305156182092081040], [0x61851851560d4090452040, 0x61851851560d4090512040, 0x61851851560d4090512040, 0x61851851560d4090512040, 0x6185185156185090081480, 0x6185185156185090081040, 0x6185185156185090081040, 0x61851851560c5090081040, 0x61851851560c5090501040, 0x61851851560c5090501040, 0x61851851560c5090501040, 0x61851851560c5090501040, 0x61851851560d4090081040, 0x61851851560d4090081040, 0x6185185156194090081040, 0x6185185156614090081040], [0x61856051560c2081084040, 0x61851851560c2081084040, 0x61851851560c2081084040, 0x61852851560c2081084040, 0x61851851560c2081099040, 0x61851851560c2081099040, 0x61851851560c2081099040, 0x61851851560c2081099040, 0xc1851851560c2081099040, 0xc1851851560c2081099040, 0xc1851851560c2081099040, 0xc1851851560c2081099040, 0xc1851851560c2081081040, 0xc1851851560c2081081040, 0xc185185156242081081040, 0xc1851851560c2081081040], [0x1819d19c71b29a144081040, 0x1819d19c71b79a144081040, 0x1819d19c71b29a144081040, 0x1819d19c71b29a144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b285144081040, 0xa19d19c71b29c144081040, 0xa19d19c71b29c144081040, 0xa19d29c71b29c144081040, 0xa19d61c71b29c144081040], [0x619f29c71b185159450040, 0x629f19c71b185159150040, 0x629f19c71b185159510040, 0x619f19c71b185159510040, 0x619f19c71b1a0159081640, 0x619f19c71b1a0159081040, 0x619f19c71b1a0719081040, 0x619f19c71b2a0719081040, 0x619f19c71b1a0719501040, 0x619f19c71b1a0719501040, 0x619f19c71b1a0719501040, 0x619f19c71b1a0719501040, 0x619f19c71b29c719081040, 0x619f19c71b19c719081040, 0x619f19c71b61c719081040, 0x619f19c71b19c719081040], [0x61a129c71b19c719459040, 0x61a129c71b29c719719040, 0x61a119c71b19c719519040, 0x61a119c71b61c719519040, 0x61a119c71b1a0719099640, 0x61a119c71b1a0719099040, 0x61a119c71b1a0719099040, 0x61a119c71b1a0719099040, 0x61a119c71b2a0719519640, 0x61a119c71b1a0719719040, 0x61a119c71b1a0719719040, 0x61a119c71b1a0719519040, 0x61a129c71b1a0719081640, 0x61a119c71b1a0719081640, 0x61a119c71b1a0719081640, 0x61a129c71b1a0719081040], [0x181a319c71b61c719899040, 0x181a319c71b61c819719040, 0x181a319c71b29c819719040, 0x181a319c71b29c719719040, 0xa1a319c71b61c719719640, 0xa1a319c71b61c719719040, 0xa1a319c71b61c719719040, 0xa1a319c71b61c819719040, 0x241a319c71b2a0719719640, 0x241a319c71b620719719640, 0x241a319c71b620819719640, 0x241a319c71b620819719040, 0x181a319c71b625819719640, 0x181a319c71b625719719640, 0x181a329c71b925719719640, 0x181a319c71b625719999640]]
private def basePreDs : List (List ℕ) := [[0x0, 0x4, 0x14, 0x16, 0x64, 0x36, 0x6e, 0x6b, 0x7d, 0x17b, 0x18b, 0xac, 0x7099044e0d2be26, 0xb3, 0x217, 0x0], [0x3, 0x14, 0x13, 0x64, 0x35, 0x6e, 0x6b, 0x7d, 0x17a, 0x18b, 0xa9, 0x7099044e0d2be26, 0xb2, 0x217, 0x0, 0x2], [0x14, 0x15, 0x64, 0x34, 0x6e, 0x6a, 0x7d, 0x179, 0x18b, 0xab, 0x7099044e0d2be26, 0xb1, 0x217, 0x0, 0x1, 0x14], [0x12, 0x64, 0x33, 0x6e, 0x61, 0x7d, 0x178, 0x18b, 0xa8, 0x7099044e0d2be26, 0xb0, 0x217, 0x0, 0x13, 0xf, 0x9], [0x64, 0x31, 0x5f, 0x22, 0x7d, 0x176, 0x186, 0x108, 0x7099044e0d2be26, 0xae, 0x217, 0x0, 0x3, 0xf, 0x8, 0x64], [0x35, 0x5f, 0x21, 0x7d, 0x17a, 0x186, 0x107, 0x7099044e0d2be26, 0xb2, 0x217, 0x0, 0x2, 0xf, 0x7, 0x64, 0x34], [0x5f, 0x20, 0x7d, 0x179, 0x186, 0x108, 0x7099044e0d2be26, 0xb1, 0x217, 0x0, 0x1, 0xf, 0x6, 0x64, 0x33, 0x5f], [0x1f, 0x7d, 0x178, 0x186, 0x106, 0x7099044e0d2be26, 0xb0, 0x217, 0x0, 0xe, 0xa, 0x13, 0x64, 0x31, 0x69, 0x5d], [0x7d, 0x176, 0x181, 0xa9, 0x7099044e0d2be26, 0xae, 0x212, 0x0, 0x8, 0xa, 0x12, 0x64, 0x30, 0x69, 0x68, 0x7d], [0x175, 0x181, 0xa8, 0x7099044e0d2be26, 0xad, 0x212, 0x0, 0x7, 0xa, 0x11, 0x64, 0x2f, 0x69, 0x68, 0x7d, 0x174], [0x181, 0xa7, 0x7099044e0d2be26, 0xac, 0x212, 0x0, 0x1, 0xa, 0x10, 0x64, 0x33, 0x69, 0x5c, 0x7d, 0x178, 0x181], [0xa6, 0x7099044e0d2be26, 0xb0, 0x212, 0x0, 0x9, 0x5, 0x4, 0x64, 0x31, 0x5a, 0x1d, 0x7d, 0x176, 0x17c, 0x10d], [0x7099044e0d2be26, 0xae, 0x1e5, 0x0, 0xd, 0x5, 0x3, 0x64, 0x30, 0x5a, 0x1c, 0x7d, 0x175, 0x17c, 0x100, 0x7099044e0d2be26], [0xad, 0x1e5, 0x0, 0xc, 0x5, 0x6, 0x64, 0x2a, 0x5a, 0x1f, 0x7d, 0x174, 0x17c, 0xfe, 0x7099044e0d2be26, 0xa7], [0x1e5, 0x0, 0x6, 0x5, 0x3, 0x64, 0x29, 0x5a, 0x1c, 0x7d, 0x173, 0x17c, 0x17a, 0x7099044e0d2be26, 0xa6, 0x1e5], [0x0, 0x4, 0x5f, 0x2f, 0x4b, 0x27, 0x2d, 0x48, 0x7d, 0x171, 0x172, 0xac, 0xaf, 0xa4, 0xaa, 0x0], [0x3, 0x5f, 0x2c, 0x4b, 0x26, 0x2d, 0x2e, 0x7d, 0x17a, 0x172, 0xa9, 0xaf, 0xa3, 0xaa, 0x0, 0x2], [0x5f, 0x2e, 0x4b, 0x25, 0x2d, 0x2c, 0x7d, 0x179, 0x172, 0xab, 0xaf, 0xa2, 0xaa, 0x0, 0x1, 0x5f], [0x2b, 0x4b, 0x29, 0x2d, 0x44, 0x7d, 0x178, 0x172, 0xa8, 0xaf, 0xa6, 0xaa, 0x0, 0x4a, 0xf, 0x9], [0x4b, 0x2c, 0x28, 0x27, 0x7d, 0x171, 0x186, 0x9f, 0xaf, 0xa9, 0xa5, 0x0, 0x3, 0xf, 0x8, 0x4b], [0x2b, 0x28, 0x26, 0x7d, 0x170, 0x186, 0x9e, 0xaf, 0xa8, 0xa5, 0x0, 0x2, 0xf, 0x7, 0x4b, 0x25], [0x28, 0x27, 0x7d, 0x16f, 0x186, 0x9d, 0xaf, 0xa2, 0xa5, 0x0, 0x1, 0xf, 0x6, 0x4b, 0x24, 0x28], [0x25, 0x7d, 0x178, 0x186, 0x9c, 0xaf, 0xa1, 0xa5, 0x0, 0xe, 0xa, 0x2c, 0x4b, 0x27, 0x23, 0x26], [0x7d, 0x176, 0x181, 0xa9, 0xaf, 0xa4, 0xa0, 0x0, 0x8, 0xa, 0x2b, 0x4b, 0x21, 0x23, 0x24, 0x7d], [0x175, 0x181, 0xa8, 0xaf, 0x9e, 0xa0, 0x0, 0x7, 0xa, 0x2a, 0x4b, 0x20, 0x23, 0x25, 0x7d, 0x174], [0x181, 0xa7, 0xaf, 0x9d, 0xa0, 0x0, 0x1, 0xa, 0x29, 0x4b, 0x1f, 0x23, 0x20, 0x7d, 0x178, 0x181], [0xa6, 0xaf, 0x9c, 0xa0, 0x0, 0x9, 0x5, 0x4, 0x4b, 0x22, 0x1e, 0x5e, 0x7d, 0x176, 0x17c, 0x9a], [0xaf, 0x9f, 0x9b, 0x0, 0xd, 0x5, 0x3, 0x4b, 0x26, 0x1e, 0x1f, 0x7d, 0x175, 0x17c, 0x99, 0xaf], [0xa3, 0x9b, 0x0, 0xc, 0x5, 0x6, 0x4b, 0x25, 0x1e, 0x1d, 0x7d, 0x16f, 0x17c, 0x9c, 0xaf, 0xa2], [0x9b, 0x0, 0x6, 0x5, 0x3, 0x4b, 0x1f, 0x1e, 0x44, 0x7d, 0x16e, 0x17c, 0x99, 0xaf, 0x9c, 0x9b], [0x0, 0x4, 0x46, 0x48, 0x32, 0x1d, 0x5f, 0x16, 0x7d, 0x16c, 0x172, 0x174, 0x961136a4e1259db2be0d, 0x9a, 0x1d1, 0x0], [0x3, 0x46, 0x45, 0x32, 0x1c, 0x5f, 0x13, 0x7d, 0x16b, 0x172, 0xf6, 0x961136a4e1259db2be0d, 0x99, 0x1d1, 0x0, 0x2], [0x46, 0x47, 0x32, 0x1b, 0x5f, 0x15, 0x7d, 0x16a, 0x172, 0xf4, 0x961136a4e1259db2be0d, 0x98, 0x1d1, 0x0, 0x1, 0x46], [0x44, 0x32, 0x1a, 0x5f, 0x12, 0x7d, 0x16e, 0x172, 0x100, 0x961136a4e1259db2be0d, 0x97, 0x1d1, 0x0, 0x31, 0x28, 0x9], [0x32, 0x18, 0x5a, 0x3a, 0x7d, 0x171, 0x16d, 0x9f, 0x961136a4e1259db2be0d, 0x95, 0x208, 0x0, 0x3, 0x28, 0x8, 0x32], [0x1c, 0x5a, 0x3a, 0x7d, 0x170, 0x16d, 0x9e, 0x961136a4e1259db2be0d, 0x99, 0x208, 0x0, 0x2, 0x28, 0x7, 0x32, 0x1b], [0x5a, 0x39, 0x7d, 0x16a, 0x16d, 0x9d, 0x961136a4e1259db2be0d, 0x98, 0x208, 0x0, 0x1, 0x28, 0x6, 0x32, 0x1a, 0x5a], [0x15, 0x7d, 0x169, 0x16d, 0x9c, 0x961136a4e1259db2be0d, 0x97, 0x208, 0x0, 0x27, 0x23, 0x45, 0x32, 0x18, 0x55, 0x13], [0x7d, 0x16c, 0x168, 0xee, 0x961136a4e1259db2be0d, 0x95, 0x208, 0x0, 0x8, 0x23, 0x44, 0x32, 0x17, 0x55, 0x12, 0x7d], [0x16b, 0x168, 0xec, 0x961136a4e1259db2be0d, 0x94, 0x208, 0x0, 0x7, 0x23, 0x43, 0x32, 0x16, 0x55, 0x11, 0x7d, 0x174], [0x168, 0xed, 0x961136a4e1259db2be0d, 0x93, 0x208, 0x0, 0x1, 0x23, 0x42, 0x32, 0x1a, 0x55, 0x10, 0x7d, 0x178, 0x168], [0xec, 0x961136a4e1259db2be0d, 0x97, 0x208, 0x0, 0x22, 0x5, 0x4, 0x32, 0x18, 0x50, 0x13, 0x7d, 0x167, 0x17c, 0x9a], [0x961136a4e1259db2be0d, 0x95, 0x1cc, 0x0, 0x26, 0x5, 0x3, 0x32, 0x17, 0x50, 0x12, 0x7d, 0x16b, 0x17c, 0x99, 0x961136a4e1259db2be0d], [0x94, 0x1cc, 0x0, 0x25, 0x5, 0x6, 0x32, 0x16, 0x50, 0x38, 0x7d, 0x16a, 0x17c, 0x9c, 0x961136a4e1259db2be0d, 0x93], [0x1cc, 0x0, 0x6, 0x5, 0x3, 0x32, 0x15, 0x50, 0x35, 0x7d, 0x169, 0x17c, 0x99, 0x961136a4e1259db2be0d, 0x92, 0x1cc], [0x0, 0x4, 0x2d, 0x16, 0x19, 0x13, 0x14, 0x20, 0x7d, 0x167, 0x172, 0x93, 0x15e385db44e26259c2, 0x90, 0x91, 0x0], [0x3, 0x2d, 0x13, 0x19, 0x1d, 0x14, 0x15, 0x7d, 0x166, 0x172, 0x90, 0x15e385db44e26259c2, 0x9a, 0x91, 0x0, 0x2], [0x2d, 0x15, 0x19, 0x1a, 0x14, 0x13, 0x7d, 0x16a, 0x172, 0x92, 0x15e385db44e26259c2, 0x97, 0x91, 0x0, 0x1, 0x2d], [0x12, 0x19, 0x10, 0x14, 0x16, 0x7d, 0x16e, 0x172, 0x8f, 0x15e385db44e26259c2, 0x8d, 0x91, 0x0, 0x18, 0x41, 0x22], [0x19, 0x13, 0xf, 0xe, 0x7d, 0x171, 0x16d, 0x9f, 0x15e385db44e26259c2, 0x90, 0x8c, 0x0, 0x3, 0x41, 0x21, 0x19], [0x12, 0xf, 0xd, 0x7d, 0x170, 0x16d, 0x9e, 0x15e385db44e26259c2, 0x8f, 0x8c, 0x0, 0x2, 0x41, 0x20, 0x19, 0x11], [0xf, 0xe, 0x7d, 0x16a, 0x16d, 0x9d, 0x15e385db44e26259c2, 0x8e, 0x8c, 0x0, 0x1, 0x41, 0x1f, 0x19, 0x12, 0xf], [0xc, 0x7d, 0x169, 0x16d, 0x9c, 0x15e385db44e26259c2, 0x8f, 0x8c, 0x0, 0x18, 0x3c, 0x13, 0x19, 0xe, 0x1e, 0xd], [0x7d, 0x16c, 0x168, 0x90, 0x15e385db44e26259c2, 0x8b, 0x9b, 0x0, 0x17, 0x3c, 0x12, 0x19, 0xd, 0x1e, 0xb, 0x7d], [0x166, 0x168, 0x8f, 0x15e385db44e26259c2, 0x8a, 0x9b, 0x0, 0x16, 0x3c, 0x11, 0x19, 0x10, 0x1e, 0xc, 0x7d, 0x165], [0x168, 0x8e, 0x15e385db44e26259c2, 0x8d, 0x9b, 0x0, 0x1, 0x3c, 0x10, 0x19, 0xd, 0x1e, 0xb, 0x7d, 0x164, 0x168], [0x8d, 0x15e385db44e26259c2, 0x8a, 0x9b, 0x0, 0x18, 0x1e, 0x1d, 0x19, 0xc, 0xf, 0x1c, 0x7d, 0x167, 0x163, 0x9a], [0x15e385db44e26259c2, 0x89, 0x8c, 0x0, 0x17, 0x1e, 0x1c, 0x19, 0xd, 0xf, 0x10, 0x7d, 0x16b, 0x163, 0x99, 0x15e385db44e26259c2], [0x8a, 0x8c, 0x0, 0x11, 0x1e, 0x1f, 0x19, 0xb, 0xf, 0x12, 0x7d, 0x16a, 0x163, 0x9c, 0x15e385db44e26259c2, 0x88], [0x8c, 0x0, 0x10, 0x1e, 0x1c, 0x19, 0xb, 0xf, 0x12, 0x7d, 0x164, 0x163, 0x99, 0x15e385db44e26259c2, 0x88, 0x8c], [0x0, 0x4, 0x14, 0x16, 0x32, 0x36, 0x23, 0xe8, 0x177, 0x14e, 0x159, 0x93, 0x15e, 0xcc, 0x168, 0x0], [0x3, 0x14, 0x13, 0x32, 0x35, 0x23, 0x6b, 0x177, 0x14d, 0x159, 0x90, 0x15e, 0xcb, 0x168, 0x0, 0x2], [0x14, 0x15, 0x32, 0x34, 0x23, 0xe7, 0x177, 0x160, 0x159, 0x92, 0x15e, 0xca, 0x168, 0x0, 0x1, 0x14], [0x12, 0x32, 0x33, 0x23, 0xde, 0x177, 0x15f, 0x159, 0x8f, 0x15e, 0xc9, 0x168, 0x0, 0x13, 0xf, 0x9], [0x32, 0x31, 0x163, 0x22, 0x177, 0x158, 0x17c, 0x86, 0x15e, 0xc7, 0xe6, 0x0, 0x3, 0xf, 0x8, 0x32], [0x35, 0x163, 0x21, 0x177, 0x157, 0x17c, 0x85, 0x15e, 0xcb, 0xe6, 0x0, 0x2, 0xf, 0x7, 0x32, 0x34], [0x163, 0x20, 0x177, 0x156, 0x17c, 0x84, 0x15e, 0xca, 0xe6, 0x0, 0x1, 0xf, 0x6, 0x32, 0x33, 0x163], [0x1f, 0x177, 0x15f, 0x17c, 0x83, 0x15e, 0xc9, 0xe6, 0x0, 0xe, 0xa, 0x13, 0x32, 0x31, 0x23, 0xda], [0x177, 0x15d, 0x18b, 0x90, 0x15e, 0xc7, 0xdc, 0x0, 0x8, 0xa, 0x12, 0x32, 0x30, 0x23, 0xe5, 0x177], [0x14d, 0x18b, 0x8f, 0x15e, 0xc6, 0xdc, 0x0, 0x7, 0xa, 0x11, 0x32, 0x2f, 0x23, 0xe5, 0x177, 0x14c], [0x18b, 0x8e, 0x15e, 0xc5, 0xdc, 0x0, 0x1, 0xa, 0x10, 0x32, 0x33, 0x23, 0xd9, 0x177, 0x14b, 0x18b], [0x8d, 0x15e, 0xc9, 0xdc, 0x0, 0x9, 0x5, 0x4, 0x32, 0x31, 0x1e, 0x1d, 0x177, 0x15d, 0x14a, 0x81], [0x15e, 0xc7, 0x154, 0x0, 0xd, 0x5, 0x3, 0x32, 0x30, 0x1e, 0x1c, 0x177, 0x15c, 0x14a, 0x80, 0x15e], [0xc6, 0x154, 0x0, 0xc, 0x5, 0x6, 0x32, 0x2a, 0x1e, 0x1f, 0x177, 0x156, 0x14a, 0x83, 0x15e, 0xc5], [0x154, 0x0, 0x6, 0x5, 0x3, 0x32, 0x29, 0x1e, 0x1c, 0x177, 0x14b, 0x14a, 0x80, 0x15e, 0xc4, 0x154], [0x0, 0x4, 0x172, 0x2f, 0x4b, 0x27, 0x2d, 0x48, 0x177, 0x149, 0x159, 0x7a, 0x145, 0xc2, 0xc3, 0x0], [0x3, 0x172, 0x2c, 0x4b, 0x26, 0x2d, 0x2e, 0x177, 0x148, 0x159, 0x77, 0x145, 0xc9, 0xc3, 0x0, 0x2], [0x172, 0x2e, 0x4b, 0x25, 0x2d, 0x2c, 0x177, 0x147, 0x159, 0x79, 0x145, 0xcc, 0xc3, 0x0, 0x1, 0x172], [0x2b, 0x4b, 0x29, 0x2d, 0x44, 0x177, 0x146, 0x159, 0x76, 0x145, 0xbf, 0xc3, 0x0, 0x4a, 0xf, 0x9], [0x4b, 0x2c, 0x28, 0x27, 0x177, 0x144, 0x154, 0x86, 0x145, 0xc2, 0xbe, 0x0, 0x3, 0xf, 0x8, 0x4b], [0x2b, 0x28, 0x26, 0x177, 0x148, 0x154, 0x85, 0x145, 0xc1, 0xbe, 0x0, 0x2, 0xf, 0x7, 0x4b, 0x25], [0x28, 0x27, 0x177, 0x147, 0x154, 0x84, 0x145, 0xc0, 0xbe, 0x0, 0x1, 0xf, 0x6, 0x4b, 0x24, 0x28], [0x25, 0x177, 0x146, 0x154, 0x83, 0x145, 0xc0, 0xbe, 0x0, 0xe, 0xa, 0x2c, 0x4b, 0x27, 0x23, 0x26], [0x177, 0x144, 0x14f, 0x77, 0x145, 0xbd, 0xc3, 0x0, 0x8, 0xa, 0x2b, 0x4b, 0x21, 0x23, 0x24, 0x177], [0x143, 0x14f, 0x76, 0x145, 0xbc, 0xc3, 0x0, 0x7, 0xa, 0x2a, 0x4b, 0x20, 0x23, 0x25, 0x177, 0x142], [0x14f, 0x75, 0x145, 0xbd, 0xc3, 0x0, 0x1, 0xa, 0x29, 0x4b, 0x1f, 0x23, 0x20, 0x177, 0x146, 0x14f], [0x74, 0x145, 0xbb, 0xc3, 0x0, 0x9, 0x5, 0x4, 0x4b, 0x22, 0x1e, 0xdb, 0x177, 0x144, 0x14f, 0x81], [0x145, 0xbc, 0xb9, 0x0, 0xd, 0x5, 0x3, 0x4b, 0x26, 0x1e, 0x1f, 0x177, 0x143, 0x14f, 0x80, 0x145], [0xba, 0xb9, 0x0, 0xc, 0x5, 0x6, 0x4b, 0x25, 0x1e, 0x1d, 0x177, 0x142, 0x14f, 0x83, 0x145, 0xb8], [0xb9, 0x0, 0x6, 0x5, 0x3, 0x4b, 0x1f, 0x1e, 0x44, 0x177, 0x141, 0x14f, 0x80, 0x145, 0xba, 0xb9], [0x0, 0x4, 0x46, 0x48, 0x32, 0x1d, 0x14, 0x16, 0x177, 0x13f, 0x140, 0x7a, 0x15e, 0xb2, 0xbe, 0x0], [0x3, 0x46, 0x45, 0x32, 0x1c, 0x14, 0x13, 0x177, 0x14b, 0x140, 0x77, 0x15e, 0xb0, 0xbe, 0x0, 0x2], [0x46, 0x47, 0x32, 0x1b, 0x14, 0x15, 0x177, 0x162, 0x140, 0x79, 0x15e, 0xb3, 0xbe, 0x0, 0x1, 0x46], [0x44, 0x32, 0x1a, 0x14, 0x12, 0x177, 0x13c, 0x140, 0x76, 0x15e, 0xb1, 0xbe, 0x0, 0x31, 0x28, 0x9], [0x32, 0x18, 0x37, 0x3a, 0x177, 0x13f, 0x13b, 0x86, 0x15e, 0xb2, 0xb4, 0x0, 0x3, 0x28, 0x8, 0x32], [0x1c, 0x37, 0x3a, 0x177, 0x13e, 0x13b, 0x85, 0x15e, 0xb0, 0xb4, 0x0, 0x2, 0x28, 0x7, 0x32, 0x1b], [0x37, 0x39, 0x177, 0x13d, 0x13b, 0x84, 0x15e, 0xae, 0xb4, 0x0, 0x1, 0x28, 0x6, 0x32, 0x1a, 0x37], [0x15, 0x177, 0x13d, 0x13b, 0x83, 0x15e, 0xb1, 0xb4, 0x0, 0x27, 0x23, 0x45, 0x32, 0x18, 0x3c, 0x13], [0x177, 0x13a, 0x140, 0x77, 0x15e, 0xad, 0xb9, 0x0, 0x8, 0x23, 0x44, 0x32, 0x17, 0x3c, 0x12, 0x177], [0x139, 0x140, 0x76, 0x15e, 0xb0, 0xb9, 0x0, 0x7, 0x23, 0x43, 0x32, 0x16, 0x3c, 0x11, 0x177, 0x13a], [0x140, 0x75, 0x15e, 0xa4, 0xb9, 0x0, 0x1, 0x23, 0x42, 0x32, 0x1a, 0x3c, 0x10, 0x177, 0x138, 0x140], [0x74, 0x15e, 0xa2, 0xb9, 0x0, 0x22, 0x5, 0x4, 0x32, 0x18, 0x23, 0x13, 0x177, 0x139, 0x136, 0x81], [0x15e, 0xa3, 0xa0, 0x0, 0x26, 0x5, 0x3, 0x32, 0x17, 0x23, 0x12, 0x177, 0x137, 0x136, 0x80, 0x15e], [0xa1, 0xa0, 0x0, 0x25, 0x5, 0x6, 0x32, 0x16, 0x23, 0x38, 0x177, 0x135, 0x136, 0x83, 0x15e, 0x9f], [0xa0, 0x0, 0x6, 0x5, 0x3, 0x32, 0x15, 0x23, 0x35, 0x177, 0x137, 0x136, 0x80, 0x15e, 0xa2, 0xa0], [0x0, 0x4, 0x2d, 0x16, 0x19, 0x13, 0x14, 0x20, 0x177, 0x12f, 0x13b, 0x7a, 0x12c, 0x99, 0x1d6, 0x0], [0x3, 0x2d, 0x13, 0x19, 0x1d, 0x14, 0x15, 0x177, 0x12d, 0x13b, 0x77, 0x12c, 0x97, 0x1d6, 0x0, 0x2], [0x2d, 0x15, 0x19, 0x1a, 0x14, 0x13, 0x177, 0x130, 0x13b, 0x79, 0x12c, 0x9a, 0x1d6, 0x0, 0x1, 0x2d], [0x12, 0x19, 0x10, 0x14, 0x16, 0x177, 0x12e, 0x13b, 0x76, 0x12c, 0x98, 0x1d6, 0x0, 0x18, 0x41, 0x22], [0x19, 0x13, 0xf, 0xe, 0x177, 0x12f, 0x131, 0x6d, 0x12c, 0x99, 0x9b, 0x0, 0x3, 0x41, 0x21, 0x19], [0x12, 0xf, 0xd, 0x177, 0x12d, 0x131, 0x6c, 0x12c, 0x97, 0x9b, 0x0, 0x2, 0x41, 0x20, 0x19, 0x11], [0xf, 0xe, 0x177, 0x12b, 0x131, 0x6b, 0x12c, 0x95, 0x9b, 0x0, 0x1, 0x41, 0x1f, 0x19, 0x12, 0xf], [0xc, 0x177, 0x124, 0x131, 0x6a, 0x12c, 0x98, 0x9b, 0x0, 0x18, 0x3c, 0x13, 0x19, 0xe, 0x1e, 0xd], [0x177, 0x12a, 0x127, 0x77, 0x12c, 0x94, 0x91, 0x0, 0x17, 0x3c, 0x12, 0x19, 0xd, 0x1e, 0xb, 0x177], [0x123, 0x127, 0x76, 0x12c, 0x97, 0x91, 0x0, 0x16, 0x3c, 0x11, 0x19, 0x10, 0x1e, 0xc, 0x177, 0x126], [0x127, 0x75, 0x12c, 0x90, 0x91, 0x0, 0x1, 0x3c, 0x10, 0x19, 0xd, 0x1e, 0xb, 0x177, 0x129, 0x127], [0x74, 0x12c, 0x93, 0x91, 0x0, 0x18, 0x1e, 0x1d, 0x19, 0xc, 0xf, 0x1c, 0x177, 0x125, 0x131, 0x68], [0x12c, 0x8f, 0x154, 0x0, 0x17, 0x1e, 0x1c, 0x19, 0xd, 0xf, 0x10, 0x177, 0x128, 0x131, 0x67, 0x12c], [0x92, 0x154, 0x0, 0x11, 0x1e, 0x1f, 0x19, 0xb, 0xf, 0x12, 0x177, 0x126, 0x131, 0x6a, 0x12c, 0x90], [0x154, 0x0, 0x10, 0x1e, 0x1c, 0x19, 0xb, 0xf, 0x12, 0x177, 0x124, 0x131, 0x67, 0x12c, 0x8e, 0x154], [0x0, 0x4, 0x14, 0x16, 0x15e, 0x36, 0x23, 0x6b, 0x5ddf41f4fa, 0xfd, 0x109, 0x61, 0x145, 0x66, 0x6e, 0x0], [0x3, 0x14, 0x13, 0x15e, 0x35, 0x23, 0x6b, 0x5ddf41f4fa, 0xfb, 0x109, 0x5e, 0x145, 0x68, 0x6e, 0x0, 0x2], [0x14, 0x15, 0x15e, 0x34, 0x23, 0x6a, 0x5ddf41f4fa, 0xfe, 0x109, 0x60, 0x145, 0x65, 0x6e, 0x0, 0x1, 0x14], [0x12, 0x15e, 0x33, 0x23, 0x61, 0x5ddf41f4fa, 0xfc, 0x109, 0x5d, 0x145, 0x67, 0x6e, 0x0, 0x13, 0xf, 0x9], [0x15e, 0x31, 0x163, 0x22, 0x5ddf41f4fa, 0xfd, 0xff, 0x6d, 0x145, 0x66, 0x5f, 0x0, 0x3, 0xf, 0x8, 0x15e], [0x35, 0x163, 0x21, 0x5ddf41f4fa, 0xfb, 0xff, 0x6c, 0x145, 0x5e, 0x5f, 0x0, 0x2, 0xf, 0x7, 0x15e, 0x34], [0x163, 0x20, 0x5ddf41f4fa, 0xf9, 0xff, 0x6b, 0x145, 0x65, 0x5f, 0x0, 0x1, 0xf, 0x6, 0x15e, 0x33, 0x163], [0x1f, 0x5ddf41f4fa, 0xfc, 0xff, 0x6a, 0x145, 0x5d, 0x5f, 0x0, 0xe, 0xa, 0x13, 0x15e, 0x31, 0x23, 0x5d], [0x5ddf41f4fa, 0xf8, 0x10e, 0x5e, 0x145, 0x5c, 0x69, 0x0, 0x8, 0xa, 0x12, 0x15e, 0x30, 0x23, 0x68, 0x5ddf41f4fa], [0xfb, 0x10e, 0x5d, 0x145, 0x5e, 0x69, 0x0, 0x7, 0xa, 0x11, 0x15e, 0x2f, 0x23, 0x68, 0x5ddf41f4fa, 0xf9], [0x10e, 0x5c, 0x145, 0x5b, 0x69, 0x0, 0x1, 0xa, 0x10, 0x15e, 0x33, 0x23, 0x5c, 0x5ddf41f4fa, 0xf7, 0x10e], [0x5b, 0x145, 0x5d, 0x69, 0x0, 0x9, 0x5, 0x4, 0x15e, 0x31, 0x1e, 0x1d, 0x5ddf41f4fa, 0xf8, 0x104, 0x68], [0x145, 0x5c, 0x5a, 0x0, 0xd, 0x5, 0x3, 0x15e, 0x30, 0x1e, 0x1c, 0x5ddf41f4fa, 0xf6, 0x104, 0x67, 0x145], [0x63, 0x5a, 0x0, 0xc, 0x5, 0x6, 0x15e, 0x2a, 0x1e, 0x1f, 0x5ddf41f4fa, 0xf9, 0x104, 0x6a, 0x145, 0x5b], [0x5a, 0x0, 0x6, 0x5, 0x3, 0x15e, 0x29, 0x1e, 0x1c, 0x5ddf41f4fa, 0xf7, 0x104, 0x67, 0x145, 0x62, 0x5a], [0x0, 0x4, 0x159, 0x2f, 0x145, 0x27, 0x2d, 0xc5, 0x5ddf41f4fa, 0xfd, 0x109, 0x61, 0x113, 0x5c, 0x122, 0x0], [0x3, 0x159, 0x2c, 0x145, 0x26, 0x2d, 0x2e, 0x5ddf41f4fa, 0xfb, 0x109, 0x5e, 0x113, 0x59, 0x122, 0x0, 0x2], [0x159, 0x2e, 0x145, 0x25, 0x2d, 0x2c, 0x5ddf41f4fa, 0xfe, 0x109, 0x60, 0x113, 0x5b, 0x122, 0x0, 0x1, 0x159], [0x2b, 0x145, 0x29, 0x2d, 0x6a, 0x5ddf41f4fa, 0xfc, 0x109, 0x5d, 0x113, 0x58, 0x122, 0x0, 0x144, 0xf, 0x9], [0x145, 0x2c, 0x28, 0x27, 0x5ddf41f4fa, 0xfd, 0xff, 0x76, 0x113, 0x57, 0x122, 0x0, 0x3, 0xf, 0x8, 0x145], [0x2b, 0x28, 0x26, 0x5ddf41f4fa, 0xfb, 0xff, 0x8a, 0x113, 0x67, 0x122, 0x0, 0x2, 0xf, 0x7, 0x145, 0x25], [0x28, 0x27, 0x5ddf41f4fa, 0xf9, 0xff, 0x8b, 0x113, 0x56, 0x122, 0x0, 0x1, 0xf, 0x6, 0x145, 0x24, 0x28], [0x25, 0x5ddf41f4fa, 0xf2, 0xff, 0x79, 0x113, 0x65, 0x122, 0x0, 0xe, 0xa, 0x2c, 0x145, 0x27, 0x23, 0x26], [0x5ddf41f4fa, 0xf8, 0xf5, 0x5e, 0x113, 0x63, 0x11d, 0x0, 0x8, 0xa, 0x2b, 0x145, 0x21, 0x23, 0x24, 0x5ddf41f4fa], [0xf1, 0xf5, 0x5d, 0x113, 0x62, 0x11d, 0x0, 0x7, 0xa, 0x2a, 0x145, 0x20, 0x23, 0x25, 0x5ddf41f4fa, 0xf4], [0xf5, 0x5c, 0x113, 0x61, 0x11d, 0x0, 0x1, 0xa, 0x29, 0x145, 0x1f, 0x23, 0x20, 0x5ddf41f4fa, 0xf7, 0xf5], [0x5b, 0x113, 0x65, 0x11d, 0x0, 0x9, 0x5, 0x4, 0x145, 0x22, 0x1e, 0x5e, 0x5ddf41f4fa, 0xf3, 0x104, 0x77], [0x113, 0x63, 0x69, 0x0, 0xd, 0x5, 0x3, 0x145, 0x26, 0x1e, 0x1f, 0x5ddf41f4fa, 0xf6, 0x104, 0x6a, 0x113], [0x62, 0x69, 0x0, 0xc, 0x5, 0x6, 0x145, 0x25, 0x1e, 0x1d, 0x5ddf41f4fa, 0xf4, 0x104, 0x68, 0x113, 0x5c], [0x69, 0x0, 0x6, 0x5, 0x3, 0x145, 0x1f, 0x1e, 0x67, 0x5ddf41f4fa, 0xf2, 0x104, 0xf3, 0x113, 0x5b, 0x69], [0x0, 0x4, 0x140, 0x7, 0x19, 0x1d, 0x14, 0x16, 0x5ddf41f4fa, 0xee, 0xf0, 0x61, 0x12c, 0x59, 0x5f, 0x0], [0x3, 0x140, 0x15, 0x19, 0x1c, 0x14, 0x13, 0x5ddf41f4fa, 0xf1, 0xf0, 0x5e, 0x12c, 0x58, 0x5f, 0x0, 0x2], [0x140, 0x7, 0x19, 0x1b, 0x14, 0x15, 0x5ddf41f4fa, 0xef, 0xf0, 0x60, 0x12c, 0x57, 0x5f, 0x0, 0x1, 0x140], [0x6, 0x19, 0x1a, 0x14, 0x12, 0x5ddf41f4fa, 0xed, 0xf0, 0x5d, 0x12c, 0x5b, 0x5f, 0x0, 0x13f, 0x28, 0x9], [0x19, 0x18, 0x131, 0x59, 0x5ddf41f4fa, 0xee, 0xff, 0x54, 0x12c, 0x5e, 0x5a, 0x0, 0x3, 0x28, 0x8, 0x19], [0x1c, 0x131, 0x58, 0x5ddf41f4fa, 0xec, 0xff, 0x53, 0x12c, 0x5d, 0x5a, 0x0, 0x2, 0x28, 0x7, 0x19, 0x1b], [0x131, 0x59, 0x5ddf41f4fa, 0xf9, 0xff, 0x52, 0x12c, 0x57, 0x5a, 0x0, 0x1, 0x28, 0x6, 0x19, 0x1a, 0x131], [0x15, 0x5ddf41f4fa, 0xf2, 0xff, 0x51, 0x12c, 0x56, 0x5a, 0x0, 0x27, 0x23, 0x4, 0x19, 0x18, 0x136, 0x13], [0x5ddf41f4fa, 0xf8, 0xf5, 0x5e, 0x12c, 0x59, 0x55, 0x0, 0x8, 0x23, 0x24, 0x19, 0x17, 0x136, 0x12, 0x5ddf41f4fa], [0xf1, 0xf5, 0x5d, 0x12c, 0x53, 0x55, 0x0, 0x7, 0x23, 0x25, 0x19, 0x16, 0x136, 0x11, 0x5ddf41f4fa, 0xef], [0xf5, 0x5c, 0x12c, 0x52, 0x55, 0x0, 0x1, 0x23, 0x7, 0x19, 0x1a, 0x136, 0x10, 0x5ddf41f4fa, 0xed, 0xf5], [0x5b, 0x12c, 0x51, 0x55, 0x0, 0x22, 0x5, 0x4, 0x19, 0x18, 0x23, 0x13, 0x5ddf41f4fa, 0xee, 0xeb, 0x4f], [0x12c, 0x54, 0x50, 0x0, 0x26, 0x5, 0x3, 0x19, 0x17, 0x23, 0x12, 0x5ddf41f4fa, 0xec, 0xeb, 0x4e, 0x12c], [0x58, 0x50, 0x0, 0x25, 0x5, 0x6, 0x19, 0x16, 0x23, 0x4f, 0x5ddf41f4fa, 0xea, 0xeb, 0x51, 0x12c, 0x57], [0x50, 0x0, 0x6, 0x5, 0x3, 0x19, 0x15, 0x23, 0xb2, 0x5ddf41f4fa, 0xed, 0xeb, 0x4e, 0x12c, 0x51, 0x50], [0x0, 0x4, 0x5, 0x16, 0x19, 0x13, 0x14, 0x20, 0x5ddf41f4fa, 0xe9, 0xf0, 0xb6, 0x113, 0x4f, 0x5f, 0x0], [0x3, 0x5, 0x13, 0x19, 0x1d, 0x14, 0x15, 0x5ddf41f4fa, 0xe7, 0xf0, 0x60, 0x113, 0x4e, 0x5f, 0x0, 0x2], [0x5, 0x15, 0x19, 0x1a, 0x14, 0x13, 0x5ddf41f4fa, 0xef, 0xf0, 0x5e, 0x113, 0x4d, 0x5f, 0x0, 0x1, 0x5], [0x12, 0x19, 0x10, 0x14, 0x16, 0x5ddf41f4fa, 0xe8, 0xf0, 0x6a, 0x113, 0x4c, 0x5f, 0x0, 0x18, 0x13b, 0x22], [0x19, 0x13, 0xf, 0xe, 0x5ddf41f4fa, 0xee, 0xe6, 0x54, 0x113, 0x4a, 0x5a, 0x0, 0x3, 0x13b, 0x21, 0x19], [0x12, 0xf, 0xd, 0x5ddf41f4fa, 0xe7, 0xe6, 0x53, 0x113, 0x4e, 0x5a, 0x0, 0x2, 0x13b, 0x20, 0x19, 0x11], [0xf, 0xe, 0x5ddf41f4fa, 0xea, 0xe6, 0x52, 0x113, 0x4d, 0x5a, 0x0, 0x1, 0x13b, 0x1f, 0x19, 0x12, 0xf], [0xc, 0x5ddf41f4fa, 0xf2, 0xe6, 0x51, 0x113, 0x4c, 0x5a, 0x0, 0x18, 0x136, 0x13, 0x19, 0xe, 0x1e, 0xd], [0x5ddf41f4fa, 0xe9, 0xf5, 0x58, 0x113, 0x4a, 0x118, 0x0, 0x17, 0x136, 0x12, 0x19, 0xd, 0x1e, 0xb, 0x5ddf41f4fa], [0xf1, 0xf5, 0x56, 0x113, 0x49, 0x118, 0x0, 0x16, 0x136, 0x11, 0x19, 0x10, 0x1e, 0xc, 0x5ddf41f4fa, 0xef], [0xf5, 0x57, 0x113, 0x48, 0x118, 0x0, 0x1, 0x136, 0x10, 0x19, 0xd, 0x1e, 0xb, 0x5ddf41f4fa, 0xed, 0xf5], [0x52, 0x113, 0x4c, 0x118, 0x0, 0x18, 0x1e, 0x1d, 0x19, 0xc, 0xf, 0x1c, 0x5ddf41f4fa, 0xee, 0xeb, 0x4f], [0x113, 0x4a, 0x109, 0x0, 0x17, 0x1e, 0x1c, 0x19, 0xd, 0xf, 0x10, 0x5ddf41f4fa, 0xec, 0xeb, 0x4e, 0x113], [0x49, 0x109, 0x0, 0x11, 0x1e, 0x1f, 0x19, 0xb, 0xf, 0x12, 0x5ddf41f4fa, 0xea, 0xeb, 0x4f, 0x113, 0x48], [0x109, 0x0, 0x10, 0x1e, 0x1c, 0x19, 0xb, 0xf, 0x12, 0x5ddf41f4fa, 0xed, 0xeb, 0x4e, 0x113, 0x47, 0x109], [0x0, 0x4, 0x14, 0x16, 0x19, 0xe4, 0x24471d4a8adae4c65d58ce685d9a476623ac6e, 0x6b, 0x7d0fa5dc7d, 0xfe, 0x10e, 0x48, 0x44d905789612ddb2bc64, 0x4f, 0xa0, 0x0], [0x3, 0x14, 0x13, 0x19, 0xe2, 0x24471d4a8adae4c65d58ce685d9a476623ac6e, 0xe8, 0x7d0fa5dc7d, 0xfd, 0x10e, 0x45, 0x44d905789612ddb2bc64, 0x4e, 0xa0, 0x0, 0x2], [0x14, 0x15, 0x19, 0xe5, 0x24471d4a8adae4c65d58ce685d9a476623ac6e, 0x6a, 0x7d0fa5dc7d, 0xfc, 0x10e, 0x45, 0x44d905789612ddb2bc64, 0x4d, 0xa0, 0x0, 0x1, 0x14], [0x12, 0x19, 0xe3, 0x24471d4a8adae4c65d58ce685d9a476623ac6e, 0x61, 0x7d0fa5dc7d, 0xfb, 0x10e, 0x44, 0x44d905789612ddb2bc64, 0x4c, 0xa0, 0x0, 0x13, 0xf, 0x9], [0x19, 0xe4, 0xe6, 0x61, 0x7d0fa5dc7d, 0xf9, 0x109, 0x40, 0x44d905789612ddb2bc64, 0x4a, 0x69, 0x0, 0x3, 0xf, 0x8, 0x19], [0xe2, 0xe6, 0x60, 0x7d0fa5dc7d, 0xfd, 0x109, 0x3f, 0x44d905789612ddb2bc64, 0x4e, 0x69, 0x0, 0x2, 0xf, 0x7, 0x19, 0xe0], [0xe6, 0x5e, 0x7d0fa5dc7d, 0xfc, 0x109, 0x40, 0x44d905789612ddb2bc64, 0x4d, 0x69, 0x0, 0x1, 0xf, 0x6, 0x19, 0xd9, 0xe6], [0x6b, 0x7d0fa5dc7d, 0xfb, 0x109, 0x3e, 0x44d905789612ddb2bc64, 0x4c, 0x69, 0x0, 0xe, 0xa, 0x13, 0x19, 0xdf, 0xdc, 0x5d], [0x7d0fa5dc7d, 0xf9, 0x104, 0x3f, 0x44d905789612ddb2bc64, 0x4a, 0x5f, 0x0, 0x8, 0xa, 0x12, 0x19, 0xd8, 0xdc, 0x68, 0x7d0fa5dc7d], [0xf8, 0x104, 0x3d, 0x44d905789612ddb2bc64, 0x49, 0x5f, 0x0, 0x7, 0xa, 0x11, 0x19, 0xdb, 0xdc, 0x68, 0x7d0fa5dc7d, 0xf7], [0x104, 0x3e, 0x44d905789612ddb2bc64, 0x48, 0x5f, 0x0, 0x1, 0xa, 0x10, 0x19, 0xde, 0xdc, 0x5c, 0x7d0fa5dc7d, 0xfb, 0x104], [0x3d, 0x44d905789612ddb2bc64, 0x4c, 0x5f, 0x0, 0x9, 0x5, 0x4, 0x19, 0xda, 0x118, 0x67, 0x7d0fa5dc7d, 0xf9, 0xff, 0x45], [0x44d905789612ddb2bc64, 0x4a, 0x6e, 0x0, 0xd, 0x5, 0x3, 0x19, 0xdd, 0x118, 0x5b, 0x7d0fa5dc7d, 0xf8, 0xff, 0x44, 0x44d905789612ddb2bc64], [0x49, 0x6e, 0x0, 0xc, 0x5, 0x6, 0x19, 0xdb, 0x118, 0x68, 0x7d0fa5dc7d, 0xf7, 0xff, 0x4f, 0x44d905789612ddb2bc64, 0x48], [0x6e, 0x0, 0x6, 0x5, 0x3, 0x19, 0xd9, 0x118, 0x5d, 0x7d0fa5dc7d, 0xf6, 0xff, 0x8f, 0x44d905789612ddb2bc64, 0x47, 0x6e], [0x0, 0x4, 0xa, 0x7, 0x145, 0xd5, 0xd7, 0x48, 0x7d0fa5dc7d, 0xf4, 0xf5, 0x6b, 0x19, 0x45, 0x46, 0x0], [0x3, 0xa, 0xdd, 0x145, 0xd8, 0xd7, 0x45, 0x7d0fa5dc7d, 0xfd, 0xf5, 0x47, 0x19, 0x4c, 0x46, 0x0, 0x2], [0xa, 0x7, 0x145, 0xd6, 0xd7, 0x47, 0x7d0fa5dc7d, 0xfc, 0xf5, 0x39, 0x19, 0x4f, 0x46, 0x0, 0x1, 0xa], [0x6, 0x145, 0xd4, 0xd7, 0x44, 0x7d0fa5dc7d, 0xfb, 0xf5, 0x38, 0x19, 0x42, 0x46, 0x0, 0x144, 0xf, 0x9], [0x145, 0xd5, 0x13b, 0x48, 0x7d0fa5dc7d, 0xf4, 0x109, 0x3b, 0x19, 0x45, 0x41, 0x0, 0x3, 0xf, 0x8, 0x145], [0xd3, 0x13b, 0x47, 0x7d0fa5dc7d, 0xf3, 0x109, 0x3a, 0x19, 0x44, 0x41, 0x0, 0x2, 0xf, 0x7, 0x145, 0x115], [0x13b, 0x45, 0x7d0fa5dc7d, 0xf2, 0x109, 0x39, 0x19, 0x43, 0x41, 0x0, 0x1, 0xf, 0x6, 0x145, 0x114, 0x13b], [0x60, 0x7d0fa5dc7d, 0xfb, 0x109, 0x38, 0x19, 0x43, 0x41, 0x0, 0xe, 0xa, 0x4, 0x145, 0x112, 0x140, 0x44], [0x7d0fa5dc7d, 0xf9, 0x104, 0x36, 0x19, 0x40, 0x46, 0x0, 0x8, 0xa, 0xb, 0x145, 0xe9, 0x140, 0x44, 0x7d0fa5dc7d], [0xf8, 0x104, 0x3d, 0x19, 0x3f, 0x46, 0x0, 0x7, 0xa, 0xc, 0x145, 0xe8, 0x140, 0x43, 0x7d0fa5dc7d, 0xf7], [0x104, 0x3e, 0x19, 0x40, 0x46, 0x0, 0x1, 0xa, 0x7, 0x145, 0xe7, 0x140, 0x42, 0x7d0fa5dc7d, 0xfb, 0x104], [0x39, 0x19, 0x3e, 0x46, 0x0, 0x9, 0x5, 0x4, 0x145, 0x112, 0xe6, 0x5e, 0x7d0fa5dc7d, 0xf9, 0xff, 0x36], [0x19, 0x3f, 0x3c, 0x0, 0xd, 0x5, 0x3, 0x145, 0x111, 0xe6, 0x42, 0x7d0fa5dc7d, 0xf8, 0xff, 0x35, 0x19], [0x3b, 0x3c, 0x0, 0xc, 0x5, 0x6, 0x145, 0x110, 0xe6, 0x6a, 0x7d0fa5dc7d, 0xf2, 0xff, 0x36, 0x19, 0x3b], [0x3c, 0x0, 0x6, 0x5, 0x3, 0x145, 0xe7, 0xe6, 0x44, 0x7d0fa5dc7d, 0xf1, 0xff, 0x35, 0x19, 0x3a, 0x3c], [0x0, 0x4, 0x140, 0x7, 0x12c, 0xe5, 0x10e, 0x39, 0x7d0fa5dc7d, 0xef, 0xf5, 0x52, 0x708af19096, 0x34, 0x41, 0x0], [0x3, 0x140, 0xf6, 0x12c, 0xe4, 0x10e, 0x60, 0x7d0fa5dc7d, 0xee, 0xf5, 0x47, 0x708af19096, 0x33, 0x41, 0x0, 0x2], [0x140, 0x7, 0x12c, 0xe3, 0x10e, 0x38, 0x7d0fa5dc7d, 0xed, 0xf5, 0x39, 0x708af19096, 0x33, 0x41, 0x0, 0x1, 0x140], [0x6, 0x12c, 0xe2, 0x10e, 0x8f, 0x7d0fa5dc7d, 0xf1, 0xf5, 0x38, 0x708af19096, 0x34, 0x41, 0x0, 0x12b, 0x122, 0x9], [0x12c, 0xe0, 0x131, 0x3a, 0x7d0fa5dc7d, 0xf4, 0xf0, 0x40, 0x708af19096, 0x34, 0x37, 0x0, 0x3, 0x122, 0x8, 0x12c], [0xe4, 0x131, 0x3a, 0x7d0fa5dc7d, 0xf3, 0xf0, 0x3f, 0x708af19096, 0x31, 0x37, 0x0, 0x2, 0x122, 0x7, 0x12c, 0xe3], [0x131, 0x39, 0x7d0fa5dc7d, 0xed, 0xf0, 0x40, 0x708af19096, 0x31, 0x37, 0x0, 0x1, 0x122, 0x6, 0x12c, 0xe2, 0x131], [0x38, 0x7d0fa5dc7d, 0xec, 0xf0, 0x3e, 0x708af19096, 0x30, 0x37, 0x0, 0x121, 0x11d, 0x4, 0x12c, 0xe0, 0x136, 0x58], [0x7d0fa5dc7d, 0xef, 0xeb, 0x36, 0x708af19096, 0x30, 0x3c, 0x0, 0x8, 0x11d, 0xec, 0x12c, 0xdf, 0x136, 0x36, 0x7d0fa5dc7d], [0xee, 0xeb, 0x3d, 0x708af19096, 0x31, 0x3c, 0x0, 0x7, 0x11d, 0xed, 0x12c, 0xde, 0x136, 0x36, 0x7d0fa5dc7d, 0xf7], [0xeb, 0x3e, 0x708af19096, 0x31, 0x3c, 0x0, 0x1, 0x11d, 0x7, 0x12c, 0xe2, 0x136, 0x35, 0x7d0fa5dc7d, 0xfb, 0xeb], [0x39, 0x708af19096, 0x2f, 0x3c, 0x0, 0x11c, 0x5, 0x4, 0x12c, 0xe0, 0x11d, 0x35, 0x7d0fa5dc7d, 0xea, 0xff, 0x45], [0x708af19096, 0x2f, 0x37, 0x0, 0x120, 0x5, 0x3, 0x12c, 0xdf, 0x11d, 0x35, 0x7d0fa5dc7d, 0xee, 0xff, 0x38, 0x708af19096], [0x2e, 0x37, 0x0, 0x11f, 0x5, 0x6, 0x12c, 0xde, 0x11d, 0x38, 0x7d0fa5dc7d, 0xed, 0xff, 0x36, 0x708af19096, 0x2e], [0x37, 0x0, 0x6, 0x5, 0x3, 0x12c, 0xdd, 0x11d, 0x35, 0x7d0fa5dc7d, 0xec, 0xff, 0x44, 0x708af19096, 0x2f, 0x37], [0x0, 0x4, 0x127, 0x8d9eb6e53c360bf8c5e65a53734cba889f069528310798b5b05953333e0a699744407a, 0x113, 0xdb, 0xdc, 0x61, 0x7d0fa5dc7d, 0xea, 0xf5, 0x2f, 0x384af514647084b, 0x34, 0x8c, 0x0], [0x3, 0x127, 0xdd, 0x113, 0x114, 0xdc, 0x5e, 0x7d0fa5dc7d, 0xe9, 0xf5, 0x2c, 0x384af514647084b, 0x35, 0x8c, 0x0, 0x2], [0x127, 0xdb, 0x113, 0x117, 0xdc, 0x52, 0x7d0fa5dc7d, 0xed, 0xf5, 0x2c, 0x384af514647084b, 0x33, 0x8c, 0x0, 0x1, 0x127], [0xe7, 0x113, 0xd8, 0xdc, 0x51, 0x7d0fa5dc7d, 0xf1, 0xf5, 0x2b, 0x384af514647084b, 0x33, 0x8c, 0x0, 0x112, 0x13b, 0xd6], [0x113, 0xdb, 0xd7, 0x8b, 0x7d0fa5dc7d, 0xf4, 0xf0, 0x2b, 0x384af514647084b, 0x31, 0x50, 0x0, 0x3, 0x13b, 0xd5, 0x113], [0xda, 0xd7, 0x8a, 0x7d0fa5dc7d, 0xf3, 0xf0, 0x2e, 0x384af514647084b, 0x31, 0x50, 0x0, 0x2, 0x13b, 0xd6, 0x113, 0xd9], [0xd7, 0x8b, 0x7d0fa5dc7d, 0xed, 0xf0, 0x2c, 0x384af514647084b, 0x33, 0x50, 0x0, 0x1, 0x13b, 0xd4, 0x113, 0x115, 0xd7], [0x89, 0x7d0fa5dc7d, 0xec, 0xf0, 0x2e, 0x384af514647084b, 0x30, 0x50, 0x0, 0x112, 0x136, 0xd5, 0x113, 0xd6, 0x10e, 0x4f], [0x7d0fa5dc7d, 0xef, 0xeb, 0x2b, 0x384af514647084b, 0x31, 0x5a, 0x0, 0x111, 0x136, 0xd3, 0x113, 0xd5, 0x10e, 0x5d, 0x7d0fa5dc7d], [0xe9, 0xeb, 0x2b, 0x384af514647084b, 0x30, 0x5a, 0x0, 0x110, 0x136, 0xd4, 0x113, 0x10d, 0x10e, 0x5c, 0x7d0fa5dc7d, 0xe8], [0xeb, 0x2a, 0x384af514647084b, 0x2f, 0x5a, 0x0, 0x1, 0x136, 0xcf, 0x113, 0x110, 0x10e, 0x5b, 0x7d0fa5dc7d, 0xe7, 0xeb], [0x29, 0x384af514647084b, 0x30, 0x5a, 0x0, 0x112, 0x118, 0xdb, 0x113, 0x10c, 0x85d9a474a08d53b2fa0862d0e2464e744d780d864248c, 0x99, 0x7d0fa5dc7d, 0xea, 0xe6, 0x2c], [0x384af514647084b, 0x2f, 0x5a, 0x0, 0x111, 0x118, 0xce, 0x113, 0xd5, 0x85d9a474a08d53b2fa0862d0e2464e744d780d864248c, 0x8d, 0x7d0fa5dc7d, 0xee, 0xe6, 0x29, 0x384af514647084b], [0x30, 0x5a, 0x0, 0x10b, 0x118, 0xcc, 0x113, 0xd4, 0x85d9a474a08d53b2fa0862d0e2464e744d780d864248c, 0x8f, 0x7d0fa5dc7d, 0xed, 0xe6, 0x36, 0x384af514647084b, 0x2e], [0x5a, 0x0, 0x10a, 0x118, 0x21478997468cf2761a7a19d5ad2028e1177d9445ccc2cc4f87da25c12536a1064d61458cb19c35, 0x113, 0xd3, 0x85d9a474a08d53b2fa0862d0e2464e744d780d864248c, 0x8f, 0x7d0fa5dc7d, 0xe7, 0xe6, 0x2b, 0x384af514647084b, 0x2e, 0x5a]]
private def nodes : List (List ℕ) := [[0], [120], [360], [840], [960], [627], [841], [393, 721, 1113, 1206, 1467, 1472], [873], [1560], [846], [1593], [867], [1441], [393, 601, 633, 721, 726, 1112, 1206, 1553], [393, 601, 813, 1106, 1113, 1206, 1467], [240], [720], [152], [632], [600], [933], [147, 246, 593, 1052], [1561], [866], [212], [366, 387, 479, 807, 813, 839, 1107, 1172, 1199, 1292, 1293, 1319, 1532, 1553, 1559], [146, 333, 567, 1078], [687], [366, 386, 713, 721, 1106, 1172, 1293, 1527], [1587], [1440], [692], [386, 626, 1106, 1553], [386, 452, 453, 473, 479, 807, 812, 813, 833, 839, 1106, 1166, 1172, 1193, 1198, 1199, 1286, 1287, 1292, 1293, 1318, 1319, 1526, 1527, 1532, 1553, 1558, 1559], [366, 833, 1106, 1292, 1526, 1527], [1586], [386, 452, 453, 479, 807, 833, 839, 1106, 1172, 1193, 1199, 1286, 1292, 1319, 1526, 1532, 1553, 1559], [366, 386, 447, 452, 453, 473, 479, 807, 812, 813, 833, 839, 1106, 1166, 1167, 1172, 1193, 1198, 1199, 1286, 1292, 1293, 1313, 1318, 1319, 1526, 1527, 1532, 1553, 1558, 1559], [366, 386, 447, 452, 453, 473, 479, 807, 812, 813, 833, 839, 1106, 1166, 1167, 1172, 1193, 1198, 1199, 1286, 1287, 1292, 1293, 1313, 1318, 1319, 1526, 1527, 1532, 1553, 1558, 1559]]
private def nextNode : List (List ℕ) := [[0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3, 3], [4, 4, 4, 4], [20, 20, 5, 32], [3, 3, 3, 24], [2, 17, 17, 26], [3, 10, 6, 10], [9, 9, 9, 9], [3, 3, 3, 24], [9, 9, 23, 30], [3, 3, 24, 6], [31, 31, 31, 31], [2, 20, 20, 5], [2, 20, 20, 28], [16, 16, 16, 16], [17, 17, 17, 17], [1, 1, 18, 25], [20, 20, 19, 32], [20, 20, 20, 20], [3, 10, 6, 10], [1, 1, 16, 25], [9, 9, 9, 9], [3, 3, 3, 24], [1, 1, 25, 25], [2, 2, 2, 34], [1, 1, 1, 25], [20, 20, 28, 32], [2, 2, 2, 28], [9, 9, 9, 36], [31, 31, 31, 31], [20, 20, 32, 32], [2, 2, 2, 32], [2, 2, 2, 39], [2, 2, 2, 37], [9, 9, 9, 36], [2, 2, 2, 38], [2, 2, 2, 39], [2, 2, 2, 39]]
private def baseP1 : List ℕ := [0x100, 0x100, 0x100, 0x100]
private def baseP2 : List ℕ := [0x7050100, 0x7050100, 0x6050100, 0x6050100, 0x4050100, 0x4050100, 0x4050100, 0x3050100, 0x3050100, 0x4050100, 0x2050100, 0x2050100, 0x3050100, 0x1050d00, 0x4050c00, 0x3050600]
private def baseP3 : List (List ℕ) := [[0x1823171907050100, 0x39230b1907050100, 0x2423171906050100, 0x2223111906050100, 0x2223111904050100, 0x20230e1904050100, 0x20230d1904050100, 0x1f230d1903050100, 0x1f1e0c1903050100, 0x2e1e031904050100, 0x211e091902050100, 0x1d1e081902050100, 0x1d1e021903050100, 0x1c1e021901050900, 0x1f1e011904050800, 0x11e021903050600], [0x1614131907050100, 0x13140b1907050100, 0x1314171906050100, 0x1214111906050100, 0x1214111904050100, 0x15140e1904050100, 0x13140d1904050100, 0x15140d1903050100, 0x12140c1903050100, 0x1214031904050100, 0x1114091902050100, 0x1014081902050100, 0x130f021903050100, 0x100f021901050900, 0x1d0f011904050800, 0x10f021903050600], [0x150f0d1907050100, 0x120f0b1907050100, 0x110f0c1906050100, 0x120f0c1906050100, 0xe140c1904050100, 0xd140b1904050100, 0xe140b1904050100, 0xc140b1903050100, 0xd0a101903050100, 0xb0a031904050100, 0xc0a091902050100, 0xb0a081902050100, 0xe0a021903050100, 0xe0a021901051800, 0x120a011904050800, 0x10a021903050600], [0x70f081916050100, 0x120f061907050100, 0x60f081915050100, 0x60f071912050100, 0x8050c1904410100, 0x705061904410100, 0x8050b1904410100, 0x7050d1903410100, 0x4140c19033c0100, 0x4140319123c0100, 0x4140b19023c0100, 0x3140d19023c0100, 0x30f0219131e0100, 0xe0f0219011e1700, 0x120f01191d1e1100, 0x10f0b191c1e1000]]

private def get16 (t : List (List ℕ)) (i : ℕ) : ℕ :=
  (t.getD (i / 16) []).getD (i % 16) 0

private def g625 (x : ℕ) : ℕ :=
  if x % 5 == 4 then 1
  else if (x / 5) % 5 == 4 then 2
  else if (x / 25) % 5 == 4 then 4
  else if (x / 125) % 5 == 4 then 8
  else 0

private def encodeSt (m c1 c2 c3 c4 : ℕ) : ℕ :=
  (((m * 2 + c1) * 3 + c2) * 4 + c3) * 5 + c4

private def decodeM (code : ℕ) : ℕ := code / 120
private def decodeC1 (code : ℕ) : ℕ := (code / 60) % 2
private def decodeC2 (code : ℕ) : ℕ := (code / 20) % 3
private def decodeC3 (code : ℕ) : ℕ := (code / 5) % 4
private def decodeC4 (code : ℕ) : ℕ := code % 5

private lemma encodeSt_lt {m c1 c2 c3 c4 : ℕ} (hm : m < 16) (h1 : c1 < 2) (h2 : c2 < 3)
    (h3 : c3 < 4) (h4 : c4 < 5) : encodeSt m c1 c2 c3 c4 < 1920 := by
  unfold encodeSt; omega

private lemma decode_encodeSt {m c1 c2 c3 c4 : ℕ} (h1 : c1 < 2) (h2 : c2 < 3)
    (h3 : c3 < 4) (h4 : c4 < 5) :
    decodeM (encodeSt m c1 c2 c3 c4) = m ∧
    decodeC1 (encodeSt m c1 c2 c3 c4) = c1 ∧
    decodeC2 (encodeSt m c1 c2 c3 c4) = c2 ∧
    decodeC3 (encodeSt m c1 c2 c3 c4) = c3 ∧
    decodeC4 (encodeSt m c1 c2 c3 c4) = c4 := by
  unfold encodeSt decodeM decodeC1 decodeC2 decodeC3 decodeC4
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma encodeSt_decode {code : ℕ} :
    encodeSt (decodeM code) (decodeC1 code) (decodeC2 code) (decodeC3 code) (decodeC4 code) = code := by
  unfold encodeSt decodeM decodeC1 decodeC2 decodeC3 decodeC4
  omega

private def fromBase4 (idx p : ℕ) : ℕ :=
  match p with
  | 0 => 0
  | p + 1 => (idx % 4) + 5 * fromBase4 (idx / 4) p

private lemma fromBase4_lt (idx p : ℕ) :
    fromBase4 idx p < 5 ^ p ∧ has4 (fromBase4 idx p) = false := by
  induction p generalizing idx with
  | zero => simp [fromBase4, has4]
  | succ p ih =>
    rcases ih (idx / 4) with ⟨hlt, hno4⟩
    have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
    dsimp only [fromBase4]
    refine ⟨by omega, ?_⟩
    by_cases hz : idx % 4 + 5 * fromBase4 (idx / 4) p = 0
    · simp [hz, has4]
    · rw [has4_step (Nat.pos_of_ne_zero hz)]
      have hm : (idx % 4 + 5 * fromBase4 (idx / 4) p) % 5 = idx % 4 := by omega
      have hd : (idx % 4 + 5 * fromBase4 (idx / 4) p) / 5 = fromBase4 (idx / 4) p := by omega
      rw [hm, hd, hno4, show (idx % 4 == 4) = false from beq_false_of_ne (by omega)]
      rfl

private lemma exists_fromBase4 (p r : ℕ) (hr : r < 5 ^ p) (hno4 : has4 r = false) :
    ∃ idx < 4 ^ p, fromBase4 idx p = r := by
  induction p generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    exact ⟨0, by omega, rfl⟩
  | succ p ih =>
    have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
    have hr5 : r % 5 < 4 := by
      by_contra hge
      have h4 : r % 5 = 4 := by omega
      have hr_pos : 0 < r := by omega
      rw [has4_step hr_pos, h4] at hno4
      simp at hno4
    have hdiv_no4 : has4 (r / 5) = false := by
      by_cases hr0 : r = 0
      · subst hr0; simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hr0), Bool.or_eq_false_iff] at hno4
        exact hno4.2
    rcases ih (r / 5) (by omega) hdiv_no4 with ⟨idx', hidx', heq⟩
    refine ⟨idx' * 4 + r % 5, by rw [show 4 ^ (p + 1) = 4 ^ p * 4 by ring]; omega, ?_⟩
    dsimp only [fromBase4]
    rw [show (idx' * 4 + r % 5) % 4 = r % 5 by omega,
        show (idx' * 4 + r % 5) / 4 = idx' by omega, heq]
    omega

private lemma has4_of_step {m : ℕ} (hm5 : m % 5 ≠ 4) : has4 m = has4 (m / 5) := by
  cases m with
  | zero => simp [has4]
  | succ k =>
    rw [has4_step (Nat.succ_pos k), show ((k + 1) % 5 == 4) = false from beq_false_of_ne hm5,
      Bool.false_or]

private lemma pos4_of_step {m : ℕ} (hm : 0 < m) (hm5 : m % 5 ≠ 4) :
    pos4 m = pos4 (m / 5) + 1 := by
  rw [pos4_step hm, if_neg hm5]

private lemma B_eq_g625 {x : ℕ} (hx : x < 625) :
    B x = g625 x ∧ has4 x = decide (0 < g625 x) := by
  by_cases h0 : x % 5 = 4
  · have hxpos : 0 < x := by omega
    have hh : has4 x = true := by
      rw [has4_step hxpos, show (x % 5 == 4) = true from beq_iff_eq.mpr h0, Bool.true_or]
    have hp : pos4 x = 0 := by rw [pos4_step hxpos, if_pos h0]
    have hg : g625 x = 1 := by simp [g625, h0]
    rw [B, if_pos hh, hp, hg]; simp [hh, c]
  · by_cases h1 : (x / 5) % 5 = 4
    · have hxpos : 0 < x := by omega
      have hx1 : 0 < x / 5 := by omega
      have hh1 : has4 (x / 5) = true := by
        rw [has4_step hx1, show ((x / 5) % 5 == 4) = true from beq_iff_eq.mpr h1, Bool.true_or]
      have hh : has4 x = true := by rw [has4_of_step h0, hh1]
      have hp : pos4 x = 1 := by rw [pos4_of_step hxpos h0, pos4_step hx1, if_pos h1]
      have hg : g625 x = 2 := by simp [g625, h0, h1]
      rw [B, if_pos hh, hp, hg]; simp [hh, c]
    · by_cases h2 : (x / 25) % 5 = 4
      · have hxpos : 0 < x := by omega
        have hx1 : 0 < x / 5 := by omega
        have hx2 : 0 < x / 25 := by omega
        have hh2 : has4 (x / 25) = true := by
          rw [has4_step hx2, show ((x / 25) % 5 == 4) = true from beq_iff_eq.mpr h2, Bool.true_or]
        have hh : has4 x = true := by
          rw [has4_of_step h0, has4_of_step h1, show x / 5 / 5 = x / 25 by omega, hh2]
        have hp : pos4 x = 2 := by
          rw [pos4_of_step hxpos h0, pos4_of_step hx1 h1, show x / 5 / 5 = x / 25 by omega,
            pos4_step hx2, if_pos h2]
        have hg : g625 x = 4 := by simp [g625, h0, h1, h2]
        rw [B, if_pos hh, hp, hg]; simp [hh, c]
      · by_cases h3 : (x / 125) % 5 = 4
        · have hxpos : 0 < x := by omega
          have hx1 : 0 < x / 5 := by omega
          have hx2 : 0 < x / 25 := by omega
          have hx3 : 0 < x / 125 := by omega
          have hh3 : has4 (x / 125) = true := by
            rw [has4_step hx3, show ((x / 125) % 5 == 4) = true from beq_iff_eq.mpr h3,
              Bool.true_or]
          have hh : has4 x = true := by
            rw [has4_of_step h0, has4_of_step h1, show x / 5 / 5 = x / 25 by omega,
              has4_of_step h2, show x / 25 / 5 = x / 125 by omega, hh3]
          have hp : pos4 x = 3 := by
            rw [pos4_of_step hxpos h0, pos4_of_step hx1 h1, show x / 5 / 5 = x / 25 by omega,
              pos4_of_step hx2 h2, show x / 25 / 5 = x / 125 by omega, pos4_step hx3, if_pos h3]
          have hg : g625 x = 8 := by simp [g625, h0, h1, h2, h3]
          rw [B, if_pos hh, hp, hg]; simp [hh, c]
        · have hdiv4 : x / 125 / 5 = 0 := by omega
          have hh : has4 x = false := by
            rw [has4_of_step h0, has4_of_step h1, show x / 5 / 5 = x / 25 by omega,
              has4_of_step h2, show x / 25 / 5 = x / 125 by omega, has4_of_step h3, hdiv4]
            simp [has4]
          have hg : g625 x = 0 := by simp [g625, h0, h1, h2, h3]
          rw [B, if_neg (by simp [hh]), hh, hg]; simp

private def checkSCode (code : ℕ) : Bool :=
  let m := decodeM code
  let c1 := decodeC1 code
  let c2 := decodeC2 code
  let c3 := decodeC3 code
  let c4 := decodeC4 code
  (m < 16) &&
  (m.testBit 0 || c1 < 1) && (m.testBit 1 || c2 < 2) &&
  (m.testBit 2 || c3 < 3) && (m.testBit 3 || c4 < 4) &&
  all4 fun q => any5 fun b =>
    let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
    let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
    let ok1 := if m.testBit 0 then v1 / 5 ≤ 1 else v1 % 5 != 4 && v1 / 5 < 1
    let ok2 := if m.testBit 1 then v2 / 5 ≤ 2 else v2 % 5 != 4 && v2 / 5 < 2
    let ok3 := if m.testBit 2 then v3 / 5 ≤ 3 else v3 % 5 != 4 && v3 / 5 < 3
    let ok4 := if m.testBit 3 then v4 / 5 ≤ 4 else v4 % 5 != 4 && v4 / 5 < 4
    ok1 && ok2 && ok3 && ok4 &&
      sMask.testBit (encodeSt m (v1 / 5) (v2 / 5) (v3 / 5) (v4 / 5))

private lemma sMask_ok_dec :
    (all16 fun m =>
      (all4 fun c1_c2 =>
        let c1 := c1_c2 / 2; let c2 := c1_c2 % 2
        all4 fun c3 => all5 fun c4 =>
          let code := encodeSt m c1 c2 c3 c4
          !sMask.testBit code || checkSCode code) &&
      (all4 fun c3 => all5 fun c4 =>
        all4 fun c1_extra =>
          c1_extra ≥ 2 ||
            (let code := encodeSt m c1_extra 2 c3 c4
             !sMask.testBit code || checkSCode code))) = true := by
  decide

private lemma sMask_ok {code : ℕ} (hcode : code < 1920) (hs : sMask.testBit code = true) :
    checkSCode code = true := by
  let m := decodeM code
  let c1 := decodeC1 code
  let c2 := decodeC2 code
  let c3 := decodeC3 code
  let c4 := decodeC4 code
  have hm : m < 16 := by simp only [m, decodeM]; omega
  have hc1 : c1 < 2 := by simp only [c1, decodeC1]; omega
  have hc2 : c2 < 3 := by simp only [c2, decodeC2]; omega
  have hc3 : c3 < 4 := by simp only [c3, decodeC3]; omega
  have hc4 : c4 < 5 := by simp only [c4, decodeC4]; omega
  have hm_ok := (all16_iff _).mp sMask_ok_dec m hm
  rw [Bool.and_eq_true] at hm_ok
  have hcode_eq : encodeSt m c1 c2 c3 c4 = code := encodeSt_decode
  by_cases hc2_lt : c2 < 2
  · have h1 := (all4_iff _).mp hm_ok.1 (c1 * 2 + c2) (by omega)
    have h2 := (all5_iff _).mp ((all4_iff _).mp h1 c3 hc3) c4 hc4
    dsimp only at h2
    rw [show (c1 * 2 + c2) / 2 = c1 by omega, show (c1 * 2 + c2) % 2 = c2 by omega,
      hcode_eq, hs] at h2
    simpa using h2
  · have hc2_eq : c2 = 2 := by omega
    have h1 := (all5_iff _).mp ((all4_iff _).mp hm_ok.2 c3 hc3) c4 hc4
    have h2 := (all4_iff _).mp h1 c1 (by omega)
    dsimp only at h2
    simp only [show ¬(2 ≤ c1) from by omega, decide_false, Bool.false_or] at h2
    rw [← hc2_eq, hcode_eq, hs] at h2
    simpa using h2

private def evalDelta625 (r0 d : ℕ) : ℕ × ℕ :=
  let x1 := r0 + d; let x2 := r0 + 2 * d; let x3 := r0 + 3 * d; let x4 := r0 + 4 * d
  let g1 := g625 (x1 % 625); let g2 := g625 (x2 % 625)
  let g3 := g625 (x3 % 625); let g4 := g625 (x4 % 625)
  let m := (if g1 > 0 then 1 else 0) + (if g2 > 0 then 2 else 0) +
           (if g3 > 0 then 4 else 0) + (if g4 > 0 then 8 else 0)
  (g1 + g2 + g3 + g4, encodeSt m (x1 / 625) (x2 / 625) (x3 / 625) (x4 / 625))

private lemma baseS_ok_dec : all256 (fun idx4 =>
    let r0 := fromBase4 idx4 4
    let w := get16 baseS idx4
    all16 fun sv =>
      let d := (w >>> (10 * sv)) &&& 1023
      let res := evalDelta625 r0 d
      d < 625 && res.1 == sv && sMask.testBit res.2) = true := by
  decide

private def canTrig (code q : ℕ) : Bool :=
  let m := decodeM code
  let c1 := decodeC1 code
  let c2 := decodeC2 code
  let c3 := decodeC3 code
  let c4 := decodeC4 code
  any4 fun rs =>
    !m.testBit rs &&
    any5 fun b =>
      let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
      let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
      let ok1 := if rs == 0 then v1 % 5 == 4 && v1 / 5 < 1
                 else if m.testBit 0 then v1 / 5 ≤ 1 else v1 % 5 != 4 && v1 / 5 < 1
      let ok2 := if rs == 1 then v2 % 5 == 4 && v2 / 5 < 2
                 else if m.testBit 1 then v2 / 5 ≤ 2 else v2 % 5 != 4 && v2 / 5 < 2
      let ok3 := if rs == 2 then v3 % 5 == 4 && v3 / 5 < 3
                 else if m.testBit 2 then v3 / 5 ≤ 3 else v3 % 5 != 4 && v3 / 5 < 3
      let ok4 := if rs == 3 then v4 % 5 == 4 && v4 / 5 < 4
                 else if m.testBit 3 then v4 / 5 ≤ 4 else v4 % 5 != 4 && v4 / 5 < 4
      ok1 && ok2 && ok3 && ok4 &&
        sMask.testBit (encodeSt (m + (1 <<< rs)) (v1 / 5) (v2 / 5) (v3 / 5) (v4 / 5))

private def canStepPre (code q code' : ℕ) : Bool :=
  let m := decodeM code
  let c1 := decodeC1 code
  let c2 := decodeC2 code
  let c3 := decodeC3 code
  let c4 := decodeC4 code
  any5 fun b =>
    let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
    let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
    let ok1 := if m.testBit 0 then v1 / 5 ≤ 1 else v1 % 5 != 4 && v1 / 5 ≤ 1
    let ok2 := if m.testBit 1 then v2 / 5 ≤ 2 else v2 % 5 != 4 && v2 / 5 ≤ 2
    let ok3 := if m.testBit 2 then v3 / 5 ≤ 3 else v3 % 5 != 4 && v3 / 5 ≤ 3
    let ok4 := if m.testBit 3 then v4 / 5 ≤ 4 else v4 % 5 != 4 && v4 / 5 ≤ 4
    ok1 && ok2 && ok3 && ok4 && (encodeSt m (v1 / 5) (v2 / 5) (v3 / 5) (v4 / 5) == code')

private lemma nodes_ok_dec : all40 (fun nidx =>
    all4 fun q =>
      (nodes.getD nidx []).any (fun code => canTrig code q) &&
      (nextNode.getD nidx []).getD q 0 < 40 &&
      (nodes.getD ((nextNode.getD nidx []).getD q 0) []).all
        (fun code' => (nodes.getD nidx []).any (fun code => canStepPre code q code'))) = true := by
  decide

private lemma nodes_ok (nidx q : ℕ) (hnidx : nidx < 40) (hq : q < 4) :
    (nodes.getD nidx []).any (fun code => canTrig code q) = true ∧
    (nextNode.getD nidx []).getD q 0 < 40 ∧
    (nodes.getD ((nextNode.getD nidx []).getD q 0) []).all
      (fun code' => (nodes.getD nidx []).any (fun code => canStepPre code q code')) = true := by
  have h := (all4_iff _).mp ((all40_iff _).mp nodes_ok_dec nidx hnidx) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def checkBasePreList (r0 sv w_ds : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | code :: rest, k =>
    let d := (w_ds >>> (10 * k)) &&& 1023
    let res := evalDelta625 r0 d
    d < 625 && res.1 == sv && res.2 == code && checkBasePreList r0 sv w_ds rest (k + 1)

private lemma basePre_ok_dec : all256 (fun idx4 =>
    let r0 := fromBase4 idx4 4
    let w_idx := get16 basePreIdx idx4
    all15 fun sv =>
      let nidx := (w_idx >>> (6 * sv)) &&& 63
      let w_ds := get16 basePreDs (idx4 * 15 + sv)
      nidx < 40 && checkBasePreList r0 sv w_ds (nodes.getD nidx []) 0) = true := by
  decide

private def checkSmallBase (p : ℕ) (r0 d v : ℕ) : Bool :=
  let pow5 := 5 ^ p
  let x1 := r0 + d; let x2 := r0 + 2 * d; let x3 := r0 + 3 * d; let x4 := r0 + 4 * d
  (d < pow5) &&
  (x1 / pow5 < 1 || decide (0 < g625 (x1 % pow5))) &&
  (x2 / pow5 < 2 || decide (0 < g625 (x2 % pow5))) &&
  (x3 / pow5 < 3 || decide (0 < g625 (x3 % pow5))) &&
  (x4 / pow5 < 4 || decide (0 < g625 (x4 % pow5))) &&
  (g625 (x1 % pow5) + g625 (x2 % pow5) + g625 (x3 % pow5) + g625 (x4 % pow5) == v)

private lemma baseP1_ok_dec : all4 (fun idx =>
    let r0 := fromBase4 idx 1
    let w := baseP1.getD idx 0
    all4 fun v => v ≥ 2 || checkSmallBase 1 r0 ((w >>> (8 * v)) &&& 255) v) = true := by
  decide

private lemma baseP2_ok_dec : all16 (fun idx =>
    let r0 := fromBase4 idx 2
    let w := baseP2.getD idx 0
    all4 fun v => checkSmallBase 2 r0 ((w >>> (8 * v)) &&& 255) v) = true := by
  decide

private lemma baseP3_ok_dec : all64 (fun idx =>
    let r0 := fromBase4 idx 3
    let w := get16 baseP3 idx
    all4 fun v0 => all4 fun v1 =>
      let v := 4 * v0 + v1
      v ≥ 8 || checkSmallBase 3 r0 ((w >>> (8 * v)) &&& 255) v) = true := by
  decide

private def PreProp (p r0 delta code : ℕ) : Prop :=
  let m := decodeM code
  let c1 := decodeC1 code
  let c2 := decodeC2 code
  let c3 := decodeC3 code
  let c4 := decodeC4 code
  m < 16 ∧ delta < 5 ^ p ∧ r0 < 5 ^ p ∧
  (r0 + 1 * delta) / 5 ^ p = c1 ∧ has4 ((r0 + 1 * delta) % 5 ^ p) = m.testBit 0 ∧
    (m.testBit 0 = true ∨ c1 ≤ 1) ∧ c1 < 2 ∧
  (r0 + 2 * delta) / 5 ^ p = c2 ∧ has4 ((r0 + 2 * delta) % 5 ^ p) = m.testBit 1 ∧
    (m.testBit 1 = true ∨ c2 ≤ 2) ∧ c2 < 3 ∧
  (r0 + 3 * delta) / 5 ^ p = c3 ∧ has4 ((r0 + 3 * delta) % 5 ^ p) = m.testBit 2 ∧
    (m.testBit 2 = true ∨ c3 ≤ 3) ∧ c3 < 4 ∧
  (r0 + 4 * delta) / 5 ^ p = c4 ∧ has4 ((r0 + 4 * delta) % 5 ^ p) = m.testBit 3 ∧
    (m.testBit 3 = true ∨ c4 ≤ 4) ∧ c4 < 5

private lemma PreProp_code_lt {p r0 delta code : ℕ} (h : PreProp p r0 delta code) :
    code < 1920 := by
  rcases h with ⟨hm, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4⟩
  rw [← encodeSt_decode (code := code)]
  exact encodeSt_lt hm h1 h2 h3 h4

private lemma step_one_digit (p r0 delta q b r : ℕ) (hp : 0 < 5 ^ p)
    (hr0 : r0 < 5 ^ p) (hdelta : delta < 5 ^ p) :
    let val := q + r * b + (r0 + r * delta) / 5 ^ p
    let r0' := q * 5 ^ p + r0
    let delta' := b * 5 ^ p + delta
    (r0' + r * delta') / 5 ^ (p + 1) = val / 5 ∧
    (r0' + r * delta') % 5 ^ (p + 1) = (val % 5) * 5 ^ p + (r0 + r * delta) % 5 ^ p := by
  have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
  have hdiv : r0 + r * delta = ((r0 + r * delta) / 5 ^ p) * 5 ^ p + (r0 + r * delta) % 5 ^ p := by
    have := Nat.div_add_mod (r0 + r * delta) (5 ^ p)
    linarith
  have hrem_lt : (r0 + r * delta) % 5 ^ p < 5 ^ p := Nat.mod_lt _ hp
  have hsum : q * 5 ^ p + r0 + r * (b * 5 ^ p + delta) =
      (q + r * b + (r0 + r * delta) / 5 ^ p) * 5 ^ p + (r0 + r * delta) % 5 ^ p := by
    linear_combination hdiv
  dsimp only
  rw [hsum, hpow]
  set v := q + r * b + (r0 + r * delta) / 5 ^ p
  set rem := (r0 + r * delta) % 5 ^ p
  have hsplit : v * (5 * 5 ^ p) / (5 * 5 ^ p) = v := by simp
  have hv_div : v * 5 ^ p + rem = (v / 5) * (5 * 5 ^ p) + ((v % 5) * 5 ^ p + rem) := by
    have h5v : v = 5 * (v / 5) + v % 5 := (Nat.div_add_mod v 5).symm
    conv_lhs => rw [h5v]
    ring
  have hlow_lt : (v % 5) * 5 ^ p + rem < 5 * 5 ^ p := by
    have hv5 : v % 5 ≤ 4 := Nat.lt_succ_iff.mp (Nat.mod_lt v (by omega))
    nlinarith
  rw [hv_div]
  refine ⟨?_, ?_⟩
  · rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]

private lemma lift_S :
    ∀ (k p r0 delta code : ℕ),
      r0 < 5 ^ p → has4 r0 = false →
      PreProp p r0 delta code → sMask.testBit code = true →
      ∀ r_hi : ℕ, r_hi < 5 ^ k → has4 r_hi = false →
      ∃ delta' < 5 ^ (p + k),
        (∀ r ∈ ([1, 2, 3, 4] : List ℕ),
          (r_hi * 5 ^ p + r0 + r * delta') / 5 ^ (p + k) < r ∨
          has4 ((r_hi * 5 ^ p + r0 + r * delta') % 5 ^ (p + k)) = true) ∧
        (∀ r ∈ ([1, 2, 3, 4] : List ℕ),
          B ((r_hi * 5 ^ p + r0 + r * delta') % 5 ^ (p + k)) =
          B ((r0 + r * delta) % 5 ^ p)) := by
  intro k
  induction k with
  | zero =>
    intro p r0 delta code _ _ hpre hs r_hi hr_hi _
    have hr_hi0 : r_hi = 0 := by simpa using hr_hi
    subst hr_hi0
    have hcode_lt : code < 1920 := PreProp_code_lt hpre
    have hchk := sMask_ok hcode_lt hs
    simp only [checkSCode, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨_, hc1⟩, hc2⟩, hc3⟩, hc4⟩, _⟩
    rcases hpre with ⟨_, hdelta, _, h1_div, h1_has, _, _, h2_div, h2_has, _, _,
      h3_div, h3_has, _, _, h4_div, h4_has, _, _⟩
    refine ⟨delta, by simpa using hdelta, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp only [add_zero, zero_mul, zero_add]
        by_cases hm0 : (decodeM code).testBit 0 = true
        · right; rw [h1_has, hm0]
        · left; rw [h1_div]; have hm0f : (decodeM code).testBit 0 = false := Bool.eq_false_iff.mpr hm0
          simp [hm0f] at hc1; omega
      · simp only [add_zero, zero_mul, zero_add]
        by_cases hm1 : (decodeM code).testBit 1 = true
        · right; rw [h2_has, hm1]
        · left; rw [h2_div]; have hm1f : (decodeM code).testBit 1 = false := Bool.eq_false_iff.mpr hm1
          simp [hm1f] at hc2; omega
      · simp only [add_zero, zero_mul, zero_add]
        by_cases hm2 : (decodeM code).testBit 2 = true
        · right; rw [h3_has, hm2]
        · left; rw [h3_div]; have hm2f : (decodeM code).testBit 2 = false := Bool.eq_false_iff.mpr hm2
          simp [hm2f] at hc3; omega
      · simp only [add_zero, zero_mul, zero_add]
        by_cases hm3 : (decodeM code).testBit 3 = true
        · right; rw [h4_has, hm3]
        · left; rw [h4_div]; have hm3f : (decodeM code).testBit 3 = false := Bool.eq_false_iff.mpr hm3
          simp [hm3f] at hc4; omega
    · intro r _
      simp only [add_zero, zero_mul, zero_add]
  | succ k ih =>
    intro p r0 delta code hr0 hno4_r0 hpre hs r_hi hr_hi hno4_hi
    have hpow_pos : 0 < 5 ^ p := Nat.pow_pos (by omega)
    have hcode_lt : code < 1920 := PreProp_code_lt hpre
    have hchk := sMask_ok hcode_lt hs
    simp only [checkSCode, Bool.and_eq_true] at hchk
    have hall_q := (all4_iff _).mp hchk.2
    let q := r_hi % 5
    have hq_lt4 : q < 4 := by
      by_contra hge
      have hq4 : q = 4 := by omega
      have hpos : 0 < r_hi := by omega
      rw [has4_step hpos] at hno4_hi
      simp [q, hq4] at hno4_hi
    have hq_no4 : has4 q = false := by
      cases hq : q with
      | zero => simp [has4]
      | succ m =>
        rw [has4_step (by omega), show (m + 1) / 5 = 0 by omega, show ((m + 1) % 5 == 4) = false by
          exact beq_false_of_ne (by omega)]
        simp [has4]
    have hdiv_lt : r_hi / 5 < 5 ^ k := by
      rw [show 5 ^ (k + 1) = 5 * 5 ^ k by ring] at hr_hi
      omega
    have hdiv_no4 : has4 (r_hi / 5) = false := by
      by_cases hz : r_hi = 0
      · subst hz; simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hz), Bool.or_eq_false_iff] at hno4_hi
        exact hno4_hi.2
    rcases (any5_iff _).mp (hall_q q hq_lt4) with ⟨b, hb5, hb_ok⟩
    simp only [Bool.and_eq_true] at hb_ok
    rcases hb_ok with ⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩, hnext_s⟩
    simp only [decide_eq_true_eq] at hok1 hok2 hok3 hok4
    rcases hpre with ⟨hm16, hdelta, _, h1_div, h1_has, _, hc1, h2_div, h2_has, _, hc2,
      h3_div, h3_has, _, hc3, h4_div, h4_has, _, hc4⟩
    let m := decodeM code
    let c1 := decodeC1 code; let c2 := decodeC2 code
    let c3 := decodeC3 code; let c4 := decodeC4 code
    let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
    let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
    let r0_1 := q * 5 ^ p + r0
    let delta_1 := b * 5 ^ p + delta
    let code_1 := encodeSt m (v1 / 5) (v2 / 5) (v3 / 5) (v4 / 5)
    have hr0_1_lt : r0_1 < 5 ^ (p + 1) := by
      have hq3 : q ≤ 3 := by omega
      have hmul : q * 5 ^ p ≤ 3 * 5 ^ p := Nat.mul_le_mul_right _ hq3
      rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; dsimp only [r0_1]; omega
    have hr0_1_no4 : has4 r0_1 = false := by
      rw [has4_mul_pow_add p q r0 hr0, hno4_r0, hq_no4, Bool.false_or]
    have hdelta_1_lt : delta_1 < 5 ^ (p + 1) := by
      have hb4 : b ≤ 4 := by omega
      have hmul : b * 5 ^ p ≤ 4 * 5 ^ p := Nat.mul_le_mul_right _ hb4
      rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; dsimp only [delta_1]; omega
    have hv1_div : v1 / 5 < 2 := by
      dsimp only [v1, c1]
      by_cases hm0 : (decodeM code).testBit 0 = true
      · have hok1' := hok1; rw [if_pos hm0] at hok1'; omega
      · have hok1' := hok1; rw [if_neg hm0] at hok1'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok1'; omega
    have hv2_div : v2 / 5 < 3 := by
      dsimp only [v2, c2]
      by_cases hm1 : (decodeM code).testBit 1 = true
      · have hok2' := hok2; rw [if_pos hm1] at hok2'; omega
      · have hok2' := hok2; rw [if_neg hm1] at hok2'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok2'; omega
    have hv3_div : v3 / 5 < 4 := by
      dsimp only [v3, c3]
      by_cases hm2 : (decodeM code).testBit 2 = true
      · have hok3' := hok3; rw [if_pos hm2] at hok3'; omega
      · have hok3' := hok3; rw [if_neg hm2] at hok3'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok3'; omega
    have hv4_div : v4 / 5 < 5 := by
      dsimp only [v4, c4]
      by_cases hm3 : (decodeM code).testBit 3 = true
      · have hok4' := hok4; rw [if_pos hm3] at hok4'; omega
      · have hok4' := hok4; rw [if_neg hm3] at hok4'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok4'; omega
    have hdec := decode_encodeSt (m := m) hv1_div hv2_div hv3_div hv4_div
    have hs1 := step_one_digit p r0 delta q b 1 hpow_pos hr0 hdelta
    have hs2 := step_one_digit p r0 delta q b 2 hpow_pos hr0 hdelta
    have hs3 := step_one_digit p r0 delta q b 3 hpow_pos hr0 hdelta
    have hs4 := step_one_digit p r0 delta q b 4 hpow_pos hr0 hdelta
    dsimp only at hs1 hs2 hs3 hs4
    simp only [one_mul] at hs1 h1_div h1_has
    have hdigit_has4 : ∀ (v rem : ℕ) (bit : Bool),
        rem < 5 ^ p → has4 rem = bit →
        (if bit then v / 5 ≤ 4 else v % 5 != 4 && v / 5 ≤ 4) →
        has4 ((v % 5) * 5 ^ p + rem) = bit := by
      intro v rem bit hrem_lt hrem_has hcond
      have h_no4 : has4 (v % 5) = false → has4 ((v % 5) * 5 ^ p + rem) = bit := by
        intro hv_no4
        rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_has, hv_no4, Bool.or_false]
      by_cases hbit : bit = true
      · subst hbit
        rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_has, Bool.true_or]
      · have hbitf : bit = false := Bool.eq_false_iff.mpr hbit
        subst hbitf
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
          decide_eq_true_eq] at hcond
        apply h_no4
        cases hvm : v % 5 with
        | zero => simp [has4]
        | succ u =>
          have hne4 : v % 5 ≠ 4 := hcond.1
          rw [has4_step (by omega), show (u + 1) % 5 = v % 5 by omega,
            show (u + 1) / 5 = 0 by omega, show (v % 5 == 4) = false from beq_false_of_ne hne4]
          simp [has4]
    have hrem1_has : has4 ((r0_1 + 1 * delta_1) % 5 ^ (p + 1)) = m.testBit 0 := by
      rw [one_mul, hs1.2, h1_div, show q + b + decodeC1 code = v1 by dsimp only [v1, c1]; ring]
      apply hdigit_has4 v1 _ (m.testBit 0) (Nat.mod_lt _ hpow_pos) h1_has
      by_cases hm0 : (decodeM code).testBit 0 = true
      · have hok1' := hok1; rw [if_pos hm0] at hok1'
        dsimp only [v1, c1, m]; simp only [hm0, ↓reduceIte]; omega
      · have hm0f : (decodeM code).testBit 0 = false := Bool.eq_false_iff.mpr hm0
        have hok1' := hok1; rw [if_neg hm0] at hok1'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok1'
        dsimp only [v1, c1, m]; simp only [hm0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨hok1'.1, by omega⟩
    have hrem2_has : has4 ((r0_1 + 2 * delta_1) % 5 ^ (p + 1)) = m.testBit 1 := by
      rw [hs2.2, h2_div]
      apply hdigit_has4 v2 _ (m.testBit 1) (Nat.mod_lt _ hpow_pos) h2_has
      by_cases hm1 : (decodeM code).testBit 1 = true
      · have hok2' := hok2; rw [if_pos hm1] at hok2'
        dsimp only [v2, c2, m]; simp only [hm1, ↓reduceIte]; omega
      · have hm1f : (decodeM code).testBit 1 = false := Bool.eq_false_iff.mpr hm1
        have hok2' := hok2; rw [if_neg hm1] at hok2'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok2'
        dsimp only [v2, c2, m]; simp only [hm1f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨hok2'.1, by omega⟩
    have hrem3_has : has4 ((r0_1 + 3 * delta_1) % 5 ^ (p + 1)) = m.testBit 2 := by
      rw [hs3.2, h3_div]
      apply hdigit_has4 v3 _ (m.testBit 2) (Nat.mod_lt _ hpow_pos) h3_has
      by_cases hm2 : (decodeM code).testBit 2 = true
      · have hok3' := hok3; rw [if_pos hm2] at hok3'
        dsimp only [v3, c3, m]; simp only [hm2, ↓reduceIte]; omega
      · have hm2f : (decodeM code).testBit 2 = false := Bool.eq_false_iff.mpr hm2
        have hok3' := hok3; rw [if_neg hm2] at hok3'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok3'
        dsimp only [v3, c3, m]; simp only [hm2f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨hok3'.1, by omega⟩
    have hrem4_has : has4 ((r0_1 + 4 * delta_1) % 5 ^ (p + 1)) = m.testBit 3 := by
      rw [hs4.2, h4_div]
      apply hdigit_has4 v4 _ (m.testBit 3) (Nat.mod_lt _ hpow_pos) h4_has
      by_cases hm3 : (decodeM code).testBit 3 = true
      · have hok4' := hok4; rw [if_pos hm3] at hok4'
        dsimp only [v4, c4, m]; simp only [hm3, ↓reduceIte]; omega
      · have hm3f : (decodeM code).testBit 3 = false := Bool.eq_false_iff.mpr hm3
        have hok4' := hok4; rw [if_neg hm3] at hok4'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok4'
        dsimp only [v4, c4, m]; simp only [hm3f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨hok4'.1, by omega⟩
    have hpre_1 : PreProp (p + 1) r0_1 delta_1 code_1 := by
      refine ⟨?_, hdelta_1_lt, hr0_1_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [hdec.1]; exact hm16
      · rw [hdec.2.1, one_mul, hs1.1, h1_div]; dsimp only [v1, c1]; rw [one_mul]
      · rw [hdec.1]; exact hrem1_has
      · rw [hdec.1, hdec.2.1]; right; omega
      · rw [hdec.2.1]; exact hv1_div
      · rw [hdec.2.2.1, hs2.1, h2_div]
      · rw [hdec.1]; exact hrem2_has
      · rw [hdec.1, hdec.2.2.1]; right; omega
      · rw [hdec.2.2.1]; exact hv2_div
      · rw [hdec.2.2.2.1, hs3.1, h3_div]
      · rw [hdec.1]; exact hrem3_has
      · rw [hdec.1, hdec.2.2.2.1]; right; omega
      · rw [hdec.2.2.2.1]; exact hv3_div
      · rw [hdec.2.2.2.2, hs4.1, h4_div]
      · rw [hdec.1]; exact hrem4_has
      · rw [hdec.1, hdec.2.2.2.2]; right; omega
      · rw [hdec.2.2.2.2]; exact hv4_div
    rcases ih (p + 1) r0_1 delta_1 code_1 hr0_1_lt hr0_1_no4 hpre_1 hnext_s (r_hi / 5) hdiv_lt
      hdiv_no4 with ⟨delta', hdelta'_lt, hcond', hB'⟩
    have hr_hi_eq : (r_hi / 5) * 5 ^ (p + 1) + r0_1 = r_hi * 5 ^ p + r0 := by
      have := Nat.div_add_mod r_hi 5
      have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
      dsimp only [r0_1, q]
      linear_combination 5 ^ p * this
    have hpow_eq : p + 1 + k = p + (k + 1) := by omega
    rw [hpow_eq] at hdelta'_lt hcond' hB'
    rw [hr_hi_eq] at hcond' hB'
    refine ⟨delta', hdelta'_lt, hcond', ?_⟩
    intro r hr
    rw [hB' r hr]
    have hB_step : B ((r0_1 + r * delta_1) % 5 ^ (p + 1)) = B ((r0 + r * delta) % 5 ^ p) := by
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; exact hr
      have hstep_r : ∃ v, (r0_1 + r * delta_1) % 5 ^ (p + 1) =
          (v % 5) * 5 ^ p + (r0 + r * delta) % 5 ^ p ∧
          (has4 ((r0 + r * delta) % 5 ^ p) = false → v % 5 ≠ 4) := by
        rcases hr_cases with rfl | rfl | rfl | rfl
        · refine ⟨v1, by rw [one_mul, hs1.2, h1_div, show q + b + decodeC1 code = v1 by dsimp only [v1, c1]; ring]; rw [one_mul], fun hf => ?_⟩
          rw [one_mul, h1_has] at hf
          have hok1' := hok1
          rw [if_neg (by simp [hf])] at hok1'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok1'
          exact hok1'.1
        · refine ⟨v2, by rw [hs2.2, h2_div], fun hf => ?_⟩
          rw [h2_has] at hf
          have hok2' := hok2
          rw [if_neg (by simp [hf])] at hok2'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok2'
          exact hok2'.1
        · refine ⟨v3, by rw [hs3.2, h3_div], fun hf => ?_⟩
          rw [h3_has] at hf
          have hok3' := hok3
          rw [if_neg (by simp [hf])] at hok3'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok3'
          exact hok3'.1
        · refine ⟨v4, by rw [hs4.2, h4_div], fun hf => ?_⟩
          rw [h4_has] at hf
          have hok4' := hok4
          rw [if_neg (by simp [hf])] at hok4'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok4'
          exact hok4'.1
      rcases hstep_r with ⟨v, heq_rem, hne4⟩
      rw [heq_rem, B_mul_pow_add p (v % 5) ((r0 + r * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos)]
      by_cases hrem4 : has4 ((r0 + r * delta) % 5 ^ p) = true
      · simp [hrem4]
      · have hrem4f : has4 ((r0 + r * delta) % 5 ^ p) = false := Bool.eq_false_iff.mpr hrem4
        have hv_ne := hne4 hrem4f
        have hv_no4 : has4 (v % 5) = false := by
          cases hvm : v % 5 with
          | zero => simp [has4]
          | succ u =>
            rw [has4_step (by omega), show (u + 1) % 5 = v % 5 by omega,
              show (u + 1) / 5 = 0 by omega, show (v % 5 == 4) = false from beq_false_of_ne hv_ne]
            simp [has4]
        simp [B, hrem4f, hv_no4]
    exact hB_step

private lemma lift_Pre :
    ∀ (k_steps m_steps nidx p r0 sv : ℕ),
      4 ≤ p → nidx < 40 → r0 < 5 ^ p → has4 r0 = false →
      (∀ code ∈ nodes.getD nidx [],
        ∃ delta < 5 ^ p, PreProp p r0 delta code ∧
          B ((r0 + 1 * delta) % 5 ^ p) + B ((r0 + 2 * delta) % 5 ^ p) +
          B ((r0 + 3 * delta) % 5 ^ p) + B ((r0 + 4 * delta) % 5 ^ p) = sv) →
      ∀ r_hi : ℕ, r_hi < 5 ^ (k_steps + 1 + m_steps) → has4 r_hi = false →
      ∃ delta' < 5 ^ (p + k_steps + 1 + m_steps),
        (∀ r ∈ ([1, 2, 3, 4] : List ℕ),
          (r_hi * 5 ^ p + r0 + r * delta') / 5 ^ (p + k_steps + 1 + m_steps) < r ∨
          has4 ((r_hi * 5 ^ p + r0 + r * delta') % 5 ^ (p + k_steps + 1 + m_steps)) = true) ∧
        B ((r_hi * 5 ^ p + r0 + 1 * delta') % 5 ^ (p + k_steps + 1 + m_steps)) +
        B ((r_hi * 5 ^ p + r0 + 2 * delta') % 5 ^ (p + k_steps + 1 + m_steps)) +
        B ((r_hi * 5 ^ p + r0 + 3 * delta') % 5 ^ (p + k_steps + 1 + m_steps)) +
        B ((r_hi * 5 ^ p + r0 + 4 * delta') % 5 ^ (p + k_steps + 1 + m_steps)) =
        sv + c (p + 1 + k_steps) := by
  intro k_steps
  induction k_steps with
  | zero =>
    intro m_steps nidx p r0 sv hp hnidx hr0 hno4_r0 hnode r_hi hr_hi hno4_hi
    have hpow_pos : 0 < 5 ^ p := Nat.pow_pos (by omega)
    let q := r_hi % 5
    have hq_lt4 : q < 4 := by
      by_contra hge
      have hq4 : q = 4 := by omega
      have hpos : 0 < r_hi := by omega
      rw [has4_step hpos] at hno4_hi
      simp [q, hq4] at hno4_hi
    have hq_no4 : has4 q = false := by
      cases hq : q with
      | zero => simp [has4]
      | succ u =>
        rw [has4_step (by omega), show (u + 1) % 5 = q by omega, show (u + 1) / 5 = 0 by omega,
          show (q == 4) = false from beq_false_of_ne (by omega)]
        simp [has4]
    have htop_lt : r_hi / 5 < 5 ^ m_steps := by
      rw [show 0 + 1 + m_steps = 1 + m_steps by omega,
        show 5 ^ (1 + m_steps) = 5 * 5 ^ m_steps by ring] at hr_hi
      omega
    have htop_no4 : has4 (r_hi / 5) = false := by
      by_cases hz : r_hi = 0
      · subst hz; simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hz), Bool.or_eq_false_iff] at hno4_hi
        exact hno4_hi.2
    have hnd := nodes_ok nidx q hnidx hq_lt4
    rcases List.any_eq_true.mp hnd.1 with ⟨code, hcode_mem, htrig⟩
    rcases hnode code hcode_mem with ⟨delta, hdelta, hpre, hsum_sv⟩
    simp only [canTrig] at htrig
    rcases (any4_iff _).mp htrig with ⟨rs, hrs4, hrs_ok⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrs_ok
    rcases hrs_ok with ⟨hbit_zero, hb_ex⟩
    rcases (any5_iff _).mp hb_ex with ⟨b, hb5, hb_ok⟩
    simp only [Bool.and_eq_true] at hb_ok
    rcases hb_ok with ⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩, hnext_s⟩
    rcases hpre with ⟨hm16, _, _, h1_div, h1_has, _, hc1, h2_div, h2_has, _, hc2,
      h3_div, h3_has, _, hc3, h4_div, h4_has, _, hc4⟩
    let m := decodeM code
    let c1 := decodeC1 code; let c2 := decodeC2 code
    let c3 := decodeC3 code; let c4 := decodeC4 code
    let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
    let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
    let r0_1 := q * 5 ^ p + r0
    let delta_1 := b * 5 ^ p + delta
    let m_new := m + (1 <<< rs)
    let code_1 := encodeSt m_new (v1 / 5) (v2 / 5) (v3 / 5) (v4 / 5)
    have hr0_1_lt : r0_1 < 5 ^ (p + 1) := by
      have hq3 : q ≤ 3 := by omega
      have hmul : q * 5 ^ p ≤ 3 * 5 ^ p := Nat.mul_le_mul_right _ hq3
      rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; dsimp only [r0_1]; omega
    have hr0_1_no4 : has4 r0_1 = false := by
      rw [has4_mul_pow_add p q r0 hr0, hno4_r0, hq_no4, Bool.false_or]
    have hdelta_1_lt : delta_1 < 5 ^ (p + 1) := by
      have hb4 : b ≤ 4 := by omega
      have hmul : b * 5 ^ p ≤ 4 * 5 ^ p := Nat.mul_le_mul_right _ hb4
      rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; dsimp only [delta_1]; omega
    have hm_new16 : m_new < 16 := by
      have : 1 <<< rs ≤ 8 := by
        rcases (by omega : rs = 0 ∨ rs = 1 ∨ rs = 2 ∨ rs = 3) with rfl | rfl | rfl | rfl <;> decide
      have hpow_test : m.testBit rs = false := hbit_zero
      have : m + (1 <<< rs) < 16 := by
        rcases (by omega : rs = 0 ∨ rs = 1 ∨ rs = 2 ∨ rs = 3) with rfl | rfl | rfl | rfl
        · have : m % 2 = 0 := by simpa [Nat.testBit, Nat.shiftRight_zero] using hpow_test
          omega
        · have : (m / 2) % 2 = 0 := by simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hpow_test
          omega
        · have : (m / 4) % 2 = 0 := by simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hpow_test
          omega
        · have : (m / 8) % 2 = 0 := by simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hpow_test
          omega
      exact this
    have hm_new_bit : ∀ r < 4, m_new.testBit r = (m.testBit r || (r == rs)) := by
      have hbit_add : ∀ m' < 16, ∀ rs' < 4, ∀ r' < 4, m'.testBit rs' = false →
          (m' + (1 <<< rs')).testBit r' = (m'.testBit r' || (r' == rs')) := by decide
      intro r hr
      exact hbit_add m hm16 rs hrs4 r hr hbit_zero
    have hv1_div : v1 / 5 < 2 := by
      dsimp only [v1, c1]
      by_cases hrs0 : rs = 0
      · have hok1' := hok1; simp only [hrs0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hok1'; omega
      · have hok1' := hok1; simp only [show (rs == 0) = false from beq_false_of_ne hrs0,
          Bool.false_eq_true, ↓reduceIte] at hok1'
        by_cases hm0 : (decodeM code).testBit 0 = true
        · rw [if_pos hm0] at hok1'; omega
        · rw [if_neg hm0] at hok1'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok1'; omega
    have hv2_div : v2 / 5 < 3 := by
      dsimp only [v2, c2]
      by_cases hrs1 : rs = 1
      · have hok2' := hok2; simp only [hrs1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hok2'; omega
      · have hok2' := hok2; simp only [show (rs == 1) = false from beq_false_of_ne hrs1,
          Bool.false_eq_true, ↓reduceIte] at hok2'
        by_cases hm1 : (decodeM code).testBit 1 = true
        · rw [if_pos hm1] at hok2'; omega
        · rw [if_neg hm1] at hok2'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok2'; omega
    have hv3_div : v3 / 5 < 4 := by
      dsimp only [v3, c3]
      by_cases hrs2 : rs = 2
      · have hok3' := hok3; simp only [hrs2, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hok3'; omega
      · have hok3' := hok3; simp only [show (rs == 2) = false from beq_false_of_ne hrs2,
          Bool.false_eq_true, ↓reduceIte] at hok3'
        by_cases hm2 : (decodeM code).testBit 2 = true
        · rw [if_pos hm2] at hok3'; omega
        · rw [if_neg hm2] at hok3'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok3'; omega
    have hv4_div : v4 / 5 < 5 := by
      dsimp only [v4, c4]
      by_cases hrs3 : rs = 3
      · have hok4' := hok4; simp only [hrs3, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hok4'; omega
      · have hok4' := hok4; simp only [show (rs == 3) = false from beq_false_of_ne hrs3,
          Bool.false_eq_true, ↓reduceIte] at hok4'
        by_cases hm3 : (decodeM code).testBit 3 = true
        · rw [if_pos hm3] at hok4'; omega
        · rw [if_neg hm3] at hok4'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok4'; omega
    have hdec := decode_encodeSt (m := m_new) hv1_div hv2_div hv3_div hv4_div
    have hs1 := step_one_digit p r0 delta q b 1 hpow_pos hr0 hdelta
    have hs2 := step_one_digit p r0 delta q b 2 hpow_pos hr0 hdelta
    have hs3 := step_one_digit p r0 delta q b 3 hpow_pos hr0 hdelta
    have hs4 := step_one_digit p r0 delta q b 4 hpow_pos hr0 hdelta
    dsimp only at hs1 hs2 hs3 hs4
    simp only [one_mul] at hs1 h1_div h1_has
    have hstep_B_has : ∀ (r_idx : ℕ) (v rem : ℕ),
        rem < 5 ^ p → has4 rem = m.testBit r_idx → r_idx < 4 →
        (if rs == r_idx then v % 5 == 4 && v / 5 < r_idx + 1
         else if m.testBit r_idx then v / 5 ≤ r_idx + 1 else v % 5 != 4 && v / 5 < r_idx + 1) = true →
        has4 ((v % 5) * 5 ^ p + rem) = m_new.testBit r_idx ∧
        B ((v % 5) * 5 ^ p + rem) =
          if rs = r_idx then c (p + 1) else B rem := by
      intro r_idx v rem hrem_lt hrem_has hr_idx hcond
      rw [hm_new_bit r_idx hr_idx]
      by_cases hrs_eq : rs = r_idx
      · subst hrs_eq
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        have hrem_no4 : has4 rem = false := by rw [hrem_has]; exact hbit_zero
        have hv_has4 : has4 (v % 5) = true := by
          have hvpos : 0 < v % 5 := by omega
          rw [has4_step hvpos, hcond.1]; simp
        have hv_pos4 : pos4 (v % 5) = 0 := by
          have hvpos : 0 < v % 5 := by omega
          rw [pos4_step hvpos]; simp [hcond.1]
        refine ⟨?_, ?_⟩
        · rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_no4, hv_has4]
          simp
        · rw [if_pos rfl, B_mul_pow_add p (v % 5) rem hrem_lt, if_neg (by simp [hrem_no4]),
            if_pos hv_has4, hv_pos4]
          simp
      · have hne_beq : (rs == r_idx) = false := beq_false_of_ne hrs_eq
        have hne_beq2 : (r_idx == rs) = false := beq_false_of_ne (Ne.symm hrs_eq)
        rw [if_neg (by simp [hne_beq])] at hcond
        rw [if_neg hrs_eq, hne_beq2, Bool.or_false]
        by_cases hm_bit : m.testBit r_idx = true
        · refine ⟨?_, ?_⟩
          · rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_has, hm_bit]; simp
          · rw [B_mul_pow_add p (v % 5) rem hrem_lt, if_pos (by rw [hrem_has, hm_bit])]
        · have hm_bitf : m.testBit r_idx = false := Bool.eq_false_iff.mpr hm_bit
          simp only [hm_bitf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
            decide_eq_true_eq] at hcond
          have hv_no4 : has4 (v % 5) = false := by
            cases hvm : v % 5 with
            | zero => simp [has4]
            | succ u =>
              have hne4 : v % 5 ≠ 4 := hcond.1
              rw [has4_step (by omega), show (u + 1) % 5 = v % 5 by omega,
                show (u + 1) / 5 = 0 by omega, show (v % 5 == 4) = false from beq_false_of_ne hne4]
              simp [has4]
          have hrem_no4 : has4 rem = false := by rw [hrem_has, hm_bitf]
          refine ⟨?_, ?_⟩
          · rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_no4, hv_no4]; simp [hm_bitf]
          · rw [B_mul_pow_add p (v % 5) rem hrem_lt, if_neg (by simp [hrem_no4]),
              if_neg (by simp [hv_no4]), B, if_neg (by simp [hrem_no4])]
    have h1 := hstep_B_has 0 v1 ((r0 + delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h1_has (by omega) hok1
    have h2 := hstep_B_has 1 v2 ((r0 + 2 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h2_has (by omega) hok2
    have h3 := hstep_B_has 2 v3 ((r0 + 3 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h3_has (by omega) hok3
    have h4 := hstep_B_has 3 v4 ((r0 + 4 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h4_has (by omega) hok4
    have hpre_1 : PreProp (p + 1) r0_1 delta_1 code_1 := by
      refine ⟨?_, hdelta_1_lt, hr0_1_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · rw [hdec.1]; exact hm_new16
      · rw [hdec.2.1, one_mul, hs1.1, h1_div]; dsimp only [v1, c1]; rw [one_mul]
      · rw [hdec.1, one_mul, hs1.2, h1_div,
          show q + b + decodeC1 code = v1 by dsimp only [v1, c1]; ring]; exact h1.1
      · rw [hdec.1, hdec.2.1]; right; omega
      · rw [hdec.2.1]; exact hv1_div
      · rw [hdec.2.2.1, hs2.1, h2_div]
      · rw [hdec.1, hs2.2, h2_div]; exact h2.1
      · rw [hdec.1, hdec.2.2.1]; right; omega
      · rw [hdec.2.2.1]; exact hv2_div
      · rw [hdec.2.2.2.1, hs3.1, h3_div]
      · rw [hdec.1, hs3.2, h3_div]; exact h3.1
      · rw [hdec.1, hdec.2.2.2.1]; right; omega
      · rw [hdec.2.2.2.1]; exact hv3_div
      · rw [hdec.2.2.2.2, hs4.1, h4_div]
      · rw [hdec.1, hs4.2, h4_div]; exact h4.1
      · rw [hdec.1, hdec.2.2.2.2]; right; omega
      · rw [hdec.2.2.2.2]; exact hv4_div
    rcases lift_S m_steps (p + 1) r0_1 delta_1 code_1 hr0_1_lt hr0_1_no4 hpre_1 hnext_s
      (r_hi / 5) htop_lt htop_no4 with ⟨delta', hdelta'_lt, hcond', hB'⟩
    have hr_hi_eq : (r_hi / 5) * 5 ^ (p + 1) + r0_1 = r_hi * 5 ^ p + r0 := by
      have := Nat.div_add_mod r_hi 5
      have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
      dsimp only [r0_1, q]
      linear_combination 5 ^ p * this
    have hpow_eq : p + 1 + m_steps = p + 0 + 1 + m_steps := by omega
    rw [hpow_eq] at hdelta'_lt hcond' hB'
    rw [hr_hi_eq] at hcond' hB'
    refine ⟨delta', hdelta'_lt, hcond', ?_⟩
    rw [hB' 1 (by simp), hB' 2 (by simp), hB' 3 (by simp), hB' 4 (by simp),
        one_mul, hs1.2, hs2.2, hs3.2, hs4.2, h1_div, h2_div, h3_div, h4_div]
    have hv1_r : q + b + decodeC1 code = v1 := by dsimp only [v1, c1]; ring
    have hv2_r : q + 2 * b + decodeC2 code = v2 := by dsimp only [v2, c2]; try ring
    have hv3_r : q + 3 * b + decodeC3 code = v3 := by dsimp only [v3, c3]; try ring
    have hv4_r : q + 4 * b + decodeC4 code = v4 := by dsimp only [v4, c4]; try ring
    rw [hv1_r, hv2_r, hv3_r, hv4_r, h1.2, h2.2, h3.2, h4.2]
    have hzero_old : ∀ r_idx, m.testBit r_idx = false →
        r_idx = 0 ∨ r_idx = 1 ∨ r_idx = 2 ∨ r_idx = 3 →
        (if r_idx = 0 then B ((r0 + 1 * delta) % 5 ^ p) = 0
         else if r_idx = 1 then B ((r0 + 2 * delta) % 5 ^ p) = 0
         else if r_idx = 2 then B ((r0 + 3 * delta) % 5 ^ p) = 0
         else B ((r0 + 4 * delta) % 5 ^ p) = 0) := by
      intro r_idx hbit hr_idx
      rcases hr_idx with rfl | rfl | rfl | rfl
      · dsimp only [m] at hbit; simp [one_mul, B, h1_has, hbit]
      · dsimp only [m] at hbit; simp [B, h2_has, hbit]
      · dsimp only [m] at hbit; simp [B, h3_has, hbit]
      · dsimp only [m] at hbit; simp [B, h4_has, hbit]
    rcases (by omega : rs = 0 ∨ rs = 1 ∨ rs = 2 ∨ rs = 3) with rfl | rfl | rfl | rfl
    · have := hzero_old 0 hbit_zero (Or.inl rfl); simp at this
      try rw [one_mul] at this
      rw [one_mul] at hsum_sv; simp; omega
    · have := hzero_old 1 hbit_zero (Or.inr (Or.inl rfl)); simp at this
      rw [one_mul] at hsum_sv; simp; omega
    · have := hzero_old 2 hbit_zero (Or.inr (Or.inr (Or.inl rfl))); simp at this
      rw [one_mul] at hsum_sv; simp; omega
    · have := hzero_old 3 hbit_zero (Or.inr (Or.inr (Or.inr rfl))); simp at this
      rw [one_mul] at hsum_sv; simp; omega
  | succ k_steps ih =>
    intro m_steps nidx p r0 sv hp hnidx hr0 hno4_r0 hnode r_hi hr_hi hno4_hi
    have hpow_pos : 0 < 5 ^ p := Nat.pow_pos (by omega)
    let q := r_hi % 5
    have hq_lt4 : q < 4 := by
      by_contra hge
      have hq4 : q = 4 := by omega
      have hpos : 0 < r_hi := by omega
      rw [has4_step hpos] at hno4_hi
      simp [q, hq4] at hno4_hi
    have hq_no4 : has4 q = false := by
      cases hq : q with
      | zero => simp [has4]
      | succ u =>
        rw [has4_step (by omega), show (u + 1) % 5 = q by omega, show (u + 1) / 5 = 0 by omega,
          show (q == 4) = false from beq_false_of_ne (by omega)]
        simp [has4]
    have hdiv_lt : r_hi / 5 < 5 ^ (k_steps + 1 + m_steps) := by
      rw [show k_steps + 1 + 1 + m_steps = 1 + (k_steps + 1 + m_steps) by omega,
        show 5 ^ (1 + (k_steps + 1 + m_steps)) = 5 * 5 ^ (k_steps + 1 + m_steps) by ring] at hr_hi
      omega
    have hdiv_no4 : has4 (r_hi / 5) = false := by
      by_cases hz : r_hi = 0
      · subst hz; simp [has4]
      · rw [has4_step (Nat.pos_of_ne_zero hz), Bool.or_eq_false_iff] at hno4_hi
        exact hno4_hi.2
    have hnd := nodes_ok nidx q hnidx hq_lt4
    set nidx' := (nextNode.getD nidx []).getD q 0
    have hnidx' : nidx' < 40 := hnd.2.1
    have hall_code' := List.all_eq_true.mp hnd.2.2
    have hnode' : ∀ code' ∈ nodes.getD nidx' [],
        ∃ delta_1 < 5 ^ (p + 1), PreProp (p + 1) (q * 5 ^ p + r0) delta_1 code' ∧
          B ((q * 5 ^ p + r0 + 1 * delta_1) % 5 ^ (p + 1)) +
          B ((q * 5 ^ p + r0 + 2 * delta_1) % 5 ^ (p + 1)) +
          B ((q * 5 ^ p + r0 + 3 * delta_1) % 5 ^ (p + 1)) +
          B ((q * 5 ^ p + r0 + 4 * delta_1) % 5 ^ (p + 1)) = sv := by
      intro code' hcode'_mem
      rcases List.any_eq_true.mp (hall_code' code' hcode'_mem) with ⟨code, hcode_mem, hstep⟩
      rcases hnode code hcode_mem with ⟨delta, hdelta, hpre, hsum_sv⟩
      simp only [canStepPre] at hstep
      rcases (any5_iff _).mp hstep with ⟨b, hb5, hb_ok⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hb_ok
      rcases hb_ok with ⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩, henc_eq⟩
      simp only [decide_eq_true_eq] at hok1 hok2 hok3 hok4
      rcases hpre with ⟨hm16, _, _, h1_div, h1_has, _, hc1, h2_div, h2_has, _, hc2,
        h3_div, h3_has, _, hc3, h4_div, h4_has, _, hc4⟩
      let m := decodeM code
      let c1 := decodeC1 code; let c2 := decodeC2 code
      let c3 := decodeC3 code; let c4 := decodeC4 code
      let v1 := q + 1 * b + c1; let v2 := q + 2 * b + c2
      let v3 := q + 3 * b + c3; let v4 := q + 4 * b + c4
      let r0_1 := q * 5 ^ p + r0
      let delta_1 := b * 5 ^ p + delta
      have hr0_1_lt : r0_1 < 5 ^ (p + 1) := by
        dsimp only [r0_1]
        have hq3 : q ≤ 3 := by omega
        have hmul : q * 5 ^ p ≤ 3 * 5 ^ p := Nat.mul_le_mul_right _ hq3
        rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; omega
      have hdelta_1_lt : delta_1 < 5 ^ (p + 1) := by
        dsimp only [delta_1]
        have hb4 : b ≤ 4 := by omega
        have hmul : b * 5 ^ p ≤ 4 * 5 ^ p := Nat.mul_le_mul_right _ hb4
        rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; omega
      have hv1_div : v1 / 5 < 2 := by
        dsimp only [v1, c1]
        by_cases hm0 : (decodeM code).testBit 0 = true
        · have hok1' := hok1; rw [if_pos hm0] at hok1'; omega
        · have hok1' := hok1; rw [if_neg hm0] at hok1'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok1'; omega
      have hv2_div : v2 / 5 < 3 := by
        dsimp only [v2, c2]
        by_cases hm1 : (decodeM code).testBit 1 = true
        · have hok2' := hok2; rw [if_pos hm1] at hok2'; omega
        · have hok2' := hok2; rw [if_neg hm1] at hok2'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok2'; omega
      have hv3_div : v3 / 5 < 4 := by
        dsimp only [v3, c3]
        by_cases hm2 : (decodeM code).testBit 2 = true
        · have hok3' := hok3; rw [if_pos hm2] at hok3'; omega
        · have hok3' := hok3; rw [if_neg hm2] at hok3'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok3'; omega
      have hv4_div : v4 / 5 < 5 := by
        dsimp only [v4, c4]
        by_cases hm3 : (decodeM code).testBit 3 = true
        · have hok4' := hok4; rw [if_pos hm3] at hok4'; omega
        · have hok4' := hok4; rw [if_neg hm3] at hok4'
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok4'; omega
      have hdec := decode_encodeSt (m := m) hv1_div hv2_div hv3_div hv4_div
      rw [henc_eq] at hdec
      have hs1 := step_one_digit p r0 delta q b 1 hpow_pos hr0 hdelta
      have hs2 := step_one_digit p r0 delta q b 2 hpow_pos hr0 hdelta
      have hs3 := step_one_digit p r0 delta q b 3 hpow_pos hr0 hdelta
      have hs4 := step_one_digit p r0 delta q b 4 hpow_pos hr0 hdelta
      dsimp only at hs1 hs2 hs3 hs4
      simp only [one_mul] at hs1 h1_div h1_has
      have hstep_r : ∀ (r_idx : ℕ) (v rem : ℕ),
          rem < 5 ^ p → has4 rem = m.testBit r_idx → r_idx < 4 →
          (if m.testBit r_idx = true then v / 5 ≤ r_idx + 1
           else (v % 5 != 4) = true ∧ v / 5 ≤ r_idx + 1) →
          has4 ((v % 5) * 5 ^ p + rem) = m.testBit r_idx ∧
          B ((v % 5) * 5 ^ p + rem) = B rem := by
        intro r_idx v rem hrem_lt hrem_has _ hcond
        by_cases hm_bit : m.testBit r_idx = true
        · rw [hm_bit] at hrem_has; rw [hm_bit]
          refine ⟨?_, ?_⟩
          · rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_has]; simp
          · rw [B_mul_pow_add p (v % 5) rem hrem_lt, if_pos hrem_has]
        · have hm_bitf : m.testBit r_idx = false := Bool.eq_false_iff.mpr hm_bit
          simp only [hm_bitf, Bool.false_eq_true, ↓reduceIte] at hcond
          have hv_no4 : has4 (v % 5) = false := by
            cases hvm : v % 5 with
            | zero => simp [has4]
            | succ u =>
              have hne4 : v % 5 ≠ 4 := by simpa using hcond.1
              rw [has4_step (by omega), show (u + 1) % 5 = v % 5 by omega,
                show (u + 1) / 5 = 0 by omega, show (v % 5 == 4) = false from beq_false_of_ne hne4]
              simp [has4]
          have hrem_no4 : has4 rem = false := by rw [hrem_has, hm_bitf]
          refine ⟨?_, ?_⟩
          · rw [has4_mul_pow_add p (v % 5) rem hrem_lt, hrem_no4, hv_no4]; simp [hm_bitf]
          · rw [B_mul_pow_add p (v % 5) rem hrem_lt, if_neg (by simp [hrem_no4]),
              if_neg (by simp [hv_no4]), B, if_neg (by simp [hrem_no4])]
      have h1 := hstep_r 0 v1 ((r0 + delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h1_has (by omega) hok1
      have h2 := hstep_r 1 v2 ((r0 + 2 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h2_has (by omega) hok2
      have h3 := hstep_r 2 v3 ((r0 + 3 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h3_has (by omega) hok3
      have h4 := hstep_r 3 v4 ((r0 + 4 * delta) % 5 ^ p) (Nat.mod_lt _ hpow_pos) h4_has (by omega) hok4
      refine ⟨delta_1, hdelta_1_lt, ?_, ?_⟩
      · refine ⟨?_, hdelta_1_lt, hr0_1_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_⟩
        · rw [hdec.1]; exact hm16
        · rw [hdec.2.1, one_mul, hs1.1, h1_div]; dsimp only [v1, c1]; rw [one_mul]
        · rw [hdec.1, one_mul, hs1.2, h1_div]
          exact by simpa [v1, c1, one_mul] using h1.1
        · rw [hdec.1, hdec.2.1]; right; omega
        · rw [hdec.2.1]; exact hv1_div
        · rw [hdec.2.2.1, hs2.1, h2_div]
        · rw [hdec.1, hs2.2, h2_div]; exact h2.1
        · rw [hdec.1, hdec.2.2.1]; right; omega
        · rw [hdec.2.2.1]; exact hv2_div
        · rw [hdec.2.2.2.1, hs3.1, h3_div]
        · rw [hdec.1, hs3.2, h3_div]; exact h3.1
        · rw [hdec.1, hdec.2.2.2.1]; right; omega
        · rw [hdec.2.2.2.1]; exact hv3_div
        · rw [hdec.2.2.2.2, hs4.1, h4_div]
        · rw [hdec.1, hs4.2, h4_div]; exact h4.1
        · rw [hdec.1, hdec.2.2.2.2]; right; omega
        · rw [hdec.2.2.2.2]; exact hv4_div
      · rw [one_mul, hs1.2, hs2.2, hs3.2, hs4.2, h1_div, h2_div, h3_div, h4_div]
        have hv1_r : q + b + decodeC1 code = v1 := by dsimp only [v1, c1]; ring
        have hv2_r : q + 2 * b + decodeC2 code = v2 := rfl
        have hv3_r : q + 3 * b + decodeC3 code = v3 := rfl
        have hv4_r : q + 4 * b + decodeC4 code = v4 := rfl
        rw [hv1_r, hv2_r, hv3_r, hv4_r, h1.2, h2.2, h3.2, h4.2]
        rw [one_mul] at hsum_sv; exact hsum_sv
    have hr0_1_lt : q * 5 ^ p + r0 < 5 ^ (p + 1) := by
      have hq3 : q ≤ 3 := by omega
      have hmul : q * 5 ^ p ≤ 3 * 5 ^ p := Nat.mul_le_mul_right _ hq3
      rw [show 5 ^ (p + 1) = 5 * 5 ^ p by ring]; omega
    have hr0_1_no4 : has4 (q * 5 ^ p + r0) = false := by
      rw [has4_mul_pow_add p q r0 hr0, hno4_r0, hq_no4, Bool.false_or]
    rcases ih m_steps nidx' (p + 1) (q * 5 ^ p + r0) sv (by omega) hnidx' hr0_1_lt hr0_1_no4 hnode'
      (r_hi / 5) hdiv_lt hdiv_no4 with ⟨delta', hdelta'_lt, hcond', hsum'⟩
    have hr_hi_eq : (r_hi / 5) * 5 ^ (p + 1) + (q * 5 ^ p + r0) = r_hi * 5 ^ p + r0 := by
      have := Nat.div_add_mod r_hi 5
      have hpow : 5 ^ (p + 1) = 5 * 5 ^ p := by ring
      dsimp only [q]
      linear_combination 5 ^ p * this
    have hpow_eq : p + 1 + k_steps + 1 + m_steps = p + (k_steps + 1) + 1 + m_steps := by omega
    have hci_eq : p + 1 + 1 + k_steps = p + 1 + (k_steps + 1) := by omega
    rw [hpow_eq] at hdelta'_lt hcond' hsum'
    rw [hr_hi_eq] at hcond' hsum'
    rw [hci_eq] at hsum'
    exact ⟨delta', hdelta'_lt, hcond', hsum'⟩

private lemma bit_pack4 (b0 b1 b2 b3 : Bool) (i : ℕ) (hi : i < 4) :
    ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit i =
    if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

private lemma preProp_of_evalDelta625 (r0 d : ℕ) (hr0 : r0 < 625) (hd : d < 625) :
    PreProp 4 r0 d (evalDelta625 r0 d).2 ∧
    B ((r0 + 1 * d) % 625) + B ((r0 + 2 * d) % 625) +
    B ((r0 + 3 * d) % 625) + B ((r0 + 4 * d) % 625) = (evalDelta625 r0 d).1 := by
  have hb1 := B_eq_g625 (Nat.mod_lt (r0 + d) (by omega))
  have hb2 := B_eq_g625 (Nat.mod_lt (r0 + 2 * d) (by omega))
  have hb3 := B_eq_g625 (Nat.mod_lt (r0 + 3 * d) (by omega))
  have hb4 := B_eq_g625 (Nat.mod_lt (r0 + 4 * d) (by omega))
  have hm_lt : (if 0 < g625 ((r0 + d) % 625) then 1 else 0) +
      (if 0 < g625 ((r0 + 2 * d) % 625) then 2 else 0) +
      (if 0 < g625 ((r0 + 3 * d) % 625) then 4 else 0) +
      (if 0 < g625 ((r0 + 4 * d) % 625) then 8 else 0) < 16 := by split_ifs <;> omega
  have h1_lt : (r0 + d) / 625 < 2 := by omega
  have h2_lt : (r0 + 2 * d) / 625 < 3 := by omega
  have h3_lt : (r0 + 3 * d) / 625 < 4 := by omega
  have h4_lt : (r0 + 4 * d) / 625 < 5 := by omega
  have hdec := decode_encodeSt (m := (if 0 < g625 ((r0 + d) % 625) then 1 else 0) +
      (if 0 < g625 ((r0 + 2 * d) % 625) then 2 else 0) +
      (if 0 < g625 ((r0 + 3 * d) % 625) then 4 else 0) +
      (if 0 < g625 ((r0 + 4 * d) % 625) then 8 else 0))
    (c1 := (r0 + d) / 625) (c2 := (r0 + 2 * d) / 625)
    (c3 := (r0 + 3 * d) / 625) (c4 := (r0 + 4 * d) / 625)
    h1_lt h2_lt h3_lt h4_lt
  have h625 : (5 ^ 4 : ℕ) = 625 := by norm_num
  have hbp : ∀ (P0 P1 P2 P3 : Prop) [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3]
      (i : ℕ), i < 4 →
      ((if P0 then 1 else 0) + (if P1 then 2 else 0) +
        (if P2 then 4 else 0) + (if P3 then 8 else 0)).testBit i =
      if i = 0 then decide P0 else if i = 1 then decide P1
      else if i = 2 then decide P2 else decide P3 := by
    intro P0 P1 P2 P3 _ _ _ _ i hi
    by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : P3 <;>
      · have hb := bit_pack4 (decide P0) (decide P1) (decide P2) (decide P3) i hi
        simp [h0, h1, h2, h3] at hb ⊢
        try exact hb
  refine ⟨?_, ?_⟩
  · refine ⟨?_, h625.symm ▸ hd, h625.symm ▸ hr0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [evalDelta625]; rw [hdec.1]; exact hm_lt
    · dsimp only [evalDelta625]; rw [hdec.2.1]; simp [h625]
    · dsimp only [evalDelta625]; rw [hdec.1, hbp _ _ _ _ 0 (by omega)]
      simp only [↓reduceIte, h625, one_mul]; exact hb1.2
    · dsimp only [evalDelta625]; rw [hdec.2.1]; right; omega
    · dsimp only [evalDelta625]; rw [hdec.2.1]; exact h1_lt
    · dsimp only [evalDelta625]; rw [hdec.2.2.1, h625]
    · dsimp only [evalDelta625]; rw [hdec.1, hbp _ _ _ _ 1 (by omega)]
      simp only [if_neg (by omega : (1 : ℕ) ≠ 0), ↓reduceIte, h625]; exact hb2.2
    · dsimp only [evalDelta625]; rw [hdec.2.2.1]; right; omega
    · dsimp only [evalDelta625]; rw [hdec.2.2.1]; exact h2_lt
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.1, h625]
    · dsimp only [evalDelta625]; rw [hdec.1, hbp _ _ _ _ 2 (by omega)]
      simp only [if_neg (by omega : (2 : ℕ) ≠ 0), if_neg (by omega : (2 : ℕ) ≠ 1),
        ↓reduceIte, h625]; exact hb3.2
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.1]; right; omega
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.1]; exact h3_lt
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.2, h625]
    · dsimp only [evalDelta625]; rw [hdec.1, hbp _ _ _ _ 3 (by omega)]
      simp only [if_neg (by omega : (3 : ℕ) ≠ 0), if_neg (by omega : (3 : ℕ) ≠ 1),
        if_neg (by omega : (3 : ℕ) ≠ 2), h625]; exact hb4.2
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.2]; right; omega
    · dsimp only [evalDelta625]; rw [hdec.2.2.2.2]; exact h4_lt
  · rw [one_mul, hb1.1, hb2.1, hb3.1, hb4.1]; rfl

private lemma exists_delta_625_S (r_low v : ℕ) (hr : r_low < 625) (hno4 : has4 r_low = false)
    (hv : v < 16) :
    ∃ delta code, PreProp 4 r_low delta code ∧ sMask.testBit code = true ∧
      B ((r_low + 1 * delta) % 625) + B ((r_low + 2 * delta) % 625) +
      B ((r_low + 3 * delta) % 625) + B ((r_low + 4 * delta) % 625) = v := by
  rcases exists_fromBase4 4 r_low hr hno4 with ⟨idx4, hidx4, rfl⟩
  have hchk := (all16_iff _).mp ((all256_iff _).mp baseS_ok_dec idx4 hidx4) v hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hd625, hsum_sv⟩, hs⟩
  set w := get16 baseS idx4
  set d := (w >>> (10 * v)) &&& 1023
  rcases preProp_of_evalDelta625 (fromBase4 idx4 4) d hr hd625 with ⟨hpre, hsum⟩
  exact ⟨d, (evalDelta625 (fromBase4 idx4 4) d).2, hpre, hs, hsum.trans hsum_sv⟩

private lemma exists_delta_625_Pre (r_low sv : ℕ) (hr : r_low < 625) (hno4 : has4 r_low = false)
    (hsv : sv < 15) :
    ∃ nidx < 40, ∀ code ∈ nodes.getD nidx [],
      ∃ delta < 625, PreProp 4 r_low delta code ∧
        B ((r_low + 1 * delta) % 625) + B ((r_low + 2 * delta) % 625) +
        B ((r_low + 3 * delta) % 625) + B ((r_low + 4 * delta) % 625) = sv := by
  rcases exists_fromBase4 4 r_low hr hno4 with ⟨idx4, hidx4, rfl⟩
  have hchk := (all15_iff _).mp ((all256_iff _).mp basePre_ok_dec idx4 hidx4) sv hsv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hnidx, hlist⟩
  set w_idx := get16 basePreIdx idx4
  set nidx := (w_idx >>> (6 * sv)) &&& 63
  set w_ds := get16 basePreDs (idx4 * 15 + sv)
  refine ⟨nidx, hnidx, ?_⟩
  have hmem_check : ∀ (L : List ℕ) (k : ℕ),
      checkBasePreList (fromBase4 idx4 4) sv w_ds L k = true →
      ∀ code ∈ L, ∃ delta < 625, PreProp 4 (fromBase4 idx4 4) delta code ∧
        B ((fromBase4 idx4 4 + 1 * delta) % 625) + B ((fromBase4 idx4 4 + 2 * delta) % 625) +
        B ((fromBase4 idx4 4 + 3 * delta) % 625) + B ((fromBase4 idx4 4 + 4 * delta) % 625) = sv := by
    intro L
    induction L with
    | nil => intro _ _ _ hc; simp at hc
    | cons hd tl ih =>
      intro k hchk_l code hmem
      simp only [checkBasePreList, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk_l
      rcases List.mem_cons.mp hmem with rfl | htl
      · rcases hchk_l.1 with ⟨⟨hd625, hsum_sv⟩, henc_eq⟩
        set d := (w_ds >>> (10 * k)) &&& 1023
        rcases preProp_of_evalDelta625 (fromBase4 idx4 4) d hr hd625 with ⟨hpre, hsum⟩
        rw [henc_eq] at hpre
        exact ⟨d, hd625, hpre, hsum.trans hsum_sv⟩
      · exact ih (k + 1) hchk_l.2 code htl
  exact hmem_check (nodes.getD nidx []) 0 hlist

private lemma exists_delta (p r0 v : ℕ) (hr0 : r0 < 5 ^ p) (hno4 : has4 r0 = false)
    (hv : v < c (p + 1)) :
    ∃ delta < 5 ^ p,
      (∀ r ∈ ([1, 2, 3, 4] : List ℕ),
        (r0 + r * delta) / 5 ^ p < r ∨ has4 ((r0 + r * delta) % 5 ^ p) = true) ∧
      B ((r0 + 1 * delta) % 5 ^ p) + B ((r0 + 2 * delta) % 5 ^ p) +
      B ((r0 + 3 * delta) % 5 ^ p) + B ((r0 + 4 * delta) % 5 ^ p) = v := by
  by_cases hp4 : p < 4
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · have hr00 : r0 = 0 := by simpa using hr0
      have hv0 : v = 0 := by
        have hc1 : c (0 + 1) = 1 := by unfold c; norm_num
        rw [hc1] at hv; omega
      subst hr00; subst hv0
      refine ⟨0, by omega, ?_, ?_⟩
      · intro r hr; left
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      · simp [B, has4]
    · rcases exists_fromBase4 1 r0 hr0 hno4 with ⟨idx, hidx, rfl⟩
      have hv2 : v < 2 := by
        have hc2 : c (1 + 1) = 2 := by unfold c; norm_num
        rw [hc2] at hv; omega
      have hchk := (all4_iff _).mp ((all4_iff _).mp baseP1_ok_dec idx hidx) v (by omega)
      simp only [show ¬(2 ≤ v) from by omega, decide_false, checkSmallBase, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hsum⟩
      set d := (baseP1.getD idx 0 >>> (8 * v)) &&& 255
      have hb1 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 1 + d) (by omega)) (by omega : 5 ^ 1 < 625))
      have hb2 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 1 + 2 * d) (by omega)) (by omega : 5 ^ 1 < 625))
      have hb3 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 1 + 3 * d) (by omega)) (by omega : 5 ^ 1 < 625))
      have hb4 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 1 + 4 * d) (by omega)) (by omega : 5 ^ 1 < 625))
      refine ⟨d, hd, ?_, ?_⟩
      · intro r hr
        rcases (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; exact hr) with rfl | rfl | rfl | rfl
        · simp only [one_mul]
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · right; rw [hb1.2]; exact decide_eq_true h1
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; rw [hb2.2]; exact decide_eq_true h2
        · rcases h3 with h3 | h3
          · exact Or.inl h3
          · right; rw [hb3.2]; exact decide_eq_true h3
        · rcases h4 with h4 | h4
          · exact Or.inl h4
          · right; rw [hb4.2]; exact decide_eq_true h4
      · rw [one_mul, hb1.1, hb2.1, hb3.1, hb4.1]; exact hsum
    · rcases exists_fromBase4 2 r0 hr0 hno4 with ⟨idx, hidx, rfl⟩
      have hv4 : v < 4 := by
        have hc3 : c (2 + 1) = 4 := by unfold c; norm_num
        rw [hc3] at hv; omega
      have hchk := (all4_iff _).mp ((all16_iff _).mp baseP2_ok_dec idx hidx) v hv4
      simp only [checkSmallBase, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hsum⟩
      set d := (baseP2.getD idx 0 >>> (8 * v)) &&& 255
      have hb1 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 2 + d) (by omega)) (by omega : 5 ^ 2 < 625))
      have hb2 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 2 + 2 * d) (by omega)) (by omega : 5 ^ 2 < 625))
      have hb3 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 2 + 3 * d) (by omega)) (by omega : 5 ^ 2 < 625))
      have hb4 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 2 + 4 * d) (by omega)) (by omega : 5 ^ 2 < 625))
      refine ⟨d, hd, ?_, ?_⟩
      · intro r hr
        rcases (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; exact hr) with rfl | rfl | rfl | rfl
        · simp only [one_mul]
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · right; rw [hb1.2]; exact decide_eq_true h1
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; rw [hb2.2]; exact decide_eq_true h2
        · rcases h3 with h3 | h3
          · exact Or.inl h3
          · right; rw [hb3.2]; exact decide_eq_true h3
        · rcases h4 with h4 | h4
          · exact Or.inl h4
          · right; rw [hb4.2]; exact decide_eq_true h4
      · rw [one_mul, hb1.1, hb2.1, hb3.1, hb4.1]; exact hsum
    · rcases exists_fromBase4 3 r0 hr0 hno4 with ⟨idx, hidx, rfl⟩
      have hv8 : v < 8 := by
        have hc4 : c (3 + 1) = 8 := by unfold c; norm_num
        rw [hc4] at hv; omega
      have hchk := (all4_iff _).mp ((all4_iff _).mp ((all64_iff _).mp baseP3_ok_dec idx hidx)
        (v / 4) (by omega)) (v % 4) (by omega)
      rw [show 4 * (v / 4) + v % 4 = v by omega] at hchk
      simp only [show ¬(8 ≤ v) from by omega, decide_false, Bool.false_or, checkSmallBase,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, hsum⟩
      set d := (get16 baseP3 idx >>> (8 * v)) &&& 255
      have hb1 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 3 + d) (by omega)) (by omega : 5 ^ 3 < 625))
      have hb2 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 3 + 2 * d) (by omega)) (by omega : 5 ^ 3 < 625))
      have hb3 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 3 + 3 * d) (by omega)) (by omega : 5 ^ 3 < 625))
      have hb4 := B_eq_g625 (Nat.lt_trans (Nat.mod_lt (fromBase4 idx 3 + 4 * d) (by omega)) (by omega : 5 ^ 3 < 625))
      refine ⟨d, hd, ?_, ?_⟩
      · intro r hr
        rcases (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; exact hr) with rfl | rfl | rfl | rfl
        · simp only [one_mul]
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · right; rw [hb1.2]; exact decide_eq_true h1
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; rw [hb2.2]; exact decide_eq_true h2
        · rcases h3 with h3 | h3
          · exact Or.inl h3
          · right; rw [hb3.2]; exact decide_eq_true h3
        · rcases h4 with h4 | h4
          · exact Or.inl h4
          · right; rw [hb4.2]; exact decide_eq_true h4
      · rw [one_mul, hb1.1, hb2.1, hb3.1, hb4.1]; exact hsum
  · have hp_ge4 : 4 ≤ p := by omega
    let r_low := r0 % 625
    let r_hi := r0 / 625
    have h625 : 5 ^ 4 = 625 := by norm_num
    have hr_low_lt : r_low < 625 := Nat.mod_lt _ (by omega)
    have hr0_split : r_hi * 625 + r_low = r0 := by
      dsimp only [r_hi, r_low]; rw [mul_comm]; exact Nat.div_add_mod r0 625
    have hr_low_no4 : has4 r_low = false := by
      by_cases hz : r0 = 0
      · simp [r_low, hz, has4]
      · have h := has4_mul_pow_add 4 r_hi r_low hr_low_lt
        rw [h625, hr0_split, hno4] at h
        have := Bool.or_eq_false_iff.mp h.symm
        exact this.1
    have hr_hi_no4 : has4 r_hi = false := by
      have h := has4_mul_pow_add 4 r_hi r_low hr_low_lt
      rw [h625, hr0_split, hno4] at h
      have := Bool.or_eq_false_iff.mp h.symm
      exact this.2
    have hr_hi_lt : r_hi < 5 ^ (p - 4) := by
      have hpow : 5 ^ p = 5 ^ (p - 4) * 625 := by
        rw [← h625, ← pow_add]; congr 1; omega
      omega
    by_cases hv16 : v < 16
    · rcases exists_delta_625_S r_low v hr_low_lt hr_low_no4 hv16 with
        ⟨delta_low, code, hpre, hs, hsum_low⟩
      rcases lift_S (p - 4) 4 r_low delta_low code hr_low_lt hr_low_no4 hpre hs r_hi hr_hi_lt
        hr_hi_no4 with ⟨delta', hdelta'_lt, hcond', hB'⟩
      have hp_eq : 4 + (p - 4) = p := by omega
      rw [h625, hr0_split] at hcond' hB'
      rw [hp_eq] at hdelta'_lt hcond' hB'
      refine ⟨delta', hdelta'_lt, hcond', ?_⟩
      rw [hB' 1 (by simp), hB' 2 (by simp), hB' 3 (by simp), hB' 4 (by simp), ← h625]
      exact hsum_low
    · have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp4eq : p = 4 := by omega
        subst hp4eq; unfold c at hv; norm_num at hv; omega
      have hcp1 : c (p + 1) = 15 * (p + 1) - 59 := by
        rcases c_cases (p + 1) with ⟨_, _⟩ | ⟨_, eq⟩ <;> omega
      let k := (v - 16) / 15 + 4
      let c_rem := (v - 16) % 15
      have hk_ge4 : 4 ≤ k := by omega
      have hk_lt_p : k < p := by omega
      have hc_rem_lt : c_rem < 15 := Nat.mod_lt _ (by omega)
      have hv_eq : c_rem + c (4 + 1 + (k - 4)) = v := by
        have hidx : 4 + 1 + (k - 4) = k + 1 := by omega
        rw [hidx]
        rcases c_cases (k + 1) with ⟨hk5, eq⟩ | ⟨hk6, eq⟩
        · have hk4 : k = 4 := by omega
          rw [hk4] at eq ⊢; rw [eq]; omega
        · rw [eq]; omega
      rcases exists_delta_625_Pre r_low c_rem hr_low_lt hr_low_no4 hc_rem_lt with
        ⟨nidx, hnidx, hnode⟩
      let k_steps := k - 4
      let m_steps := p - (k + 1)
      have hpow_idx : k_steps + 1 + m_steps = p - 4 := by omega
      have hp_idx : 4 + k_steps + 1 + m_steps = p := by omega
      have hr_hi_lt' : r_hi < 5 ^ (k_steps + 1 + m_steps) := by rw [hpow_idx]; exact hr_hi_lt
      rcases lift_Pre k_steps m_steps nidx 4 r_low c_rem (by omega) hnidx hr_low_lt hr_low_no4
        (by rw [h625]; exact hnode) r_hi hr_hi_lt' hr_hi_no4 with ⟨delta', hdelta'_lt, hcond', hsum'⟩
      rw [h625, hr0_split, hp_idx] at hcond' hsum'
      rw [hp_idx] at hdelta'_lt
      refine ⟨delta', hdelta'_lt, hcond', ?_⟩
      rw [hsum', hv_eq]

-- Section 4: d0_above and minimality
private def d0_above : ℕ → ℕ
  | 0 => 0
  | m + 1 => 5 * d0_above ((m + 1) / 5) + if (m + 1) % 5 = 4 then 1 else 0

private lemma d0_above_step {m : ℕ} (hm : 0 < m) :
    d0_above m = 5 * d0_above (m / 5) + if m % 5 = 4 then 1 else 0 := by
  cases m with
  | zero => omega
  | succ k => rw [d0_above.eq_2]

private lemma d0_above_spec (m : ℕ) :
    4 * d0_above m ≤ m ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → has4 (m - r * d0_above m) = false) ∧
    (m % 5 = 4 → 1 ≤ d0_above m ∧
      ∀ r cr : ℕ, 1 ≤ r → r ≤ 4 → cr < r → has4 (m - r * d0_above m + cr) = false) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      refine ⟨by simp [d0_above], fun r _ _ => by simp [d0_above, has4], fun h => by omega⟩
    | succ k =>
      have hm_pos : 0 < k + 1 := Nat.succ_pos k
      rcases ih ((k + 1) / 5) (Nat.div_lt_self hm_pos (by decide)) with ⟨hle, hno4, _⟩
      rw [d0_above_step hm_pos]
      set q := (k + 1) / 5
      set rem := (k + 1) % 5
      have hsplit : k + 1 = 5 * q + rem := (Nat.div_add_mod (k + 1) 5).symm
      by_cases h4 : rem = 4
      · have hdig : (if rem = 4 then 1 else 0) = 1 := if_pos h4
        rw [hdig]
        have h4le : 4 * (5 * d0_above q + 1) ≤ k + 1 := by omega
        refine ⟨h4le, ?_, ?_⟩
        · intro r hr1 hr4
          have hsub : k + 1 - r * (5 * d0_above q + 1) = 5 * (q - r * d0_above q) + (4 - r) := by
            have hru : r * d0_above q ≤ q := calc
              r * d0_above q ≤ 4 * d0_above q := Nat.mul_le_mul_right _ hr4
              _ ≤ q := hle
            have hmul : 5 * (q - r * d0_above q) = 5 * q - 5 * (r * d0_above q) := Nat.mul_sub_left_distrib _ _ _
            have hmul2 : r * (5 * d0_above q + 1) = 5 * (r * d0_above q) + r := by ring
            have h5le : 5 * (r * d0_above q) ≤ 5 * q := by omega
            omega
          rw [hsub]
          by_cases hz : 5 * (q - r * d0_above q) + (4 - r) = 0
          · simp [hz, has4]
          · rw [has4_step (Nat.pos_of_ne_zero hz),
              show (5 * (q - r * d0_above q) + (4 - r)) % 5 = 4 - r by omega,
              show (5 * (q - r * d0_above q) + (4 - r)) / 5 = q - r * d0_above q by omega,
              show ((4 - r == 4) = false) from beq_false_of_ne (by omega),
              Bool.false_or]
            exact hno4 r hr1 hr4
        · intro _
          refine ⟨by omega, fun r cr hr1 hr4 hcr => ?_⟩
          have hsub : k + 1 - r * (5 * d0_above q + 1) + cr =
              5 * (q - r * d0_above q) + (4 - r + cr) := by
            have hru : r * d0_above q ≤ q := calc
              r * d0_above q ≤ 4 * d0_above q := Nat.mul_le_mul_right _ hr4
              _ ≤ q := hle
            have hmul : 5 * (q - r * d0_above q) = 5 * q - 5 * (r * d0_above q) := Nat.mul_sub_left_distrib _ _ _
            have hmul2 : r * (5 * d0_above q + 1) = 5 * (r * d0_above q) + r := by ring
            have h5le : 5 * (r * d0_above q) ≤ 5 * q := by omega
            omega
          rw [hsub]
          by_cases hz : 5 * (q - r * d0_above q) + (4 - r + cr) = 0
          · simp [hz, has4]
          · rw [has4_step (Nat.pos_of_ne_zero hz),
              show (5 * (q - r * d0_above q) + (4 - r + cr)) % 5 = 4 - r + cr by omega,
              show (5 * (q - r * d0_above q) + (4 - r + cr)) / 5 = q - r * d0_above q by omega,
              show ((4 - r + cr == 4) = false) from beq_false_of_ne (by omega),
              Bool.false_or]
            exact hno4 r hr1 hr4
      · have hdig : (if rem = 4 then 1 else 0) = 0 := if_neg h4
        rw [hdig, add_zero]
        have h4le : 4 * (5 * d0_above q) ≤ k + 1 := by omega
        refine ⟨h4le, ?_, fun h4' => absurd h4' h4⟩
        intro r hr1 hr4
        have hsub : k + 1 - r * (5 * d0_above q) = 5 * (q - r * d0_above q) + rem := by
          have hru : r * d0_above q ≤ q := calc
            r * d0_above q ≤ 4 * d0_above q := Nat.mul_le_mul_right _ hr4
            _ ≤ q := hle
          have hmul : 5 * (q - r * d0_above q) = 5 * q - 5 * (r * d0_above q) := Nat.mul_sub_left_distrib _ _ _
          have hmul2 : r * (5 * d0_above q) = 5 * (r * d0_above q) := by ring
          have h5le : 5 * (r * d0_above q) ≤ 5 * q := by omega
          omega
        rw [hsub]
        by_cases hz : 5 * (q - r * d0_above q) + rem = 0
        · simp [hz, has4]
        · rw [has4_step (Nat.pos_of_ne_zero hz),
            show (5 * (q - r * d0_above q) + rem) % 5 = rem by omega,
            show (5 * (q - r * d0_above q) + rem) / 5 = q - r * d0_above q by omega,
            show ((rem == 4) = false) from beq_false_of_ne h4,
            Bool.false_or]
          exact hno4 r hr1 hr4

private lemma exists_d_of_lt_B {n v : ℕ} (hn4 : has4 n = true) (hv : v < B n) :
    ∃ d : ℕ, 1 ≤ d ∧ 4 * d ≤ n ∧
      B (n - 4 * d) + B (n - 3 * d) + B (n - 2 * d) + B (n - d) = v := by
  let p := pos4 n
  let q := n / 5 ^ p
  let r0 := n % 5 ^ p
  have hpow_pos : 0 < 5 ^ p := Nat.pow_pos (by omega)
  have hr0_lt : r0 < 5 ^ p := Nat.mod_lt n hpow_pos
  have hqn : q * 5 ^ p + r0 = n := by
    dsimp only [q, r0]; rw [mul_comm]; exact Nat.div_add_mod n (5 ^ p)
  have hpos_split : ∀ t m r, r < 5 ^ t → has4 (m * 5 ^ t + r) = true →
      pos4 (m * 5 ^ t + r) = t → has4 r = false ∧ m % 5 = 4 := by
    intro t
    induction t with
    | zero =>
      intro m r hr h4 hp
      have hr0' : r = 0 := by simpa using hr
      subst hr0'
      simp only [pow_zero, mul_one, add_zero] at h4 hp
      have hm_pos : 0 < m := by cases m with | zero => simp [has4] at h4 | succ _ => omega
      rw [pos4_step hm_pos] at hp
      have hm5 : m % 5 = 4 := by by_contra h; rw [if_neg h] at hp; omega
      exact ⟨by simp [has4], hm5⟩
    | succ t ih =>
      intro m r hr h4 hp
      have htot_pos : 0 < m * 5 ^ (t + 1) + r := by
        cases htot : m * 5 ^ (t + 1) + r with
        | zero => rw [htot] at h4; simp [has4] at h4
        | succ _ => omega
      have hpow : 5 ^ (t + 1) = 5 * 5 ^ t := by ring
      have hmod : (m * 5 ^ (t + 1) + r) % 5 = r % 5 := by
        rw [hpow, show m * (5 * 5 ^ t) + r = r + 5 * (m * 5 ^ t) by ring, Nat.add_mul_mod_self_left]
      have hdiv : (m * 5 ^ (t + 1) + r) / 5 = m * 5 ^ t + r / 5 := by
        rw [hpow, show m * (5 * 5 ^ t) + r = r + 5 * (m * 5 ^ t) by ring,
          Nat.add_mul_div_left _ _ (by omega), add_comm]
      rw [pos4_step htot_pos, hmod, hdiv] at hp
      have hr5 : r % 5 ≠ 4 := by
        intro hr4; rw [if_pos hr4] at hp; omega
      rw [if_neg hr5] at hp
      have hdiv_has4 : has4 (m * 5 ^ t + r / 5) = true := by
        rw [has4_step htot_pos, hmod, hdiv, show (r % 5 == 4) = false from beq_false_of_ne hr5,
          Bool.false_or] at h4
        exact h4
      rcases ih m (r / 5) (by rw [hpow] at hr; omega) hdiv_has4 (by omega) with ⟨hr_div_no4, hm5⟩
      have hr_no4 : has4 r = false := by
        by_cases hr0' : r = 0
        · subst hr0'; simp [has4]
        · rw [has4_step (Nat.pos_of_ne_zero hr0'),
            show (r % 5 == 4) = false from beq_false_of_ne hr5, Bool.false_or]
          exact hr_div_no4
      exact ⟨hr_no4, hm5⟩
  have hn_pos4 : pos4 (q * 5 ^ p + r0) = p := by rw [hqn]
  have hn_has4 : has4 (q * 5 ^ p + r0) = true := by rw [hqn]; exact hn4
  rcases hpos_split p q r0 hr0_lt hn_has4 hn_pos4 with ⟨hr0_no4, hq5⟩
  have hBn : B n = c (p + 1) := by rw [B, if_pos hn4]
  rw [hBn] at hv
  rcases exists_delta p r0 v hr0_lt hr0_no4 hv with ⟨delta, hdelta_lt, hcond, hsum⟩
  rcases d0_above_spec q with ⟨hd0_le, _, hd0_4⟩
  rcases hd0_4 hq5 with ⟨hd0_pos, hd0_add⟩
  let d := d0_above q * 5 ^ p - delta
  have hd_pos : 1 ≤ d := by
    have : 5 ^ p ≤ d0_above q * 5 ^ p := Nat.le_mul_of_pos_left _ hd0_pos
    dsimp only [d]; omega
  have h4d_le : 4 * d ≤ n := by
    have h1 : 4 * (d0_above q * 5 ^ p) ≤ q * 5 ^ p := calc
      4 * (d0_above q * 5 ^ p) = 4 * d0_above q * 5 ^ p := by ring
      _ ≤ q * 5 ^ p := Nat.mul_le_mul_right _ hd0_le
    have h2 : d ≤ d0_above q * 5 ^ p := Nat.sub_le _ _
    omega
  refine ⟨d, hd_pos, h4d_le, ?_⟩
  have hB_r : ∀ r ∈ ([1, 2, 3, 4] : List ℕ), B (n - r * d) = B ((r0 + r * delta) % 5 ^ p) := by
    intro r hr
    have hr_bounds : 1 ≤ r ∧ r ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    have hq_sub : r * d0_above q ≤ q := calc
      r * d0_above q ≤ 4 * d0_above q := Nat.mul_le_mul_right _ hr_bounds.2
      _ ≤ q := hd0_le
    have hpow_le : r * delta ≤ r * (d0_above q * 5 ^ p) := by
      apply Nat.mul_le_mul_left
      exact le_trans hdelta_lt.le (Nat.le_mul_of_pos_left _ hd0_pos)
    have hr_d : r * d = r * d0_above q * 5 ^ p - r * delta := by
      dsimp only [d]; rw [Nat.mul_sub_left_distrib]; ring_nf
    have hn_sub : n - r * d = (q - r * d0_above q) * 5 ^ p + (r0 + r * delta) := by
      rw [hr_d, ← hqn]
      have h1 : r * d0_above q * 5 ^ p ≤ q * 5 ^ p := Nat.mul_le_mul_right _ hq_sub
      have h2 : (q - r * d0_above q) * 5 ^ p = q * 5 ^ p - r * d0_above q * 5 ^ p :=
        Nat.sub_mul q (r * d0_above q) (5 ^ p)
      have h3 : r * d0_above q * 5 ^ p = r * (d0_above q * 5 ^ p) := by ring
      omega
    have hsplit_rem : r0 + r * delta = ((r0 + r * delta) / 5 ^ p) * 5 ^ p + (r0 + r * delta) % 5 ^ p := by
      rw [Nat.mul_comm _ (5 ^ p)]
      exact (Nat.div_add_mod (r0 + r * delta) (5 ^ p)).symm
    rw [hn_sub, hsplit_rem]
    have hregroup : (q - r * d0_above q) * 5 ^ p +
        (((r0 + r * delta) / 5 ^ p) * 5 ^ p + (r0 + r * delta) % 5 ^ p) =
        (q - r * d0_above q + (r0 + r * delta) / 5 ^ p) * 5 ^ p + (r0 + r * delta) % 5 ^ p := by
      ring
    rw [hregroup, B_mul_pow_add p _ _ (Nat.mod_lt _ hpow_pos)]
    rcases hcond r hr with hcr_lt | hrem_has4
    · have hhi_no4 : has4 (q - r * d0_above q + (r0 + r * delta) / 5 ^ p) = false :=
        hd0_add r ((r0 + r * delta) / 5 ^ p) hr_bounds.1 hr_bounds.2 hcr_lt
      by_cases hrem4 : has4 ((r0 + r * delta) % 5 ^ p) = true
      · simp [hrem4]
      · have hrem4f : has4 ((r0 + r * delta) % 5 ^ p) = false := Bool.eq_false_iff.mpr hrem4
        simp [B, hrem4f, hhi_no4]
    · simp [hrem_has4]
  have hB1 := hB_r 1 (by simp)
  rw [one_mul] at hB1
  rw [hB_r 4 (by simp), hB_r 3 (by simp), hB_r 2 (by simp), hB1]
  linarith [hsum]

-- Section 6: Main induction and gen j equivalence
private lemma terms_spec (n : ℕ) :
    (terms n).length = n + 1 ∧ ∀ i ≤ n, (terms n).getD i 0 = a i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with
      rfl | rfl | rfl | rfl | hn4
    · refine ⟨rfl, fun i hi => by rcases Nat.le_zero.mp hi with rfl; rfl⟩
    · refine ⟨rfl, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    · refine ⟨rfl, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    · refine ⟨rfl, fun i hi => ?_⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rcases ih (m + 3) (by omega) with ⟨hlen, hget⟩
      have hlen' : (terms (m + 4)).length = m + 5 := by
        rw [terms]; simp [hlen]
      refine ⟨hlen', fun i hi => ?_⟩
      rw [terms]
      by_cases him : i ≤ m + 3
      · rw [list_getD_append_left _ _ _ (by omega)]
        exact hget i him
      · have hieq : i = m + 4 := by omega
        subst hieq
        rw [a, terms]

private lemma a_eq_B (n : ℕ) : a n = B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with
      rfl | rfl | rfl | rfl | hn4
    · simp [a, terms, B, has4]
    · have h1 := B_eq_g625 (by omega : 1 < 625)
      simp only [g625] at h1
      rw [a, terms]; simp [List.getD, h1.1]
    · have h2 := B_eq_g625 (by omega : 2 < 625)
      simp only [g625] at h2
      rw [a, terms]; simp [List.getD, h2.1]
    · have h3 := B_eq_g625 (by omega : 3 < 625)
      simp only [g625] at h3
      rw [a, terms]; simp [List.getD, h3.1]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have ha_eq : a (m + 4) = next (m + 4) (terms (m + 3)) := by
        have hlen := (terms_spec (m + 3)).1
        rw [a, terms, list_getD_append_right _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      have hterm_eq : ∀ k < m + 4, (terms (m + 3)).getD k 0 = B k := fun k hk => by
        rw [(terms_spec (m + 3)).2 k (by omega)]
        exact ih k hk
      let S_next := {v | ∀ d : ℕ, 1 ≤ d → 4 * d ≤ m + 4 →
        (terms (m + 3)).getD (m + 4 - 4 * d) 0 + (terms (m + 3)).getD (m + 4 - 3 * d) 0 +
        (terms (m + 3)).getD (m + 4 - 2 * d) 0 + (terms (m + 3)).getD (m + 4 - d) 0 ≠ v}
      have hB_in : B (m + 4) ∈ S_next := by
        intro d hd h4d
        rw [hterm_eq _ (by omega), hterm_eq _ (by omega),
          hterm_eq _ (by omega), hterm_eq _ (by omega)]
        exact no_ap_B hd h4d
      have hB_lb : ∀ v ∈ S_next, B (m + 4) ≤ v := by
        intro v hv
        by_contra hlt
        have hv_lt : v < B (m + 4) := by omega
        have hn_has4 : has4 (m + 4) = true := by
          by_contra h
          have hf : has4 (m + 4) = false := Bool.eq_false_iff.mpr h
          rw [B, if_neg (by simp [hf])] at hv_lt
          omega
        rcases exists_d_of_lt_B hn_has4 hv_lt with ⟨d, hd, h4d, hsum⟩
        apply hv d hd h4d
        rw [hterm_eq _ (by omega), hterm_eq _ (by omega),
          hterm_eq _ (by omega), hterm_eq _ (by omega)]
        exact hsum
      rw [ha_eq]
      unfold next
      exact le_antisymm (Nat.sInf_le hB_in) (hB_lb _ (Nat.sInf_mem ⟨_, hB_in⟩))

private lemma gen_spec (j : ℕ) :
    (gen j).length = 5 ^ j ∧ ∀ n < 5 ^ j, (gen j).getD n 0 = B n := by
  induction j with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    have hn0 : n = 0 := by omega
    subst hn0
    simp [gen, B, has4]
  | succ j ih =>
    rcases ih with ⟨hlen, hget⟩
    have hlen_map : ((gen j).map fun v => if v = 0 then A051039 (j + 1) else v).length = 5 ^ j := by
      simp [hlen]
    have hlen1 : (gen (j + 1)).length = 5 ^ (j + 1) := by
      rw [gen]
      simp [hlen, hlen_map]
      ring
    refine ⟨hlen1, fun n hn => ?_⟩
    rw [gen]
    have hpow : 5 ^ (j + 1) = 5 * 5 ^ j := by ring
    let q := n / 5 ^ j
    let r := n % 5 ^ j
    have hpow_pos : 0 < 5 ^ j := Nat.pow_pos (by omega)
    have hr_lt : r < 5 ^ j := Nat.mod_lt _ hpow_pos
    have hqn : q * 5 ^ j + r = n := by
      dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod n (5 ^ j)
    have hq_lt : q < 5 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hn)
    have hget_sub : (gen j).getD r 0 = B r := hget r hr_lt
    by_cases hq4 : q < 4
    · have hq_no4 : has4 q = false := by
        cases hq : q with
        | zero => simp [has4]
        | succ u =>
          have hq_ne4 : q ≠ 4 := by omega
          rw [has4_step (by omega), show (u + 1) % 5 = q by omega, show (u + 1) / 5 = 0 by omega,
            show (q == 4) = false from beq_false_of_ne hq_ne4]
          simp [has4]
      have hB_eq : B n = B r := by
        rw [← hqn, B_mul_pow_add j q r hr_lt]
        by_cases hr4 : has4 r = true
        · simp [hr4]
        · have hr4f : has4 r = false := Bool.eq_false_iff.mpr hr4
          simp [B, hr4f, hq_no4]
      rw [hB_eq, ← hget_sub]
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
        rcases h : q with _ | _ | _ | _ | k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; rw [h] at hq4; omega
      rcases hq_cases with hq0 | hq1 | hq2 | hq3
      · rw [hq0, zero_mul, zero_add] at hqn
        have hn_lt : n < 5 ^ j := by omega
        have hr_eq : r = n := hqn
        rw [hr_eq]
        rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega)]
      · rw [hq1, one_mul] at hqn
        have hn_ge : 5 ^ j ≤ n := by omega
        have hn_lt : n < 2 * 5 ^ j := by omega
        have hr_eq : n - 5 ^ j = r := by omega
        rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_right _ _ _ (by simp [hlen]; omega), hlen, hr_eq]
      · rw [hq2] at hqn
        have hn_ge : 2 * 5 ^ j ≤ n := by omega
        have hn_lt : n < 3 * 5 ^ j := by omega
        rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_right _ _ _ (by simp [hlen]; omega)]
        simp only [List.length_append, hlen]
        rw [show n - (5 ^ j + 5 ^ j) = r by omega]
      · rw [hq3] at hqn
        have hn_ge : 3 * 5 ^ j ≤ n := by omega
        have hn_lt : n < 4 * 5 ^ j := by omega
        rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_right _ _ _ (by simp [hlen]; omega)]
        simp only [List.length_append, hlen]
        rw [show n - (5 ^ j + 5 ^ j + 5 ^ j) = r by omega]
    · have hq_eq : q = 4 := by omega
      have hqn4 := hqn
      rw [hq_eq] at hqn4
      have hn_ge : 4 * 5 ^ j ≤ n := by omega
      rw [list_getD_append_right _ _ _ (by simp [hlen]; omega)]
      simp only [List.length_append, hlen]
      rw [show n - (5 ^ j + 5 ^ j + 5 ^ j + 5 ^ j) = r by omega]
      have hmap_get : ((gen j).map fun v => if v = 0 then A051039 (j + 1) else v).getD r 0 =
          if (gen j).getD r 0 = 0 then A051039 (j + 1) else (gen j).getD r 0 := by
        have hr_len : r < (gen j).length := by omega
        simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hr_len, Option.map_some,
          Option.getD_some]
      rw [hmap_get, hget_sub, ← hqn, hq_eq, B_mul_pow_add j 4 r hr_lt]
      by_cases hr4 : has4 r = true
      · have hBr_pos : 0 < B r := B_pos_of_has4 hr4
        rw [if_pos hr4, if_neg hBr_pos.ne']
      · have hr4f : has4 r = false := Bool.eq_false_iff.mpr hr4
        have hBr0 : B r = 0 := by simp [B, hr4f]
        have h4_has : has4 4 = true := by
          rw [has4_step (by omega)]; simp
        have h4_pos : pos4 4 = 0 := by
          rw [pos4_step (by omega)]; simp
        rw [if_pos hBr0, if_neg hr4, if_pos h4_has, h4_pos, zero_add,
          A051039_eq (by omega)]

end OMA.S_oeis_a276206.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276206.main := by
  refine ⟨fun n => ?_, fun j n hn => ?_⟩
  · rw [OMA.S_oeis_a276206.Proof.a_eq_B, OMA.S_oeis_a276206.Proof.B_eq_stmt]
  · rw [OMA.S_oeis_a276206.Proof.a_eq_B, (OMA.S_oeis_a276206.Proof.gen_spec j).2 n hn]
