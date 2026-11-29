import OMAStatements.S_mo_420733

-- Problem: Pseudo-Frobenius numbers of Backelin's numerical semigroups (MathOverflow 420733)
-- Proof: an element (r+1)s+i of H must use exactly r+1 generators, which forces i to be a
-- multiple of 3; for each generator g, (r+1)s+i+g has an explicit representation.

namespace OMA.P420733

open OMA.S_mo_420733

theorem H_add {n r : ℕ} {x y : ℤ} (hx : x ∈ H n r) (hy : y ∈ H n r) : x + y ∈ H n r := by
  obtain ⟨a, b, c, d, rfl⟩ := hx
  obtain ⟨a', b', c', d', rfl⟩ := hy
  exact ⟨a + a', b + b', c + c', d + d', by push_cast; ring⟩

theorem H_of_int {n r : ℕ} {x a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x = a * sB n r + b * (sB n r + 3) + c * (sB n r + 3 * n + 1) +
      d * (sB n r + 3 * n + 2)) : x ∈ H n r :=
  ⟨a.toNat, b.toNat, c.toNat, d.toNat, by
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg hc,
      Int.toNat_of_nonneg hd]
    exact h⟩

theorem H_split {n r : ℕ} {h : ℤ} (hh : h ∈ H n r) (h0 : h ≠ 0) :
    (h - sB n r ∈ H n r) ∨ (h - (sB n r + 3) ∈ H n r) ∨ (h - (sB n r + 3 * n + 1) ∈ H n r) ∨
      (h - (sB n r + 3 * n + 2) ∈ H n r) := by
  obtain ⟨a, b, c, d, rfl⟩ := hh
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · rcases Nat.eq_zero_or_pos c with hc | hc
      · rcases Nat.eq_zero_or_pos d with hd | hd
        · exact absurd (by subst ha hb hc hd; simp) h0
        · refine Or.inr (Or.inr (Or.inr ⟨a, b, c, d - 1, ?_⟩))
          rw [Nat.cast_sub hd]; push_cast; ring
      · refine Or.inr (Or.inr (Or.inl ⟨a, b, c - 1, d, ?_⟩))
        rw [Nat.cast_sub hc]; push_cast; ring
    · refine Or.inr (Or.inl ⟨a, b - 1, c, d, ?_⟩)
      rw [Nat.cast_sub hb]; push_cast; ring
  · refine Or.inl ⟨a - 1, b, c, d, ?_⟩
    rw [Nat.cast_sub ha]; push_cast; ring

theorem not_mem (n r : ℕ) (hn2 : 2 ≤ n) (hr : 3 * n + 2 ≤ r) (i : ℤ) (hi1 : -2 ≤ i) (hi2 : i ≤ 3 * n - 1)
    (hi3 : ¬ (3 : ℤ) ∣ i) : ((r : ℤ) + 1) * sB n r + i ∉ H n r := by
  rintro ⟨a, b, c, d, h⟩
  unfold sB at h
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hc : (0 : ℤ) ≤ c := by positivity
  have hd : (0 : ℤ) ≤ d := by positivity
  have hn : (0 : ℤ) ≤ n := by positivity
  have hrz : (3 * n + 2 : ℤ) ≤ r := by exact_mod_cast hr
  set k : ℤ := (a : ℤ) + b + c + d with hk
  set S : ℤ := (r : ℤ) * (3 * n + 2) + 3 with hS
  set T : ℤ := 3 * (b : ℤ) + (3 * n + 1) * c + (3 * n + 2) * d with hT
  have hmain : ((r : ℤ) + 1) * S + i = k * S + T := by
    rw [h, hk, hT]; ring
  have hT0 : 0 ≤ T := by positivity
  have hTk : T ≤ (3 * n + 2) * k := by
    rw [hT, hk]
    have hn1 : (0 : ℤ) ≤ (n : ℤ) - 1 := by have := hn2; omega
    nlinarith [mul_nonneg hn ha, mul_nonneg hn1 hb, mul_nonneg hn hc, mul_nonneg hn hd]
  have hSpos : (3 * n + 2 : ℤ) * r + 3 = S := by rw [hS]; ring
  rcases lt_trichotomy k (r + 1) with hlt | heq | hgt
  · have hkr : k ≤ r := by omega
    have h1 : (3 * n + 2) * k ≤ (3 * n + 2) * (r : ℤ) :=
      mul_le_mul_of_nonneg_left hkr (by positivity)
    have h2 : S ≤ ((r : ℤ) + 1 - k) * S := by
      have : (1 : ℤ) ≤ (r : ℤ) + 1 - k := by omega
      nlinarith
    nlinarith
  · have hTi : T = i := by rw [heq] at hmain; linarith
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · apply hi3
        refine ⟨b, ?_⟩
        rw [← hTi, hT, hc0, hd0]; push_cast; ring
      · have : (1 : ℤ) ≤ d := by exact_mod_cast hd0
        nlinarith [mul_nonneg hn hc, mul_nonneg (by positivity : (0:ℤ) ≤ 3 * n + 2)
          (by linarith : (0:ℤ) ≤ d - 1)]
    · have : (1 : ℤ) ≤ c := by exact_mod_cast hc0
      nlinarith [mul_nonneg hn hd, mul_nonneg (by positivity : (0:ℤ) ≤ 3 * n + 1)
          (by linarith : (0:ℤ) ≤ c - 1)]
  · have hkr : (r : ℤ) + 2 ≤ k := by omega
    have hS0 : 0 ≤ S := by rw [← hSpos]; positivity
    have h2 : 1 * S ≤ (k - ((r : ℤ) + 1)) * S :=
      mul_le_mul_of_nonneg_right (by omega) hS0
    have hnr : (0 : ℤ) ≤ (n : ℤ) * r := by positivity
    have e : k * S = ((r : ℤ) + 1) * S + (k - ((r : ℤ) + 1)) * S := by ring
    linarith

theorem add_gens (n r : ℕ) (hn2 : 2 ≤ n) (hr : 3 * n + 2 ≤ r) (i : ℤ) (hi1 : -2 ≤ i)
    (hi2 : i ≤ 3 * n - 1) (hi3 : ¬ (3 : ℤ) ∣ i) :
    (((r : ℤ) + 1) * sB n r + i + sB n r ∈ H n r) ∧
    (((r : ℤ) + 1) * sB n r + i + (sB n r + 3) ∈ H n r) ∧
    (((r : ℤ) + 1) * sB n r + i + (sB n r + 3 * n + 1) ∈ H n r) ∧
    (((r : ℤ) + 1) * sB n r + i + (sB n r + 3 * n + 2) ∈ H n r) := by
  have hrz : (3 * n + 2 : ℤ) ≤ r := by exact_mod_cast hr
  have hn2z : (2 : ℤ) ≤ n := by exact_mod_cast hn2
  have hmod : i % 3 = 1 ∨ i % 3 = 2 := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, i = 3 * m + i % 3 := ⟨i / 3, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact H_of_int (a := 0) (b := 0) (c := 3 * n - 1 - i) (d := r - 3 * n + 2 + i)
      le_rfl le_rfl (by omega) (by omega) (by unfold sB; ring)
  · by_cases hle : i ≤ 3 * n - 4
    · exact H_of_int (a := 0) (b := 0) (c := 3 * n - 4 - i) (d := r - 3 * n + 5 + i)
        le_rfl le_rfl (by omega) (by omega) (by unfold sB; ring)
    · have : i = 3 * n - 2 ∨ i = 3 * n - 1 := by omega
      rcases this with h | h
      · exact H_of_int (a := r + 1) (b := 0) (c := 1) (d := 0)
          (by omega) le_rfl (by omega) le_rfl (by subst h; unfold sB; ring)
      · exact H_of_int (a := r + 1) (b := 0) (c := 0) (d := 1)
          (by omega) le_rfl le_rfl (by omega) (by subst h; unfold sB; ring)
  · rcases hmod with h1 | h2
    · rw [h1] at hm
      by_cases hm1 : m = -1
      · exact H_of_int (a := 0) (b := 0) (c := 0) (d := r + 1)
          le_rfl le_rfl le_rfl (by omega) (by rw [hm, hm1]; unfold sB; ring)
      · exact H_of_int (a := r + 1 - m) (b := m) (c := 0) (d := 1)
          (by omega) (by omega) le_rfl (by omega) (by rw [hm]; unfold sB; ring)
    · rw [h2] at hm
      exact H_of_int (a := r + 1 - m - n) (b := m + n + 1) (c := 0) (d := 0)
        (by omega) (by omega) le_rfl le_rfl (by rw [hm]; unfold sB; ring)
  · rcases hmod with h1 | h2
    · rw [h1] at hm
      exact H_of_int (a := r + 1 - m - n) (b := m + n + 1) (c := 0) (d := 0)
        (by omega) (by omega) le_rfl le_rfl (by rw [hm]; unfold sB; ring)
    · rw [h2] at hm
      by_cases hm1 : m = -1
      · exact H_of_int (a := r + 1) (b := 0) (c := 1) (d := 0)
          (by omega) le_rfl (by omega) le_rfl (by rw [hm, hm1]; unfold sB; ring)
      · exact H_of_int (a := r - m) (b := m + 1) (c := 1) (d := 0)
          (by omega) (by omega) (by omega) le_rfl (by rw [hm]; unfold sB; ring)

end OMA.P420733

open OMA.P420733 in
theorem OMA.solution : type_of% @OMA.S_mo_420733.main := by
  intro n r hn hr i hi1 hi2 hi3
  refine ⟨not_mem n r hn hr i hi1 hi2 hi3, ?_⟩
  intro h hh h0
  obtain ⟨g0, g1, g2, g3⟩ := add_gens n r hn hr i hi1 hi2 hi3
  rcases H_split hh h0 with e | e | e | e
  · have := H_add g0 e; convert this using 1; ring
  · have := H_add g1 e; convert this using 1; ring
  · have := H_add g2 e; convert this using 1; ring
  · have := H_add g3 e; convert this using 1; ring
