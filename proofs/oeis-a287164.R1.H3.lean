import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-!
# Primes of the form `2 x^2 + 3 y^2` (step H3 of the reduction oeis-a287164.R1)

A prime `p ≡ 5, 11 (mod 24)` is of the form `2 x^2 + 3 y^2` (discriminant `-24`, one class
per genus).

Proof: `-6 = (-2) * 3` is a square mod `p`: for `p ≡ 11 (mod 24)` both factors are squares, for
`p ≡ 5 (mod 24)` both are nonsquares (quadratic reciprocity for `3`, the supplement for `-2`,
Euler's criterion for the product). Thue's lemma (`OMA.R_oeis_a287164_R1.thue`, proved in the
reduction file) gives `x^2 + 6 y^2 = k p` with `x^2, y^2 < p`, so `0 < k < 7`. The cases
`k = 1, 4, 6` are impossible mod 3 (`p ≡ 2 mod 3`), `k = 2, 3` give the representation directly,
and for `k = 5` one has `x ≡ ±2 y (mod 5)` and the composition identity
`2 (x ± 3 y)^2 + 3 (x ∓ 2 y)^2 = 5 (x^2 + 6 y^2)` divides out by `25`.
-/

namespace OMA.A287164_H3

theorem sq4 (x : ℕ) :
    ((x % 4 = 0 ∨ x % 4 = 2) ∧ x ^ 2 % 4 = 0) ∨ ((x % 4 = 1 ∨ x % 4 = 3) ∧ x ^ 2 % 4 = 1) := by
  have h := Nat.mod_lt x (show 4 > 0 by norm_num)
  have e : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
  rw [e]
  interval_cases (x % 4) <;> simp

theorem sq3 (x : ℕ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ x ^ 2 % 3 = 1 := by
  have h := Nat.mod_lt x (show 3 > 0 by norm_num)
  have e : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := Nat.pow_mod x 2 3
  rw [e]
  interval_cases (x % 3) <;> simp

theorem two_not_sq_mod3 : ∀ r : ZMod 3, (2 : ZMod 3) ≠ r * r := by
  decide

theorem sum_sq_mod5 : ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5,
    (a ^ 2 + b ^ 2) % 5 = 0 → (a + 3 * b) % 5 = 0 ∨ (a + 2 * b) % 5 = 0 := by
  decide

/-- The product of two nonsquares is a square (Euler's criterion). -/
theorem mul_nonsq {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) : IsSquare (a * b) := by
  rw [ZMod.euler_criterion p ha] at hna
  rw [ZMod.euler_criterion p hb] at hnb
  rw [ZMod.euler_criterion p (mul_ne_zero ha hb), mul_pow,
    (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left hna,
    (ZMod.pow_div_two_eq_neg_one_or_one p hb).resolve_left hnb]
  norm_num

theorem neg_six_sq {p : ℕ} [Fact p.Prime] (h : p % 24 = 5 ∨ p % 24 = 11) :
    IsSquare (-6 : ZMod p) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp3 : p ≠ 3 := by rintro rfl; omega
  have e : (-6 : ZMod p) = -2 * ((3 : ℕ) : ZMod p) := by push_cast; ring
  rw [e]
  have h3mod : ¬ IsSquare ((p : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod, show p % 3 = 2 by omega]
    rintro ⟨r, hr⟩
    exact two_not_sq_mod3 r (by simpa using hr)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases h with h | h
  · have hn2 : ¬ IsSquare (-2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_two_iff hp2]
      omega
    have hn3 : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) (by omega)
        (by norm_num)]
      exact h3mod
    refine mul_nonsq ?_ ?_ hn2 hn3
    · intro h0
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -h0
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      have := (Fact.out : p.Prime).two_le
      omega
    · intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by norm_num) h0
      have := (Fact.out : p.Prime).two_le
      omega
  · have h2 : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
    have h3 : IsSquare ((3 : ℕ) : ZMod p) := by
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3) (by omega)
        (by norm_num) hp3]
      exact h3mod
    exact h2.mul h3

/-- From an integer solution of `2 U^2 + 3 V^2 = p` to a natural one. -/
theorem of_int {p : ℕ} {U V : ℤ} (h : 2 * U ^ 2 + 3 * V ^ 2 = p) :
    ∃ x y : ℕ, 2 * x ^ 2 + 3 * y ^ 2 = p := by
  refine ⟨U.natAbs, V.natAbs, ?_⟩
  have e : ((2 * U.natAbs ^ 2 + 3 * V.natAbs ^ 2 : ℕ) : ℤ) = p := by
    push_cast
    rw [sq_abs, sq_abs]
    exact h
  exact_mod_cast e

theorem rep {p : ℕ} (hp : p.Prime) (h : p % 24 = 5 ∨ p % 24 = 11) :
    ∃ x y : ℕ, 2 * x ^ 2 + 3 * y ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := neg_six_sq h
  have hr : p ∣ c.val ^ 2 + 6 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 6 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk7 : k < 7 := by nlinarith
  have hp3 : p % 3 = 2 := by omega
  clear hx hy hxy h hc hr c
  interval_cases k
  · omega
  · -- `k = 1`: impossible mod 3
    have s3x := sq3 x
    omega
  · -- `k = 2`
    have s4x := sq4 x
    obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x
    exact ⟨a, y, by ring_nf at hk; omega⟩
  · -- `k = 3`
    have s3x := sq3 x
    obtain ⟨a, rfl⟩ : 3 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s3x
    exact ⟨y, a, by ring_nf at hk; omega⟩
  · -- `k = 4`: descends to `a^2 + 6 b^2 = p`, impossible mod 3
    have s4x := sq4 x
    obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x
    ring_nf at hk
    have s4y := sq4 y
    obtain ⟨b, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4y
    ring_nf at hk
    have s3a := sq3 a
    omega
  · -- `k = 5`: composition with `5 = 2 + 3`
    have ex : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
    have ey : y ^ 2 % 5 = (y % 5) ^ 2 % 5 := Nat.pow_mod y 2 5
    have key := sum_sq_mod5 (x % 5) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
      (y % 5) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) (by omega)
    have hk' : (x : ℤ) ^ 2 + 6 * (y : ℤ) ^ 2 = (p : ℤ) * 5 := by exact_mod_cast hk
    rcases key with key | key
    · obtain ⟨m, hm⟩ : 5 ∣ x + 3 * y := Nat.dvd_of_mod_eq_zero (by omega)
      have hm' : (x : ℤ) + 3 * y = 5 * m := by exact_mod_cast hm
      apply of_int (U := m) (V := (m : ℤ) - y)
      have h5 : (5 : ℤ) * (2 * (m : ℤ) ^ 2 + 3 * ((m : ℤ) - y) ^ 2) = 5 * p := by
        linear_combination hk' - (5 * (m : ℤ) - 3 * y + x) * hm'
      exact mul_left_cancel₀ (by norm_num) h5
    · obtain ⟨m, hm⟩ : 5 ∣ x + 2 * y := Nat.dvd_of_mod_eq_zero (by omega)
      have hm' : (x : ℤ) + 2 * y = 5 * m := by exact_mod_cast hm
      apply of_int (U := (m : ℤ) - y) (V := m)
      have h5 : (5 : ℤ) * (2 * ((m : ℤ) - y) ^ 2 + 3 * (m : ℤ) ^ 2) = 5 * p := by
        linear_combination hk' - (5 * (m : ℤ) - 2 * y + x) * hm'
      exact mul_left_cancel₀ (by norm_num) h5
  · -- `k = 6`: `6 ∣ x`, then `6 a^2 + y^2 = p`, impossible mod 3
    have s4x := sq4 x
    have s3x := sq3 x
    obtain ⟨a, rfl⟩ : 6 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x s3x
    ring_nf at hk
    have s3y := sq3 y
    omega

end OMA.A287164_H3

theorem OMA.solution : OMA.R_oeis_a287164_R1.H3 := by
  intro p hp h
  exact OMA.A287164_H3.rep hp h
