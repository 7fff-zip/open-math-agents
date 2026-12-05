import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-!
# Primes of the form `x^2 + 10 y^2` (step H2 of the reduction oeis-a287164.R1)

A prime `p ≡ 1, 9, 11, 19 (mod 40)` is of the form `x^2 + 10 y^2` (discriminant `-40`, one
class per genus).

Proof: `-10 = (-2) * 5` is a square mod `p` (`p ≡ 1, 3 mod 8`, and quadratic reciprocity with
`p ≡ ±1 mod 5`). Thue's lemma (`OMA.R_oeis_a287164_R1.thue`, proved in the reduction file) gives
`x^2 + 10 y^2 = k p` with `x^2, y^2 < p`, so `0 < k < 11`. The cases `k = 3, 7, 8` are impossible
mod 5, `k = 2, 5` reduce to `2 a^2 + 5 b^2 = p`, impossible mod 5, `k = 6` forces `3 ∣ p`, and
`k = 4, 9, 10` descend to a representation of `p`.
-/

namespace OMA.A287164_H2

theorem sq5 (x : ℕ) : (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h := Nat.mod_lt x (show 5 > 0 by norm_num)
  have e : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
  rw [e]
  interval_cases (x % 5) <;> simp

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

/-- `5` is a square mod `p` when `p ≡ ±1 (mod 5)` (quadratic reciprocity). -/
theorem five_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (h : p % 5 = 1 ∨ p % 5 = 4) :
    IsSquare ((5 : ℕ) : ZMod p) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2,
    ← ZMod.natCast_mod]
  rcases h with h | h
  · rw [h]
    exact ⟨1, by simp⟩
  · rw [h]
    exact ⟨2, rfl⟩

theorem neg_ten_sq {p : ℕ} [Fact p.Prime]
    (h : p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) : IsSquare (-10 : ZMod p) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 (by omega)
  have h5 := five_sq hp2 (by omega)
  have e : (-10 : ZMod p) = -2 * ((5 : ℕ) : ZMod p) := by push_cast; ring
  rw [e]
  exact h2.mul h5

theorem rep {p : ℕ} (hp : p.Prime) (h : p % 40 = 1 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 19) :
    ∃ x y : ℕ, x ^ 2 + 10 * y ^ 2 = p := by
  have := Fact.mk hp
  have hm3 : p % 3 ≠ 0 := by
    intro h3
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h' | h' <;> omega
  obtain ⟨c, hc⟩ := neg_ten_sq h
  have hr : p ∣ c.val ^ 2 + 10 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 10 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk11 : k < 11 := by nlinarith
  have hp5 : p % 5 = 1 ∨ p % 5 = 4 := by omega
  clear hx hy hxy h hc hr c
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · -- `k = 2`: `2 a^2 + 5 y^2 = p`, impossible mod 5
    have s4x := sq4 x
    obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x
    have s5a := sq5 a
    ring_nf at hk
    omega
  · have s5x := sq5 x
    omega
  · -- `k = 4`
    have s4x := sq4 x
    obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x
    ring_nf at hk
    have s4y := sq4 y
    obtain ⟨b, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4y
    exact ⟨a, b, by ring_nf at hk; omega⟩
  · -- `k = 5`: `5 a^2 + 2 y^2 = p`, impossible mod 5
    have s5x := sq5 x
    obtain ⟨a, rfl⟩ : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s5x
    have s5y := sq5 y
    ring_nf at hk
    omega
  · -- `k = 6`: `3 ∣ a` and `3 ∣ y`, so `3 ∣ p`
    have s4x := sq4 x
    obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x
    ring_nf at hk
    have s3a := sq3 a
    have s3y := sq3 y
    obtain ⟨b, rfl⟩ : 3 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨d, rfl⟩ : 3 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    clear s3a s3y
    ring_nf at hk
    omega
  · have s5x := sq5 x
    omega
  · have s5x := sq5 x
    omega
  · -- `k = 9`
    have s3x := sq3 x
    have s3y := sq3 y
    obtain ⟨a, rfl⟩ : 3 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨b, rfl⟩ : 3 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    clear s3x s3y
    exact ⟨a, b, by ring_nf at hk; omega⟩
  · -- `k = 10`
    have s4x := sq4 x
    have s5x := sq5 x
    obtain ⟨a, rfl⟩ : 10 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    clear s4x s5x
    exact ⟨y, a, by ring_nf at hk; omega⟩

end OMA.A287164_H2

theorem OMA.solution : OMA.R_oeis_a287164_R1.H2 := by
  intro p hp h
  exact OMA.A287164_H2.rep hp h
