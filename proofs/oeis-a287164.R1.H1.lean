import OMAReductions.R_oeis_a287164_R1
import Mathlib

/-!
# Primes of the form `x^2 + 5 y^2` (step H1 of the reduction oeis-a287164.R1)

Euler's theorem: a prime `p ≡ 1, 9 (mod 20)` is of the form `x^2 + 5 y^2`.

Proof: `-5 = (-1) * 5` is a square mod `p` (`p ≡ 1 mod 4`, and quadratic reciprocity with
`p ≡ ±1 mod 5`). Thue's lemma (`OMA.R_oeis_a287164_R1.thue`, proved in the reduction file)
gives `x^2 + 5 y^2 = k p` with `x^2, y^2 < p`, so `0 < k < 6`. The cases `k = 2, 3` are impossible
mod 5 (`k p` is then a nonresidue mod 5); `k = 4` forces `x, y` even and `k = 5` forces `5 ∣ x`,
and both descend to a representation of `p`.
-/

namespace OMA.A287164_H1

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

theorem neg_five_sq {p : ℕ} [Fact p.Prime] (h : p % 20 = 1 ∨ p % 20 = 9) :
    IsSquare (-5 : ZMod p) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have h5 := five_sq hp2 (by omega)
  have e : (-5 : ZMod p) = -1 * ((5 : ℕ) : ZMod p) := by push_cast; ring
  rw [e]
  exact h1.mul h5

theorem rep {p : ℕ} (hp : p.Prime) (h : p % 20 = 1 ∨ p % 20 = 9) :
    ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨c, hc⟩ := neg_five_sq h
  have hr : p ∣ c.val ^ 2 + 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc]
    ring
  obtain ⟨x, y, hxy, hx, hy, k, hk⟩ := OMA.R_oeis_a287164_R1.thue hp hr
  have hpos : 0 < x ^ 2 + 5 * y ^ 2 := by rcases hxy with h | h <;> positivity
  have hk6 : k < 6 := by nlinarith
  have s5x := sq5 x
  have s4x := sq4 x
  have s4y := sq4 y
  interval_cases k
  · omega
  · exact ⟨x, y, by omega⟩
  · omega
  · omega
  · obtain ⟨a, rfl⟩ : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨b, rfl⟩ : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨a, b, by ring_nf at hk; omega⟩
  · obtain ⟨a, rfl⟩ : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨y, a, by ring_nf at hk; omega⟩

end OMA.A287164_H1

theorem OMA.solution : OMA.R_oeis_a287164_R1.H1 := by
  intro p hp h
  exact OMA.A287164_H1.rep hp h
