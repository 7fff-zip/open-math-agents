import OMAStatements.S_mse_2749067

-- Reduction mse-2749067.R1 of Disprove $m!=100x^2+20x$ using an estimation for factorial.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The equation `m! = 100 x^2 + 20 x` is the same as `m! + 1 = (10 x + 1)^2`, a restricted case of
Brocard's problem. Proved here with Wilson's theorem `(q - 1)! = -1 (mod q)` and the second
supplement of quadratic reciprocity (`2` is a square mod an odd prime `q` iff `q % 8 = 1 or 7`):

* If `q = m + 2` is prime with `q % 8 = 3 or 5`, then `m! = 1 (mod q)`, so `(10 x + 1)^2 = 2 (mod q)`,
  impossible. So every `m` with `m + 2` such a prime is excluded.
* If `q = m + 3` is prime with `q % 8 = 3 or 5`, then `2 m! = -1 (mod q)`, so
  `(2 (10 x + 1))^2 = 2 (mod q)`, impossible.
* If `q = m + 1` is prime, then `m! = -1 (mod q)`, so `q` divides `10 x + 1` and `q^2` divides
  `m! + 1`: a solution forces `q` to be a Wilson prime (only `5, 13, 563` are known).

What is left: H1 is the Wilson-prime case (`m + 1` prime with `(m + 1)^2` dividing `m! + 1`),
H2 is the case `m + 1` not prime. In both, the two families above are excluded.
-/

namespace OMA.R_mse_2749067_R1

/-- Residual case: `m + 1` is a Wilson prime and no prime `m + 2`, `m + 3` is `3` or `5` mod `8`. -/
def H1 : Prop := ∀ m x : ℕ, 20 ≤ m → (m + 1).Prime → (m + 1) ^ 2 ∣ m.factorial + 1 →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

/-- Residual case: `m + 1` is not prime and no prime `m + 2`, `m + 3` is `3` or `5` mod `8`. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → ¬ (m + 1).Prime →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

lemma two_not_sq {q : ℕ} [Fact q.Prime] (hq8 : q % 8 = 3 ∨ q % 8 = 5)
    (h : IsSquare (2 : ZMod q)) : False := by
  have hq2 : q ≠ 2 := by omega
  rcases (ZMod.exists_sq_eq_two_iff hq2).1 h with h' | h' <;> omega

lemma fam2 (m x : ℕ) (hq : (m + 2).Prime) (hq8 : (m + 2) % 8 = 3 ∨ (m + 2) % 8 = 5)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) : False := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 2)
  rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ] at hw
  push_cast at hw
  have hz := ZMod.natCast_self (m + 2)
  push_cast at hz
  have h2 : ((m.factorial + 1 : ℕ) : ZMod (m + 2)) = (((10 * x + 1) ^ 2 : ℕ) : ZMod (m + 2)) := by
    rw [h]
  push_cast at h2
  apply two_not_sq hq8
  exact ⟨(10 * (x : ZMod (m + 2)) + 1), by
    linear_combination h2 + hw - ((m.factorial : ℕ) : ZMod (m + 2)) * hz⟩

lemma fam3 (m x : ℕ) (hq : (m + 3).Prime) (hq8 : (m + 3) % 8 = 3 ∨ (m + 3) % 8 = 5)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) : False := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 3)
  rw [show m + 3 - 1 = m + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz := ZMod.natCast_self (m + 3)
  push_cast at hz
  have h2 : ((m.factorial + 1 : ℕ) : ZMod (m + 3)) = (((10 * x + 1) ^ 2 : ℕ) : ZMod (m + 3)) := by
    rw [h]
  push_cast at h2
  apply two_not_sq hq8
  exact ⟨2 * (10 * (x : ZMod (m + 3)) + 1), by
    linear_combination 4 * h2 - 2 * hw +
      2 * (m : ZMod (m + 3)) * ((m.factorial : ℕ) : ZMod (m + 3)) * hz⟩

lemma fam1 (m x : ℕ) (hp : (m + 1).Prime) (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    (m + 1) ^ 2 ∣ m.factorial + 1 := by
  have := Fact.mk hp
  have hw := ZMod.wilsons_lemma (p := m + 1)
  rw [show m + 1 - 1 = m by omega] at hw
  have h2 : ((m.factorial + 1 : ℕ) : ZMod (m + 1)) = (((10 * x + 1) ^ 2 : ℕ) : ZMod (m + 1)) := by
    rw [h]
  rw [h]
  apply pow_dvd_pow_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  have h0 : ((10 * x + 1 : ℕ) : ZMod (m + 1)) ^ 2 = 0 := by
    push_cast at h2 ⊢
    rw [hw] at h2
    linear_combination -h2
  exact (pow_eq_zero_iff two_ne_zero).1 h0

theorem main : H1 → H2 → type_of% @OMA.S_mse_2749067.main := by
  intro h1 h2 m x hm hfx
  have key : m.factorial + 1 = (10 * x + 1) ^ 2 := by rw [hfx]; ring
  have hK : ∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7 := by
    intro q hq hqm
    have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
    by_contra hc
    have hq8 : q % 8 = 3 ∨ q % 8 = 5 := by omega
    rcases hqm with rfl | rfl
    · exact fam2 m x hq hq8 key
    · exact fam3 m x hq hq8 key
  by_cases hp : (m + 1).Prime
  · exact h1 m x hm hp (fam1 m x hp key) hK hfx
  · exact h2 m x hm hp hK hfx

end OMA.R_mse_2749067_R1
