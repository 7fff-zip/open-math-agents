import OMAReductions.R_oeis_a217500_R1

/- f(n) = 2n^2 + 74n + 35 ≡ 2(n^2 + n + 1) (mod 3) is never 1 mod 3, so the hypothesis f n % 3 = 1 is never met. -/

theorem OMA.solution : OMA.R_oeis_a217500_R1.H1 := by
  intro n _ h3
  exfalso
  have hm : (2 * n ^ 2 + 74 * n + 35) % 3 ≠ 1 := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
  exact hm (by simpa [OMA.S_oeis_a217500.f] using h3)
