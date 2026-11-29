import OMAReductions.R_oeis_a068494_R1
import Mathlib

namespace EvenModTot

/-- For even `n > 2`, `n % φ n` is even, so it is never `1`. -/
theorem mod_totient_ne_one (n : ℕ) (hn : 2 < n) (he : Even n) : n % Nat.totient n ≠ 1 := by
  intro h
  obtain ⟨b, hb⟩ := Nat.totient_even hn
  obtain ⟨a, ha⟩ := he
  have hd := Nat.mod_add_div n (Nat.totient n)
  rw [hb, show (b + b) * (n / (b + b)) = 2 * (b * (n / (b + b))) by ring] at hd
  rw [hb] at h
  omega

end EvenModTot

theorem OMA.solution : OMA.R_oeis_a068494_R1.H1 := fun n hn he h =>
  absurd h (EvenModTot.mod_totient_ne_one n hn he)
