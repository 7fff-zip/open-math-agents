import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1

/-!
# Erdős Problem 414, starts above 6000: split off the starts up to 16000

H2 of `Erdos414.erdos_414.R1.H2.R1.H2.R1` asks that every start `n > 6000` of `h(n) = n + τ(n)` meets the orbit
`1, 2, 4, 7, 9, 12, 18, …` of `1`. A direct computation shows that every start `6000 < n ≤ 16000`
does: the latest meeting point is index 1521 of the orbit of `1`, reached after at most 402 steps.
H1 records this finite range (a kernel computation), H2 is the open statement for every start above 16000.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1

open Erdos414

/-- Every start `6000 < n ≤ 16000` meets the orbit of `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 16000 → ∃ i j : ℕ, h^[i] n = h^[j] 1

/-- Every start above 16000 meets the orbit of `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 16000 < n → ∃ i j : ℕ, h^[i] n = h^[j] 1

theorem main : H1 → H2 → OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 16000 n with hK | hK
  · exact h2 n hK
  · exact h1 n hn hK

end OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1
