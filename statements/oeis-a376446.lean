import Mathlib

/-!
# OEIS A376446: Modular phase shift of tetration base n

OEIS A376446 (offset 2, 1):
  Name: Modular phase shift of the tetration base n written by juxtaposing its representative
  congruence classes modulo 10 taken by starting from height 2 + v(n), and a(n) = -1 if n is a
  multiple of 10.
  Data (n = 2..20): 8, 64, 2486, 5, 4268, 8426, 8426, 2, -1, 4, 64, 4862, 8, 5, 46, 4, 82, 6248, -1.
  Definition (Marco Ripa, Sep 23 2024):
    For n >= 2 not a multiple of 10, let b := 2 + v(n), where v(n) is v_5(n - 1) if n == 1 (mod 5),
    v_5(n^2 + 1) if n == 2, 3 (mod 5), v_5(n + 1) if n == 4 (mod 5), and v_2(n^2 - 1) - 1 if
    n == 5 (mod 10). Let [s_1, s_2, s_3, s_4] be the congruence classes modulo 10 of the rightmost
    non-zero decimal digit differences between n^^(b + j) and n^^(b + j + 1) for j = 0, 1, 2, 3.
    If s_1 = s_3 and s_2 = s_4, shorten to [s_1, s_2]; if further s_1 = s_2, shorten to [s_1].
    Then a(n) is the base-10 integer formed by juxtaposing the remaining digits.

Conjecture (Marco Ripa, Sep 23 2024):
  If n >= 2 is not a multiple of 10, then a(n) is necessarily an element of the 28-element subset
  {2, 4, 5, 6, 8, 9, 19, 28, 46, 64, 82, 91, 1397, 1793, 2486, 2684, 3179, 3971, 4268, 4862,
   6248, 6842, 7139, 7931, 8426, 8624, 9317, 9713}.
-/

namespace OMA.S_oeis_a376446

/-- Tetration n^^k: tet n 0 = 1, tet n (k + 1) = n ^ (tet n k). -/
def tet (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => n ^ tet n k

/-- Initial hyperexponent b = 2 + v(n) from OEIS A376446. -/
noncomputable def initHeight (n : ℕ) : ℕ :=
  if n % 5 = 1 then padicValNat 5 (n - 1) + 2
  else if n % 5 = 2 ∨ n % 5 = 3 then padicValNat 5 (n ^ 2 + 1) + 2
  else if n % 5 = 4 then padicValNat 5 (n + 1) + 2
  else padicValNat 2 (n ^ 2 - 1) + 1

/-- The rightmost non-stable digit difference modulo 10 between n^^k and n^^(k + 1),
namely ((n^^k - n^^(k + 1)) / 10^d) mod 10 where 10^d || (n^^(k + 1) - n^^k). -/
noncomputable def phaseDigit (n k : ℕ) : ℕ :=
  let diff := tet n (k + 1) - tet n k
  let d := min (padicValNat 2 diff) (padicValNat 5 diff)
  (10 - (diff / 10 ^ d) % 10) % 10

/-- Period compression and decimal juxtaposition of the 4 phase digits [s1, s2, s3, s4]. -/
def compressDigits (s1 s2 s3 s4 : ℕ) : ℕ :=
  if s1 = s3 ∧ s2 = s4 then
    if s1 = s2 then s1 else 10 * s1 + s2
  else
    1000 * s1 + 100 * s2 + 10 * s3 + s4

/-- OEIS A376446(n) for n >= 2. -/
noncomputable def a376446 (n : ℕ) : ℤ :=
  if n % 10 = 0 then -1
  else
    let b := initHeight n
    (compressDigits (phaseDigit n b) (phaseDigit n (b + 1))
      (phaseDigit n (b + 2)) (phaseDigit n (b + 3)) : ℤ)

/-- The 28-element conjectured image set of A376446(n) for n >= 2 not divisible by 10. -/
def conjecturedSet : Finset ℤ :=
  {2, 4, 5, 6, 8, 9, 19, 28, 46, 64, 82, 91,
   1397, 1793, 2486, 2684, 3179, 3971, 4268, 4862,
   6248, 6842, 7139, 7931, 8426, 8624, 9317, 9713}

theorem main : ∀ n : ℕ, 2 ≤ n → n % 10 ≠ 0 → a376446 n ∈ conjecturedSet := by
  sorry

end OMA.S_oeis_a376446
