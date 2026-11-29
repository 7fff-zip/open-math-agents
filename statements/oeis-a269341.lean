import Mathlib

/-!
# A269341: Records in A269340

Source: https://oeis.org/A269341
Credit: @xor2k
Offset: 0

A269340 (https://oeis.org/A269340, offset 0): let `A_n` be the Thue-Morse sequence (A010060)
beginning with A010060(n) (`k ↦ tm(n + k)`). Then `A269340(n)` is the maximal number of the first
terms of `{1 - A269027(k)}` coinciding with the corresponding terms of `A_n` (equivalently, the
least `k` with `1 - A269027(k) ≠ tm(n + k)`), where A269027(k) is the parity of the number of
1s in the base-(-2) (negabinary, A039724) representation of `k`.

A269341 lists the successive record values of A269340 (`0, 1, 6, 10, 86, 150, 1366, ...`),
occurring at record positions `m(n)` (`0, 1, 2, 14, 42, 234, 682, ...`).

Conjectures from A269341 (Vladimir Shevelev, Feb 2016):
Denote by m(n) the position in A269340 corresponding to a(n). Then m(0)=0, m(1)=1.
* Conjecture 1. For even n>=2, m(n)=(2/3)*(4^(n-1)-1); for odd n>=3,
  m(n)=(2/3)*(4^(n-2)-1)+3*4^(n-2).
* Conjecture 2. For even n>=2, a(n)=2*m(n)+2; for odd n>=3, a(n)=(7*m(n)+12)/11.

`main` is the conjunction of both conjectures (stated in `ℚ` so the fractions `2/3` and `/11`
are exact). The values m(0)=0, m(1)=1 are stated in the entry as plain facts (they hold by
definition) and are not part of `main`.

Conventions: Booleans stand for the bits 0/1 (`false` = 0), so `1 - A269027(k)` is
`!(negaParity k)`. The record positions are the strict records of A269340 starting from
position 0 (`recordPos 0 = 0`, `recordPos (n+1)` = least position with a larger value).
Numeric check (python, same definitions): A269340(0..85) identical with all 86 DATA terms;
record values a(0..12) identical with all 13 DATA terms of A269341, record positions
0, 1, 2, 14, 42, 234, 682, 3754, 10922, 60074, 174762, 961194, 2796202 as in the comment.
-/

namespace OMA.S_oeis_a269341

/-- Base `(-2)` digits (least-significant first) of an integer `z` (OEIS A039724):
at each step `z = d + (-2) * q` with `d ∈ {0, 1}`. -/
def negabinaryDigits (z : ℤ) : List Bool :=
  if z = 0 then []
  else
    let d : Bool := decide (z % 2 ≠ 0)
    let q : ℤ := -((z - if d then 1 else 0) / 2)
    d :: negabinaryDigits q
termination_by if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs
decreasing_by
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

/-- OEIS A269027: parity of the number of 1s in the negabinary representation of `k`. -/
def negaParity (k : ℕ) : Bool :=
  ((negabinaryDigits (k : ℤ)).count true) % 2 == 1

/-- The Thue-Morse sequence (OEIS A010060): parity of the number of 1s in binary `n`. -/
def thueMorse (n : ℕ) : Bool :=
  ((Nat.digits 2 n).count 1) % 2 == 1

/-- OEIS A269340 (offset 0): maximal number of initial terms of `k ↦ 1 - A269027(k)`
coinciding with `k ↦ thueMorse (n + k)`, i.e. the least `k` where they differ. -/
noncomputable def a269340 (n : ℕ) : ℕ :=
  sInf {k : ℕ | (!(negaParity k)) ≠ thueMorse (n + k)}

/-- `recordPos n` (`m(n)` in A269341, offset 0): the position in A269340 where the `n`-th
strict record occurs (`recordPos 0 = 0`, `recordPos (n+1) = least k with a269340 k > a269340 (recordPos n)`). -/
noncomputable def recordPos : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {k : ℕ | a269340 (recordPos n) < a269340 k}

/-- OEIS A269341 (offset 0): the `n`-th record value in A269340. -/
noncomputable def a269341 (n : ℕ) : ℕ :=
  a269340 (recordPos n)

theorem main :
    (∀ n : ℕ,
      (2 ≤ n → Even n → (recordPos n : ℚ) = (2 / 3 : ℚ) * ((4 : ℚ) ^ (n - 1) - 1)) ∧
      (3 ≤ n → Odd n → (recordPos n : ℚ) =
        (2 / 3 : ℚ) * ((4 : ℚ) ^ (n - 2) - 1) + 3 * (4 : ℚ) ^ (n - 2))) ∧
    (∀ n : ℕ,
      (2 ≤ n → Even n → (a269341 n : ℚ) = 2 * (recordPos n : ℚ) + 2) ∧
      (3 ≤ n → Odd n → (a269341 n : ℚ) = (7 * (recordPos n : ℚ) + 12) / 11)) := by
  sorry

end OMA.S_oeis_a269341
