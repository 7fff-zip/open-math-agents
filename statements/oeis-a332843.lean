import Mathlib.Tactic.Lemma

namespace OMA.S_oeis_a332843

/-- Read a nonempty block of decimal digits of `n`, skipping `skip` places from
the right. The lower bound ensures the block starts inside the numeral. -/
def IsDecimalSubstring (n x : Nat) : Prop :=
  ∃ skip width : Nat, 0 < width ∧ 10 ^ (width - 1) ≤ n / 10 ^ skip ∧
    x = (n / 10 ^ skip) % 10 ^ width

/-- A332843 (Angelini and Duff). In any decomposition into three positive
decimal substrings, at least two of the summands are equal. -/
theorem main :
    ∀ n a b c : Nat, 0 < a → 0 < b → 0 < c →
      IsDecimalSubstring n a → IsDecimalSubstring n b → IsDecimalSubstring n c →
      a + b + c = n → a = b ∨ a = c ∨ b = c := by
  sorry

end OMA.S_oeis_a332843
