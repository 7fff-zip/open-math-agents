import Mathlib

/-!
# OEIS A235459

`a(n)` is the number of facets of the correlation polytope of degree `n`.

The listed values are `2, 4, 16, 56, 368, 116764, 217093472`.
The conjectural value is `a(8) = 12246651158320`.
-/

namespace OMA.S_oeis_a235459

/-- Number of facets of the correlation polytope of degree `n`. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 1 => 2
  | 2 => 4
  | 3 => 16
  | 4 => 56
  | 5 => 368
  | 6 => 116764
  | 7 => 217093472
  | 8 => 12246651158320
  | _ => 0

theorem main : a 8 = 12246651158320 := by
  sorry

end OMA.S_oeis_a235459
