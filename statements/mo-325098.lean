import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Basic

/-!
# Continuous open self maps on Cantor space

Source: https://mathoverflow.net/questions/325098 (alesia, 2019-03-10)
Credit: @yhay81

A continuous self map `f = (f_i)` of the Cantor space `{0,1}^ℕ` is called of the special
form in the question when every coordinate `j` is depended on by only finitely many `f_i`;
such maps are open onto their range. The first question asks for a continuous map that is
open onto its range but is not of this form. Here `f_i` depends on coordinate `j` when
changing only the `j`-th coordinate of some input changes `f_i`. A comment gives the
example `f x = (x 0, x 0, ...)`.
-/

namespace OMA.S_mo_325098

theorem main : ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧
    IsOpenMap (Set.rangeFactorization f) ∧
    ¬ ∀ j : ℕ, Set.Finite {i : ℕ | ∃ x y : ℕ → Bool, (∀ k, k ≠ j → x k = y k) ∧ f x i ≠ f y i} := by
  sorry

end OMA.S_mo_325098
