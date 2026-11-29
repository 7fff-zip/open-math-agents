import Mathlib

/-!
# Does the Bruhat decomposition induce a decomposition on integral points (on an open cell)?

Source: https://mathoverflow.net/questions/476080
Credit: @xor2k

The question (MathOverflow 476080) reads:
  Let $F$ be a local field and $O$ its integral points. Let $G$ be a split reductive group over
  $O$. [...] I am interested in the cell $N_{-}(F) B(F) \hookrightarrow G(F)$, where $N_-$ is the
  opposite unipotent of $B$. Is it true that
  $$ G(O)\cap N_{-}(F)B(F)= N_-(O)B(O)?$$
An edit at the top of the post says that the question was resolved in comments (a comment of
LSpice, as the asker puts it, indicates that the answer is no); the comments themselves were
not available.

What is stated: the claim for the split group `G = SL_2` over `O = ℤ_p`, `F = ℚ_p`, for every
prime `p`, with `B` the upper triangular Borel subgroup and `N_-` the lower unitriangular
matrices. Arbitrary local fields and split reductive groups are not available in Mathlib; the
case `SL_2` over `ℚ_p` is the most basic instance of the question.

Conventions:
* `G(R) = SL_2(R)` as `Matrix.SpecialLinearGroup (Fin 2) R`; `G(O) → G(F)` is induced by the
  inclusion `ℤ_p → ℚ_p` (`PadicInt.Coe.ringHom`).
* `Borel R`: elements of `SL_2(R)` with lower left entry `0`; `Nminus R`: elements with
  diagonal entries `1` and upper right entry `0`.
* Since `N_-(O) B(O)` is contained in `G(O)`, the set equality is written elementwise: for
  `g ∈ G(O)`, `g` lies in `N_-(F) B(F)` exactly when it lies in `N_-(O) B(O)`.
-/

namespace OMA.S_mo_476080

open Matrix

/-- The opposite unipotent subgroup `N_-(R)` of `SL_2(R)`: lower unitriangular matrices. -/
def Nminus (R : Type*) [CommRing R] : Set (SpecialLinearGroup (Fin 2) R) :=
  {n | n 0 0 = 1 ∧ n 0 1 = 0 ∧ n 1 1 = 1}

/-- The (upper triangular) Borel subgroup `B(R)` of `SL_2(R)`. -/
def Borel (R : Type*) [CommRing R] : Set (SpecialLinearGroup (Fin 2) R) :=
  {b | b 1 0 = 0}

/-- For `G = SL_2`, `F = ℚ_p`, `O = ℤ_p`: `G(O) ∩ N_-(F) B(F) = N_-(O) B(O)`, written
elementwise for `g ∈ G(O)` (note `N_-(O) B(O) ⊆ G(O)`). -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (g : SpecialLinearGroup (Fin 2) ℤ_[p]),
      (∃ n ∈ Nminus ℚ_[p], ∃ b ∈ Borel ℚ_[p],
          SpecialLinearGroup.map PadicInt.Coe.ringHom g = n * b) ↔
        (∃ n ∈ Nminus ℤ_[p], ∃ b ∈ Borel ℤ_[p], g = n * b) := by
  sorry

end OMA.S_mo_476080
