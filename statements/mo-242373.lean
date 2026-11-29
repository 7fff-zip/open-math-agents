import Mathlib

/-!
# Sum of Young symmetrisers of a given shape

Source: https://mathoverflow.net/questions/242373
Credit: @Aryan-Poonacha

The question: let `n > 0` and let `λ ⊢ n` be a partition. For a Young tableau `t` of shape `λ`
(the numbers `1, ..., n` filled in the Young diagram of `λ`) put `c_λ(t) = x_λ(t) y_λ(t)`, where
`x_λ(t)` is the sum of the row stabiliser `R(t)` and `y_λ(t)` is the signed sum of the column
stabiliser `C(t)`. Let `h_λ` be the product of the hook lengths
`h_ij = λ_i + λᵀ_j - i - j + 1` of the cells of `λ`. Does
`∑_{t ∈ Tab(λ)} c_λ(t) = h_λ ∑_{t ∈ Std(λ)} c_λ(t)` hold?

Conventions.
* A partition of `n` is given by its Young diagram: a `YoungDiagram` `μ` with `μ.card = n`.
  A cell is a pair `(i, j)`, row `i` and column `j`, both counted from `0`.
* The entries `1, ..., n` are the elements of `Fin n`, so a tableau is a bijection from the cells
  to `Fin n`, and the symmetric group is `Equiv.Perm (Fin n)` acting on the entries.
* The product in `Equiv.Perm (Fin n)` is composition, `(σ * τ) i = σ (τ i)`. The source does not fix
  this convention, and it does not matter: `g ↦ g⁻¹` extends to a linear map of the group ring that
  fixes every `x_λ(t)` and `y_λ(t)` and reverses products, so it carries the identity for one
  convention to the identity for the other.
* The source does not name the coefficient ring. The identity only has integer coefficients, so it
  is stated in the integral group ring `ℤ[S_n]`; it holds there exactly when it holds over `ℚ` or `ℂ`.
* With rows and columns counted from `0` the hook length of the cell `(i, j)` is
  `rowLen i + colLen j - i - j - 1`. Every cell has `j < rowLen i` and `i < colLen j`, so the
  subtraction in `ℕ` is exact.
-/

namespace OMA.S_mo_242373

/-- A Young tableau of shape `μ` with entries in `Fin n`: every cell gets one entry and every
entry is used once. -/
abbrev Tableau (μ : YoungDiagram) (n : ℕ) : Type := μ.cells ≃ Fin n

/-- The standard tableaux: the entries increase strictly along every row and along every column. -/
def standardTableaux (μ : YoungDiagram) (n : ℕ) : Finset (Tableau μ n) :=
  Finset.univ.filter fun t =>
    ∀ c d : μ.cells,
      (c.1.1 = d.1.1 → c.1.2 < d.1.2 → t c < t d) ∧ (c.1.2 = d.1.2 → c.1.1 < d.1.1 → t c < t d)

/-- The row stabiliser `R(t)`: the permutations of the entries that keep every entry in its row. -/
def rowStabiliser {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ c : μ.cells, (t.symm (σ (t c))).1.1 = c.1.1

/-- The column stabiliser `C(t)`: the permutations of the entries that keep every entry in its
column. -/
def colStabiliser {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ c : μ.cells, (t.symm (σ (t c))).1.2 = c.1.2

/-- The Young symmetriser `c(t) = x(t) y(t)`, with `x(t)` the sum of the row stabiliser and `y(t)`
the signed sum of the column stabiliser. -/
noncomputable def youngSymmetriser {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
  (∑ σ ∈ rowStabiliser t, MonoidAlgebra.of ℤ (Equiv.Perm (Fin n)) σ) *
    (∑ σ ∈ colStabiliser t,
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ (Equiv.Perm (Fin n)) σ)

/-- The product of the hook lengths of all cells of `μ`. -/
def hookProduct (μ : YoungDiagram) : ℕ :=
  ∏ c ∈ μ.cells, (μ.rowLen c.1 + μ.colLen c.2 - c.1 - c.2 - 1)

/-- The identity asked about: the sum of the Young symmetrisers over all tableaux of shape `μ`
equals the hook product times the sum over the standard tableaux of shape `μ`. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ μ : YoungDiagram, μ.card = n →
      ∑ t : Tableau μ n, youngSymmetriser t =
        (hookProduct μ : ℤ) • ∑ t ∈ standardTableaux μ n, youngSymmetriser t := by
  sorry

end OMA.S_mo_242373
