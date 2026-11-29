import Mathlib

/-!
# The e-positivity conjecture for theta graphs (D.G.L. Wang)

Source: https://arxiv.org/abs/2405.01166
Credit: Sudharsan Rajendiran

Conjecture 4.1 of D.G.L. Wang, All cycle-chords are e-positive (arXiv:2405.01166): for any integers
`a ≥ b ≥ c ≥ 1`, the theta graph `θ_{abc}` (two distinct vertices joined by three internally disjoint
paths of lengths `a`, `b`, `c`) is e-positive, i.e. the e-expansion of its chromatic symmetric function
`X_G = ∑_κ ∏_v x_{κ(v)}` (sum over proper colorings) has only nonnegative coefficients.

Conventions: following the paper (which assumes the second largest length is at least `2`, since two
paths of length `1` would be parallel edges and the simple graph would collapse to a cycle) we take
`a ≥ b ≥ 2` and `b ≥ c ≥ 1`. The theta graph lives on `Fin (a + b + c - 1)`: the vertices `0, ..., a+b-1`
form the cycle made of the paths of lengths `a` and `b` between the branch vertices `0` and `a`, and the
third path runs `0, a+b, a+b+1, ..., a+b+c-2, a` (just the edge `0 - a` when `c = 1`).
A homogeneous symmetric function of degree `n` is e-positive iff its specialization to `n` variables
is a nonnegative rational combination of the products `e_λ = ∏_{i ∈ λ} e_i` over partitions `λ` of
`n`, since these are linearly independent in `n` variables; we state it in that finite form, with
`X_G` specialized to `n` variables (colorings `V → Fin n`).
-/

namespace OMA.S_arxiv_2405_01166

/-- The vertices along the third path: `0, a+b, ..., a+b+c-2, a`. -/
def pathVertex (a b c k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = c then a else a + b + k - 1

/-- The (directed) edge relation of the theta graph on natural-number labels. -/
def thetaRel (a b c i j : ℕ) : Prop :=
  (j = i + 1 ∧ j < a + b) ∨ (i = 0 ∧ j = a + b - 1) ∨
    ∃ k < c, i = pathVertex a b c k ∧ j = pathVertex a b c (k + 1)

/-- The theta graph `θ_{abc}` on `a + b + c - 1` vertices. -/
def theta (a b c : ℕ) : SimpleGraph (Fin (a + b + c - 1)) :=
  SimpleGraph.fromRel fun x y => thetaRel a b c x.val y.val

open Classical in
/-- The chromatic symmetric function of `G` specialized to `N` variables:
the sum over proper colorings `κ : V → Fin N` of `∏_v x_{κ(v)}`. -/
noncomputable def chromSymm {V : Type} [Fintype V] (G : SimpleGraph V) (N : ℕ) :
    MvPolynomial (Fin N) ℚ :=
  ∑ κ ∈ (Finset.univ : Finset (V → Fin N)).filter (fun κ => ∀ x y, G.Adj x y → κ x ≠ κ y),
    ∏ v, MvPolynomial.X (κ v)

/-- The product `e_λ = ∏_{i ∈ λ} e_i` of elementary symmetric polynomials in `N` variables. -/
noncomputable def eProd (N : ℕ) {n : ℕ} (l : Nat.Partition n) : MvPolynomial (Fin N) ℚ :=
  (l.parts.map fun i => MvPolynomial.esymm (Fin N) ℚ i).prod

/-- A graph on `n` vertices is e-positive: its chromatic symmetric function (in `n` variables) is a
nonnegative combination of the `e_λ`, `λ` a partition of `n`. -/
def EPositive {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ coef : Nat.Partition n → ℚ, (∀ l, 0 ≤ coef l) ∧
    chromSymm G n = ∑ l : Nat.Partition n, coef l • eProd n l

theorem main :
    ∀ a b c : ℕ, b ≤ a → c ≤ b → 2 ≤ b → 1 ≤ c → EPositive (theta a b c) := by
  sorry

end OMA.S_arxiv_2405_01166
