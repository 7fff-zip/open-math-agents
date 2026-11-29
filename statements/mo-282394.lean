import Mathlib

/-!
# Extending a symmetric Hadamard matrix by four rows and columns

Source: https://mathoverflow.net/questions/282394 (C.F.G, CC BY-SA 3.0)

The question. Let H_{4n-4} be a symmetric Hadamard matrix and extend it to
  H_{4n} = [[H_{4n-4}, A], [Aᵀ, B]],
where A has size (4n-4) x 4 with first row (1, 1, 1, 1) and B is a symmetric 4 x 4 matrix.
Thus
  A Aᵀ = 4 I_{4n-4},   H_{4n-4} A + A B = 0,   Aᵀ A + B² = 4n I_4.
Question: Does this idea give an algorithm for constructing Hadamard matrices?

How it was settled. The question has no answer post; it was settled in the comments.
Gerhard Paseman pointed out that the system of matrix equations fails for n larger than 2,
because A Aᵀ has rank at most 4 and so cannot be a multiple of a large identity matrix
(Wolfgang made the same remark), and more generally that a Hadamard matrix of order k can sit
inside a Hadamard matrix of order N only when 2k ≤ N. So the answer is no: starting from
H_4 the idea gives H_8 and nothing beyond.

The statement formalizes this negative answer, in three parts.
1. n = 2: the idea works exactly once. There are a symmetric Hadamard matrix H of order 4,
   a 4 x 4 matrix A with entries ±1 and first row of ones, and a symmetric 4 x 4 matrix B
   with entries ±1, satisfying the three equations, such that the block matrix is a
   Hadamard matrix of order 8 (for instance A = H and B = -H, the Sylvester doubling).
2. For every n ≥ 3 the three displayed equations have no solution at all: no real matrices
   H of order 4n-4, A of size (4n-4) x 4 and B of order 4 satisfy them. The other conditions
   of the question (H symmetric Hadamard, B symmetric, the first row of A, entries ±1) are not
   needed and are dropped, so the question's setting is covered a fortiori.
3. For every n ≥ 3 no Hadamard matrix of order 4n has a Hadamard matrix of order 4n-4 as its
   upper left block, whatever the other three blocks are (the lower left block need not be
   Aᵀ and nothing needs to be symmetric). So no variant of this block extension produces a
   Hadamard matrix of order 12 or more from one of order 4n-4.

Conventions. All matrices are real. A Hadamard matrix of order k is a k x k matrix M whose
entries are all 1 or -1 with M Mᵀ = k I. B² is B * B. The block matrix is `Matrix.fromBlocks`,
indexed by Fin (4n-4) ⊕ Fin 4 with the rows of H first; up to renaming the index set this is
the matrix H_{4n} of the question. The first row of A is the row of index 0. In part 1 the
order 4 * 2 - 4 of H is written as 4.
-/

namespace OMA.S_mo_282394

open Matrix

/-- A real square matrix is a Hadamard matrix when all its entries are 1 or -1 and
M Mᵀ = k I, where k is the order of M. -/
def IsHadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)

/-- The three equations displayed in the question, for a block H of order 4n-4, a block A of
size (4n-4) x 4 and a block B of order 4. -/
def ExtensionEquations (n : ℕ) (H : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ)
    (A : Matrix (Fin (4 * n - 4)) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A * Aᵀ = (4 : ℝ) • (1 : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ) ∧
    H * A + A * B = 0 ∧
    Aᵀ * A + B * B = (4 * n : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

theorem main :
    (∃ (H : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ)
        (B : Matrix (Fin 4) (Fin 4) ℝ),
        H.IsSymm ∧ IsHadamard H ∧ (∀ i j, A i j = 1 ∨ A i j = -1) ∧ (∀ j, A 0 j = 1) ∧
        B.IsSymm ∧ (∀ i j, B i j = 1 ∨ B i j = -1) ∧
        ExtensionEquations 2 H A B ∧ IsHadamard (fromBlocks H A Aᵀ B)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (H : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ)
        (A : Matrix (Fin (4 * n - 4)) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ),
        ¬ ExtensionEquations n H A B) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (H : Matrix (Fin (4 * n - 4)) (Fin (4 * n - 4)) ℝ)
        (A : Matrix (Fin (4 * n - 4)) (Fin 4) ℝ) (C : Matrix (Fin 4) (Fin (4 * n - 4)) ℝ)
        (B : Matrix (Fin 4) (Fin 4) ℝ),
        IsHadamard H → ¬ IsHadamard (fromBlocks H A C B)) := by
  sorry

end OMA.S_mo_282394
