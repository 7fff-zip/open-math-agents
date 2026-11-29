import Mathlib

/-!
# Independence of elements of a finite field over a subfield

Source: https://mathoverflow.net/questions/269929

Formalisation notes.
* The question: let a_1, ..., a_k be elements of the Galois field F_{q^n} of order q^n, with
  n ≥ k. Is it true that the k-by-k determinant whose i-th row is
  a_i, a_i^(q^(h_1)), ..., a_i^(q^(h_(k-1)))
  vanishes if and only if a_1, ..., a_k are linearly dependent over F_{q^m}, where
  m = gcd(h_1, ..., h_(k-1), n)? The asker notes that dependence obviously forces the
  determinant to vanish and asks whether the converse holds; we state the full equivalence.
* Conditions from the comments: after the reply that h_2 = h_1 gives a trivial
  counterexample, the asker adds that the h_j are all different; a further comment points out
  that h_j equal modulo n also give trivial counterexamples and doubts the claim even when they
  are different modulo n. Since a^(q^n) = a for every a in F_{q^n}, a column only depends on
  its exponent modulo n. We therefore assume the column exponents 0, h_1, ..., h_(k-1) are
  pairwise distinct modulo n. This implies that they are pairwise different, so the claim stated
  here is implied by the question's claim under either reading.
* Encoding. We write k = r + 1, so a : Fin (r + 1) → L and h : Fin r → ℕ lists
  h_1, ..., h_r; the column exponents are colExp h = (0, h_1, ..., h_r). The field F_{q^n} is
  any finite field L with q^n elements (all such fields are isomorphic). The subfield F_{q^m} of
  L is given as any finite field K with q^m elements together with an algebra map K → L: such a
  map is injective and its image is the unique subfield of L with q^m elements, so linear
  dependence over F_{q^m} is ¬ LinearIndependent K a. The gcd of h_1, ..., h_r and n is
  Nat.gcd n (Finset.univ.gcd h) (for r = 0 this is n, the gcd of n alone).
-/

namespace OMA.S_mo_269929

/-- The column exponents 0, h_1, ..., h_r. -/
def colExp {r : ℕ} (h : Fin r → ℕ) : Fin (r + 1) → ℕ := Fin.cons 0 h

/-- The (r + 1)-by-(r + 1) matrix whose (i, j) entry is a_i^(q^(e_j)), where e = colExp h. -/
def frobMatrix {L : Type} [Field L] (q : ℕ) {r : ℕ} (a : Fin (r + 1) → L) (h : Fin r → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) L :=
  Matrix.of fun i j => a i ^ q ^ colExp h j

theorem main : ∀ (q n r : ℕ) (L : Type) [Field L] [Finite L], Nat.card L = q ^ n →
    r + 1 ≤ n → ∀ h : Fin r → ℕ, Function.Injective (fun j => colExp h j % n) →
    ∀ (K : Type) [Field K] [Finite K] [Algebra K L],
      Nat.card K = q ^ Nat.gcd n (Finset.univ.gcd h) →
    ∀ a : Fin (r + 1) → L, (frobMatrix q a h).det = 0 ↔ ¬ LinearIndependent K a := by
  sorry

end OMA.S_mo_269929
