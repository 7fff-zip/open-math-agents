import Mathlib

/-!
# Classification of antiholomorphic involutions of complex projective space `ℂℙⁿ`

Source: https://mathoverflow.net/questions/168765

An antiholomorphic involution of `ℂℙⁿ` is represented in homogeneous coordinates by a map
`[z] ↦ [conj (A z)]` for an invertible matrix `A ∈ GL_{n+1}(ℂ)` satisfying `conj(A) * A = λ • I`
for some nonzero `λ ∈ ℂ`. Two matrices `A, B ∈ GL_{n+1}(ℂ)` represent conjugate antiholomorphic
involutions under `PGL_{n+1}(ℂ)` if and only if there exist `P ∈ GL_{n+1}(ℂ)` and `c ∈ ℂˣ`
such that `conj(P) * A = c • (B * P)`.

We classify all conjugacy classes for every `n`:
- For even `n = 2k` (`n + 1 = 2k + 1`), there is a unique conjugacy class, represented by `I`.
- For odd `n = 2k + 1` (`n + 1 = 2(k + 1)`), there are exactly two conjugacy classes,
  represented by `I` and the standard block-diagonal symplectic matrix `J` with `2 × 2` blocks
  `[[0, 1], [-1, 0]]`, and these two classes are distinct.
-/

namespace OMA.S_mo_168765

/-- Entrywise complex conjugate of a complex matrix. -/
def conjMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  A.map star

/-- Two invertible matrices `A, B` represent `PGL`-conjugate antiholomorphic maps
`[z] ↦ [conj (A z)]` and `[z] ↦ [conj (B z)]` on projective space. -/
def ProjConjEquiv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) ℂ) (c : ℂ),
    IsUnit P.det ∧ c ≠ 0 ∧ conjMat P * A = c • (B * P)

/-- Standard block-diagonal symplectic matrix of size `2m × 2m` with `2 × 2` blocks
`[[0, 1], [-1, 0]]`. -/
def stdSympMat (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
    else if i.val % 2 = 1 ∧ i.val = j.val + 1 then -1
    else 0

/-- Complete classification of antiholomorphic involutions on `ℂℙⁿ`:
1. For even `n = 2k`, every involution is `PGL`-conjugate to the identity `I`.
2. For odd `n = 2k + 1`, every involution is `PGL`-conjugate to either `I` or `stdSympMat (k + 1)`,
   and `I` is not `PGL`-conjugate to `stdSympMat (k + 1)`. -/
theorem main :
    (∀ (k : ℕ) (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ),
      IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
      ProjConjEquiv A 1) ∧
    (∀ (k : ℕ),
      (∀ (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ),
        IsUnit A.det → (∃ lam : ℂ, lam ≠ 0 ∧ conjMat A * A = lam • 1) →
        ProjConjEquiv A 1 ∨ ProjConjEquiv A (stdSympMat (k + 1))) ∧
      ¬ ProjConjEquiv (1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ)
        (stdSympMat (k + 1))) := by
  sorry

end OMA.S_mo_168765
