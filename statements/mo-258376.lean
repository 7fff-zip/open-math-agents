import Mathlib

/-!
Use rational basis matrices and write the two targets in their respective basis
coordinates a and b. This parametrizes every integral target since an invertible
rational matrix has a rational inverse. Real coefficients give exactly the same
event as rational coefficients: a=b and all nonzero coordinates are sampled.
For support size d ≤ k the probability is choose(N-d,k-d)/choose(N,k); otherwise
it is zero. With sampling fraction tending to zero (in particular polynomially
many of 2^n columns), it stays bounded away from zero iff both targets eventually
vanish. The result is independent of the entry size bound.

Source: https://mathoverflow.net/questions/258376
-/

namespace OMA.S_mo_258376

open Filter
open scoped Topology

def success {K : Type} [Field K] {N : ℕ} (A B : Matrix.GeneralLinearGroup (Fin N) K)
    (a b : Fin N → K) (s : Finset (Fin N)) : Prop :=
  ∃ r : Fin N → K, (∀ i, i ∉ s → r i = 0) ∧
    A.val.mulVec r = A.val.mulVec a ∧ B.val.mulVec r = B.val.mulVec b

def supp {N : ℕ} (a : Fin N → ℚ) : Finset (Fin N) := Finset.univ.filter (fun i => a i ≠ 0)

noncomputable def prob {N : ℕ} (k : ℕ) (a b : Fin N → ℚ) : ℝ :=
  (((Finset.univ.powersetCard k).filter (fun s => a = b ∧ supp a ⊆ s)).card : ℝ) / N.choose k

theorem main : (∀ (N k : ℕ) (A B : Matrix.GeneralLinearGroup (Fin N) ℚ) (a b : Fin N → ℚ),
      (∀ s, (success A B a b s ↔ a = b ∧ supp a ⊆ s) ∧
        (success (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) A)
          (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) B) (fun i => (a i : ℝ))
          (fun i => (b i : ℝ)) s ↔ success A B a b s)) ∧
      prob k a b = (if a = b ∧ (supp a).card ≤ k then
        (((N - (supp a).card).choose (k - (supp a).card) : ℕ) : ℝ) / N.choose k else 0)) ∧
    (∀ (N k : ℕ → ℕ) (a b : (n : ℕ) → Fin (N n) → ℚ),
      (∀ᶠ n in atTop, 0 < N n ∧ k n ≤ N n) →
      Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 0) →
      ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ prob (k n) (a n) (b n)) ↔
        ∀ᶠ n in atTop, a n = 0 ∧ b n = 0)) := by sorry

end OMA.S_mo_258376
