import Mathlib

namespace OMA.S_mo_491610

/-- The finite set `S` of points of `𝔽_q^n` lies in a single flat of dimension `d`, that is,
its affine span has dimension at most `d`. -/
def InFlat {q n : ℕ} (S : Finset (Fin n → ZMod q)) (d : ℕ) : Prop :=
  Module.rank (ZMod q) (vectorSpan (ZMod q) (S : Set (Fin n → ZMod q))) ≤ d

/-- `A` is `m`-general: it has at least `m` points and no `m` of them lie in a single
`(m - 2)`-dimensional flat. -/
def IsGeneral {q n : ℕ} (m : ℕ) (A : Finset (Fin n → ZMod q)) : Prop :=
  m ≤ A.card ∧ ∀ S ⊆ A, S.card = m → ¬ InFlat S (m - 2)

open Classical in
/-- `mult_A(p)`: the number of `m`-element subsets of `A ∪ {p}` lying in a single
`(m - 2)`-dimensional flat. -/
noncomputable def mult {q n : ℕ} (m : ℕ) (A : Finset (Fin n → ZMod q))
    (p : Fin n → ZMod q) : ℕ :=
  ((insert p A).powerset.filter (fun S => S.card = m ∧ InFlat S (m - 2))).card

/-- For some prime `q > 2` there are `k > 0` and an `m`-general proper subset `A` of `𝔽_q^n`
(with `3 ≤ m ≤ n + 2`) such that `mult_A(p) = k` for every point `p` outside `A`. -/
theorem main :
    ∃ (q n m k : ℕ) (A : Finset (Fin n → ZMod q)),
      q.Prime ∧ 2 < q ∧ 3 ≤ m ∧ m ≤ n + 2 ∧ IsGeneral m A ∧ (∃ p, p ∉ A) ∧ 0 < k ∧
        ∀ p, p ∉ A → mult m A p = k := by
  sorry

end OMA.S_mo_491610
