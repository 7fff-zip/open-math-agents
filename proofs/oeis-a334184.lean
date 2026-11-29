import OMAStatements.S_oeis_a334184
import Mathlib

/-!
Disproof: row 57 is not unimodal (Michael De Vlieger's counterexample, A334238).
The levels of 57 are {57}, {38, 54}, {19, 27, 36}, {18, 24}, {9, 12, 16}, ..., so the widths
start 1, 2, 3, 2, 3: a strict decrease from level 2 to level 3 followed by a strict increase
from level 3 to level 4, which no choice of peak allows.
The widths are computed by kernel `decide` after replacing `Nat.primeFactors x` by the
equivalent bounded filter of primes dividing `x`.
-/

namespace OMA.A334184Disproof

open OMA.S_oeis_a334184

theorem pf_eq (x : ℕ) :
    x.primeFactors = (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ∣ x) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hd, hx⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd), hp, hd⟩
  · rintro ⟨hlt, hp, hd⟩
    refine ⟨hp, hd, ?_⟩
    rintro rfl
    have := hp.two_le
    omega

/-- `level` with `primeFactors` replaced by a bounded filter. -/
def lv (n : ℕ) : ℕ → Finset ℕ
  | 0 => {n}
  | k + 1 => (lv n k).biUnion (fun x =>
      ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ∣ x)).image (fun p => x - x / p))

theorem lv_eq (n : ℕ) : ∀ k, level n k = lv n k
  | 0 => rfl
  | k + 1 => by
    rw [level, lv, lv_eq n k]
    congr 1
    funext x
    rw [pf_eq]

theorem w2 : width 57 2 = 3 := by rw [width, lv_eq]; decide +kernel

theorem w3 : width 57 (2 + 1) = 2 := by rw [width, lv_eq]; decide +kernel

theorem w4 : width 57 (3 + 1) = 3 := by rw [width, lv_eq]; decide +kernel

theorem not_unimodal : ¬ unimodal 57 := by
  rintro ⟨peak, h1, h2⟩
  by_cases hp : peak ≤ 2
  · have := h2 3 (by omega)
    rw [w4, show (3 : ℕ) = 2 + 1 from rfl, w3] at this
    omega
  · have := h1 2 (by omega)
    rw [w2, w3] at this
    omega

end OMA.A334184Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334184.main) := by
  intro h
  exact OMA.A334184Disproof.not_unimodal (h 57 (by norm_num))
