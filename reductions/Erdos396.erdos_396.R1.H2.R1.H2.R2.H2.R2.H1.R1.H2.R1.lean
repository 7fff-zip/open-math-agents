import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1
import Mathlib

/-!
# The pair test as a carry test (`R1.H2.R1.H2.R2.H2.R2.H1.R1.H2.R1`)

The step is a relative density bound: among the centres `m` in `G` (largest-prime test passed),
a fixed fraction also pass the pair test, which for sites `t = p (q u)` asks
`p ∣ (q u).centralBinom`.

`H1` is the carry direction of Kummer's theorem: if `v + v` has a carry at base-`p` place `j ≥ 1`,
that is `p ^ j ≤ 2 (v % p ^ j)`, then `p` divides `v.centralBinom`.

`H2` is the step with the pair test written as such a carry for `v = q u`. By `H1` every centre
counted by `H2` is counted by the step, so `H2` gives the step. (By Kummer's theorem the two
tests are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1

open Finset

/-- A carry in `v + v` at a base-`p` place `j ≥ 1` makes `p` divide `v.centralBinom`. -/
def H1 : Prop :=
  ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

/-- The step with the pair test written as a carry of `q u + q u` in base `p`. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let G := ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p ∣ (t/p).centralBinom))
    G.card ≤ D * (G.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p q u : ℕ,
        p.Prime → q.Prime → p < q → 17 < p → N < p^k →
        (∀ r : ℕ, r.Prime → r ∣ t → r ≤ q) → p^2 < t →
        t = p*(q*u) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((q*u) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1.H2 := by
  classical
  rintro h1 ⟨D, hD⟩
  refine ⟨D, fun k hk => ?_⟩
  obtain ⟨J, hJ⟩ := hD k hk
  refine ⟨J, fun N hN => ?_⟩
  refine (hJ N hN).trans (Nat.mul_le_mul_left D (card_le_card ?_))
  intro m hm
  rw [mem_filter] at hm ⊢
  refine ⟨hm.1, fun t ht p q u hp hq hpq h17 hNp hr hsq he => ?_⟩
  obtain ⟨j, hj, hc⟩ := hm.2 t ht p q u hp hq hpq h17 hNp hr hsq he
  exact h1 p (q * u) j hp hj hc

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H2_R1
