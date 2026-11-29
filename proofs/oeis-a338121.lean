import OMAStatements.S_oeis_a338121
import Mathlib

open OMA.S_oeis_a338121

private theorem small {u : ℕ} (h : u^2 ≤ 22) : u < 5 := by
  by_contra! hn
  have hh := Nat.pow_le_pow_left hn 2
  omega

private theorem no_quad : ∀ x y z w : Fin 5, x.val + y.val = 4 →
    x.val^2 + y.val^2 + z.val^2 + w.val^2 ≠ 22 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338121.main) := by
  intro h
  have hp : P 22 := by
    refine ⟨by decide, by decide, ?_⟩
    rintro ⟨k, _, hk, x, _, y, _, z, _, w, _, hxy, hs⟩
    have hx : x < 5 := small (by omega)
    have hy : y < 5 := small (by omega)
    have hz : z < 5 := small (by omega)
    have hw : w < 5 := small (by omega)
    have hh : k = 1 := by
      by_contra hne
      have htwo : 2 ≤ k := by omega
      have hl : 4^2 ≤ 4^k := Nat.pow_le_pow_right (by decide) htwo
      omega
    subst k
    exact no_quad ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩ hxy hs
  exact (by decide : 22 ∉ ({1,2,3,4,5,7,31,43,67,79,85,87,103,115,475,643,1015,1399,1495,1723,1819,1939,1987} : Finset ℕ))
    ((h 22).mp hp)