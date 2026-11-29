import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R4 of step CollatzConjecture.collatz_conjecture.R3.H2.R1.H3
-- Credit: @Twalways

/-!
# Mazur (2026) Critical Syracuse Weight-to-Density Principle on Dyadic Shells

In Lech Mazur's 2026 positive-density proof (`R3.H2`), each valid Syracuse trajectory `w : List ℕ`
from an odd source `m` to a target `b` satisfies the exact affine inequality
`3 ^ w.length * m < 2 ^ w.sum * b`, i.e. its critical weight satisfies
`3 ^ w.length / 2 ^ w.sum < b / m`.

For sources `m` lying in the dyadic shell `[2^(k-1), 2^k)`, every source therefore carries weight
at most `2 * b / 2^k`. Summing over any finite family of sources in `[2^(k-1), 2^k)` whose total
critical Syracuse weight stays bounded below by `1 / c0 > 0` immediately forces at least
`2^k / (2 * c0 * b)` distinct predecessors of `b` below `2^k` (positive lower dyadic density!):

* `H1` (**Mazur affine charge-to-density theorem**, provable unconditionally): any finite set `S`
  in `[2^(k-1), 2^k)` equipped with valid forward Syracuse trajectories `w : ℕ → List ℕ` to `b`
  satisfies `2^k * ∑_{m ∈ S} 3^(w m).length / 2^(w m).sum <= 2 * b * #{n < 2^k | n reaches b}`.
* `H2` (**Mazur 2026 critical Syracuse weight survival**): for every `b % 6 = 5`, there exist
  `c0 > 0` and `k0 >= 1` such that every dyadic shell `[2^(k-1), 2^k)` (`k >= k0`) supports a
  finite set of odd sources with valid Syracuse trajectories to `b` of total critical weight
  `>= 1 / c0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4

open CollatzConjecture
open Classical

/-- Mazur affine charge-to-density inequality: if every `m ∈ S ⊆ [2^(k-1), 2^k)` follows a valid
forward Syracuse trajectory `w m` to `b`, then the total critical weight `∑ 3^|w| / 2^(∑ w)` is
at most `(2 * b / 2^k) * #{n < 2^k | n reaches b}`. -/
def H1 : Prop :=
  ∀ (b k : ℕ) (S : Finset ℕ) (w : ℕ → List ℕ),
    0 < b → 1 ≤ k →
    (∀ m ∈ S, 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k ∧
      (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
        if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
        then ((3 * acc.1 + 1) / 2 ^ e, true)
        else (0, false)) (m, true) = (b, true)) →
    ((2 ^ k : ℕ) : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ) ≤
      ((2 * b : ℕ) : ℚ) *
        (((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card : ℚ)

/-- Mazur 2026 critical Syracuse weight survival on dyadic shells: for every `b % 6 = 5`, there
exist `c0 > 0` and `k0 >= 1` such that for all `k >= k0`, some finite source set `S ⊆ [2^(k-1), 2^k)`
with valid Syracuse trajectories to `b` has total critical weight at least `1 / c0`. -/
def H2 : Prop :=
  ∀ b : ℕ, b % 6 = 5 →
    ∃ c0 k0 : ℕ, 0 < c0 ∧ 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
      ∃ (S : Finset ℕ) (w : ℕ → List ℕ),
        (∀ m ∈ S, 2 ^ (k - 1) ≤ m ∧ m < 2 ^ k ∧
          (w m).foldl (fun (acc : ℕ × Bool) (e : ℕ) =>
            if acc.2 ∧ acc.1 % 2 = 1 ∧ 1 ≤ e ∧ 2 ^ e ∣ (3 * acc.1 + 1)
            then ((3 * acc.1 + 1) / 2 ^ e, true)
            else (0, false)) (m, true) = (b, true)) ∧
        (1 : ℚ) ≤ (c0 : ℚ) * ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1.H3 := by
  intro h1 h2 b hb5
  have hb_pos : 0 < b := by omega
  obtain ⟨c0, k0, hc0, hk0, hsurv⟩ := h2 b hb5
  refine ⟨2 * c0 * b, k0, by nlinarith, fun k hk => ?_⟩
  obtain ⟨S, w, hSw, hmass⟩ := hsurv k hk
  have hcharge := h1 b k S w hb_pos (le_trans hk0 hk) hSw
  set W : ℚ := ∑ m ∈ S, ((3 ^ (w m).length : ℕ) : ℚ) / ((2 ^ (w m).sum : ℕ) : ℚ)
  set C : ℕ := ((Finset.range (2 ^ k)).filter (fun n => ∃ t : ℕ, collatzStep^[t] n = b)).card
  have hq : ((2 ^ k : ℕ) : ℚ) ≤ ((2 * c0 * b * C : ℕ) : ℚ) := by
    have h1' : ((2 ^ k : ℕ) : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) * ((c0 : ℚ) * W) :=
      le_mul_of_one_le_right (by positivity) hmass
    have h2' : ((2 ^ k : ℕ) : ℚ) * ((c0 : ℚ) * W) = (c0 : ℚ) * (((2 ^ k : ℕ) : ℚ) * W) := by ring
    have h3' : (c0 : ℚ) * (((2 ^ k : ℕ) : ℚ) * W) ≤ (c0 : ℚ) * (((2 * b : ℕ) : ℚ) * (C : ℚ)) :=
      mul_le_mul_of_nonneg_left (by convert hcharge) (by positivity)
    have h4' : (c0 : ℚ) * (((2 * b : ℕ) : ℚ) * (C : ℚ)) = ((2 * c0 * b * C : ℕ) : ℚ) := by
      push_cast; ring
    linarith only [h1', h2', h3', h4']
  have hnat : 2 ^ k ≤ 2 * c0 * b * C := by exact_mod_cast hq
  exact hnat

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R4
