import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1

import Mathlib.Tactic

/-!
Second reduction of the dyadic domination step `R1.H1`,
`sum_{n < 2^m} g n <= 2 * sum_{k < m} g (2^k)` eventually.

The sum below `2^m` is cut at the midpoint `2^(m-1)` and the single dominant order
`n = 2^(m-1)` is set aside: it is one of the summands of the cumulative 2-group count,
so it is bounded for free inside `main`. What remains is split into two tails:

* `H1`: the orders below `2^(m-1)` carry at most half of the cumulative count;
* `H2`: the dyadic window `(2^(m-1), 2^m)` carries at most half of it.

Each hypothesis bounds a proper part of the estimate (neither alone gives
`R1.H1`), and both exclude the dominant order; together with the free bound on
`g (2^(m-1))` they give `R1.H1` by additivity of the sum. `H2` is the
bounded-odd-cofactor range handled by Li-Qiao, arXiv:2610.14509v3, section 15.4;
`H1` is weaker than `R1.H1` one dyadic step down.
-/

open Filter
open scoped BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2

open Erdos1160

/-- Orders below `2^(m-1)` contribute at most half of the cumulative count of 2-groups. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * (∑ n ∈ Finset.Ico 1 (2 ^ (m - 1)), g n) ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- The dyadic window `(2^(m-1), 2^m)`, with the dominant order `2^(m-1)` removed,
contributes at most half of the cumulative count of 2-groups. -/
def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    2 * (∑ n ∈ Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m), g n) ≤ ∑ k ∈ Finset.range m, g (2 ^ k)

/-- Every order below `2^m` is the dominant order `2^(m-1)`, lies below it, or lies in
the open dyadic window above it. -/
lemma sum_Ico_split {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Ico 1 (2 ^ m), g n)
      = (∑ n ∈ Finset.Ico 1 (2 ^ (m - 1)), g n)
        + g (2 ^ (m - 1))
        + (∑ n ∈ Finset.Ico (2 ^ (m - 1) + 1) (2 ^ m), g n) := by
  have hm' : m = (m - 1) + 1 := by omega
  have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)
  have h3 : 2 ^ (m - 1) + 1 ≤ 2 ^ m := by
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      conv_lhs => rw [hm']
      rw [pow_succ]
      ring
    rw [hpow]
    omega
  have hsingle : (∑ n ∈ Finset.Ico (2 ^ (m - 1)) (2 ^ (m - 1) + 1), g n) = g (2 ^ (m - 1)) := by
    rw [Finset.sum_Ico_succ_top le_rfl (fun n => g n), Finset.Ico_self, Finset.sum_empty,
      Nat.zero_add]
  have hwin := Finset.sum_Ico_consecutive (fun n => g n)
    (show 2 ^ (m - 1) ≤ 2 ^ (m - 1) + 1 by omega) h3
  have hlow := Finset.sum_Ico_consecutive (fun n => g n) hp h2
  rw [← hlow, ← hwin, hsingle]
  omega

/-- The dominant order `2^(m-1)` is one of the summands of the cumulative 2-group count. -/
lemma top_le {m : ℕ} (hm : 1 ≤ m) :
    g (2 ^ (m - 1)) ≤ ∑ k ∈ Finset.range m, g (2 ^ k) := by
  refine Finset.single_le_sum (f := fun k => g (2 ^ k)) (fun i hi => Nat.zero_le _) ?_
  exact Finset.mem_range.mpr (by omega)

/-- Two half-bounds and the free bound on the dominant order give the full inequality. -/
lemma combine {a u t p : ℕ} (ha : 2 * a ≤ p) (hu : 2 * u ≤ p) (ht : t ≤ p) :
    a + t + u ≤ 2 * p := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R1.H1
  filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm
  rw [sum_Ico_split hm]
  exact combine hm1 hm2 (top_le hm)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R2
