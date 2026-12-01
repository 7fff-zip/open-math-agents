import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3_H3_R1

/-!
# Step `H1` of `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R3.H3.R1`

A `k`-AP-free subset `E` of `ZMod p` (`p` prime, `p ≤ 2 M`, `k ≥ 2`) has `E.card ≤ 2 * r k M`.

This file registers, as the proof of the step, the theorem `prove_H1` that the merged
reduction file already contains: lift `E` to `{x.val + 1}` inside `[1, p]` (an integer
`k`-AP there maps to a `k`-AP in `ZMod p` with nonzero difference, since the difference is
less than `p`), so `E.card ≤ r k p`; then split `[1, p] ⊆ [1, 2 M]` into two blocks of
length `M`, each `k`-AP-free after translation, so `r k p ≤ 2 * r k M`.
No new mathematics is added here.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3_H3_R1.H1 := by
  exact OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3_H3_R1.prove_H1
