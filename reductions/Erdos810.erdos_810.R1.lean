import FormalConjectures.ErdosProblems.«810»

-- Reduction Erdos810.erdos_810.R1 of Erdős Problem 810
-- Credit: @Oceanswave

/-!
# Dyadic-Scale and Isolated-Vertex Padding Reduction of Erdős Problem 810

Reduces Erdős Problem 810 (existence of dense `n`-vertex graphs with `≥ ε n^2` edges and an
`n`-edge-coloring where every `C_4` is rainbow) to power-of-two vertex counts `2 ^ k`:
1. `H1`: **Isolated-Vertex Padding Preserving Edge Count and `C_4`-Rainbow Coloring** — any
   `m`-vertex `C_4`-rainbow-colored graph (`1 ≤ m ≤ n`) embeds into `Fin n` with identical edge
   count and preserved `C_4`-rainbow coloring using `n` colors.
2. `H2`: **Power-of-Two Dense `C_4`-Rainbow Constructions** — existence of `ε > 0` such that
   eventually every `Fin (2 ^ k)` admits a graph with `≥ ε (2 ^ k)^2` edges and a `C_4`-rainbow
   `2 ^ k`-coloring.
-/

namespace OMA.R_Erdos810_erdos_810_R1

open Filter
open scoped Classical

/-- Isolated-vertex padding preserves edge count and `C_4`-rainbow edge colorings when extending
from `Fin m` to `Fin n` (`1 ≤ m ≤ n`). -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∀ (G : SimpleGraph (Fin m)) (color : Fin m → Fin m → Fin m),
      Erdos810.C4RainbowColoring G color →
      ∃ (G' : SimpleGraph (Fin n)) (color' : Fin n → Fin n → Fin n),
        G.edgeSet.ncard = G'.edgeSet.ncard ∧ Erdos810.C4RainbowColoring G' color'

/-- Power-of-two dense `C_4`-rainbow graphs: there exists `ε > 0` such that eventually every
`2 ^ k` admits a graph on `Fin (2 ^ k)` with at least `ε * (2 ^ k)^2` edges and a `C_4`-rainbow
`2 ^ k`-coloring. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
    ∃ (G : SimpleGraph (Fin (2 ^ k))) (color : Fin (2 ^ k) → Fin (2 ^ k) → Fin (2 ^ k)),
      ε * ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (G.edgeSet.ncard : ℝ) ∧ Erdos810.C4RainbowColoring G color

theorem main : H1 → H2 → type_of% @Erdos810.erdos_810 := by
  intro h1 h2
  obtain ⟨ε, hε, hev⟩ := h2
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨ε / 4, by positivity, eventually_atTop.mpr ⟨2 ^ K, fun n hn => ?_⟩⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos K) hn
  let k : ℕ := Nat.log 2 n
  have hkK : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hm_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  obtain ⟨G, color, hedges, hcol⟩ := hK k hkK
  obtain ⟨G', color', heq, hcol'⟩ := h1 (2 ^ k) n (Nat.two_pow_pos k) hm_le G color hcol
  refine ⟨G', color', ?_, hcol'⟩
  have h2m : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have : n ≤ 2 * 2 ^ k := by rw [pow_succ, mul_comm] at hn_lt; omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [← heq]
  nlinarith

end OMA.R_Erdos810_erdos_810_R1
