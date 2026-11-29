import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R1
import Mathlib.Combinatorics.Pigeonhole

/-!
Restrict the coloring to an initial interval with exactly `2 ^ s * m` points.
At most `2 ^ s` colors occur, so one color class contains at least `m` points.
The dyadic density theorem supplies the progression inside this class.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1

open Filter

/-- The quasipolynomial density threshold on a dyadic sequence of intervals.
At density at least one in two to the power s, the logarithm of the required
interval length is polynomial in s (Quasipolynomial Bounds for Arithmetic
Progressions, Theorem 1.1). The product makes the density cutoff integral. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ s : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ s * 2 ^ (s ^ C)) →
      2 ^ (s ^ C) ≤ A.card → ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

/-- The dyadic scale can accommodate all colors while its test interval
still fits in the ambient interval. One can take s of order log log N. -/
def H2 : Prop :=
  ∀ C s₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∃ s : ℕ, s₀ ≤ s ∧
    (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 ≤ 2 ^ s ∧ 2 ^ s * 2 ^ (s ^ C) ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1.H1 := by
  intro hdensity hscale k hk
  obtain ⟨C, hC⟩ := hdensity k hk
  obtain ⟨s₀, h₀⟩ := eventually_atTop.1 hC
  filter_upwards [hscale C s₀] with N hN
  obtain ⟨s, hs, hcolors, hfit⟩ := hN
  intro c
  let q := (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4
  let m : ℕ := 2 ^ (s ^ C)
  let I := Finset.Icc 1 (2 ^ s * m)
  have hcap : (Finset.univ : Finset (Fin q)).card * m ≤ I.card := by
    simpa [I, Nat.card_Icc] using Nat.mul_le_mul_right m hcolors
  have hq : 0 < q := by dsimp [q]; positivity
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := c) (fun _ _ => Finset.mem_univ _) hne hcap
  obtain ⟨a, d, hd, hterms⟩ := h₀ s hs (I.filter fun x => c x = t)
    (Finset.filter_subset _ _) ht
  have ha : c a = t := by
    simpa using (Finset.mem_filter.mp (hterms 0 (by omega))).2
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hI, hcolor⟩ := Finset.mem_filter.mp (hterms i hi)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
  exact ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hfit⟩, hcolor.trans ha.symm⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R1_H1_R1
