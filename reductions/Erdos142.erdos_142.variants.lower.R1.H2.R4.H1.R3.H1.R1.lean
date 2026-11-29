import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3

/-!
A translate cover turns a coloring theorem into a density bound. Use one
color per shift. A monochromatic progression then translates into B by a
single shift, preserving its positive common difference.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1

/-- Equation (1.3) of *Quasipolynomial Bounds for Arithmetic Progressions*
gives this multicolor van der Waerden bound. With (j + 1)^4 colors, the
logarithm of the sufficient length is bounded by a fixed power of
1 + log (j + 1), which grows more slowly than j. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ J : ℕ, ∀ j ≥ J, ∀ color : ℕ → Fin ((j + 1) ^ 4),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d < 4 ^ j ∧ color (a + i * d) = color a

/-- A translate cover of an interval. To prove it, choose each shift
uniformly from the 2N integers in (t - N, t + N]. For each x < N, all
shifts b - x with b in B lie in this interval. The expected number missed
is at most N exp (-m |B| / (2N)), which is below one. -/
def H2 : Prop :=
  ∀ N t s m : ℕ, 0 < N → N ≤ t → N ≤ 4 ^ s →
    ∀ B : Set ℕ, B ⊆ Set.Ioc t (t + N) → 4 * (s + 1) * N ≤ m * B.ncard →
      ∃ (shift : Fin m → ℕ) (color : ℕ → Fin m),
        ∀ x < N, x + shift (color x) ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3.H1 := by
  intro hRamsey hCover k hk
  obtain ⟨J, hJ⟩ := hRamsey k hk
  let C : ℕ := max 4 ((J + 1) ^ 3)
  refine ⟨(C : ℝ), ?_⟩
  intro j B hB hfree
  suffices h : (j + 1) ^ 3 * B.ncard ≤ C * 4 ^ j by exact_mod_cast h
  by_cases hj : J ≤ j
  · apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 4 ((J + 1) ^ 3)))
    by_contra! hlarge
    have hmass : 4 * (j + 1) * 4 ^ j ≤ (j + 1) ^ 4 * B.ncard := by
      calc
        4 * (j + 1) * 4 ^ j = (j + 1) * (4 * 4 ^ j) := by ring
        _ ≤ (j + 1) * ((j + 1) ^ 3 * B.ncard) := Nat.mul_le_mul_left _ hlarge.le
        _ = (j + 1) ^ 4 * B.ncard := by ring
    have hblock : B ⊆ Set.Ioc (4 * 4 ^ j) (4 * 4 ^ j + 4 ^ j) := by
      simpa only [show 4 * 4 ^ j + 4 ^ j = 5 * 4 ^ j by ring] using hB
    obtain ⟨shift, color, hhit⟩ := hCover (4 ^ j) (4 * 4 ^ j) j ((j + 1) ^ 4)
      (by positivity) (by omega) le_rfl B hblock hmass
    obtain ⟨a, d, hd, hmono⟩ := hJ j hj color
    refine hfree ⟨a + shift (color a), d, hd, ?_⟩
    intro i hi
    obtain ⟨hx, hc⟩ := hmono i hi
    have hh := hhit _ hx
    rw [hc] at hh
    simpa only [Nat.add_right_comm] using hh
  · have hcard := Set.ncard_le_ncard hB (Set.finite_Ioc _ _)
    rw [Set.ncard_Ioc_nat] at hcard
    have hb : B.ncard ≤ 4 ^ j := by omega
    have hw : (j + 1) ^ 3 ≤ (J + 1) ^ 3 := Nat.pow_le_pow_left (by omega) _
    exact Nat.mul_le_mul (hw.trans (le_max_right _ _)) hb

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1
