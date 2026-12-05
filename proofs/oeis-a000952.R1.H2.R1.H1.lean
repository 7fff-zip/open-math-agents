import OMAReductions.R_oeis_a000952_R1_H2_R1

/-!
# Step H1 of oeis-a000952.R1.H2.R1: a quadratic character sum

For a finite field `F` of odd characteristic, its quadratic character `χ` and `d ≠ 0`,
`∑ x, χ x * χ (x + d) = -1`. For `x ≠ 0`, `χ x * χ (x + d) = χ (1 + d * x⁻¹)` (as `χ x ^ 2 = 1`),
and `x ↦ 1 + d * x⁻¹` is a bijection from `F \ {0}` onto `F \ {1}`; finally `∑ χ = 0` and
`χ 1 = 1`. (The same argument as the merged proof of oeis-a000952.R1.H1, for `ZMod p`.)
-/

theorem OMA.solution : OMA.R_oeis_a000952_R1_H2_R1.H1 := by
  intro F _ _ _ hF d hd
  have hsq : ∀ x : F, x ≠ 0 → quadraticChar F x * quadraticChar F x = 1 := fun x hx => by
    rw [← sq]; exact quadraticChar_sq_one hx
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), quadraticChar_zero, zero_mul,
    zero_add]
  have hterm : ∀ x ∈ (Finset.univ : Finset F).erase 0,
      quadraticChar F x * quadraticChar F (x + d) = quadraticChar F (1 + d * x⁻¹) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have h2 : x⁻¹ * (x + d) = 1 + d * x⁻¹ := by
      rw [mul_add, inv_mul_cancel₀ hx0, mul_comm x⁻¹ d]
    have hinv : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    calc
      quadraticChar F x * quadraticChar F (x + d)
          = quadraticChar F x * (quadraticChar F x * quadraticChar F x⁻¹) *
              quadraticChar F (x + d) := by rw [hinv, mul_one]
      _ = (quadraticChar F x * quadraticChar F x) *
            (quadraticChar F x⁻¹ * quadraticChar F (x + d)) := by ring
      _ = quadraticChar F (x⁻¹ * (x + d)) := by rw [hsq x hx0, one_mul, ← map_mul]
      _ = quadraticChar F (1 + d * x⁻¹) := by rw [h2]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ x ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (1 + d * x⁻¹) =
      ∑ y ∈ (Finset.univ : Finset F).erase 1, quadraticChar F y := by
    refine Finset.sum_bij (fun x _ => 1 + d * x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have h0 : d * x⁻¹ = 0 := by linear_combination heq
      exact absurd h0 (mul_ne_zero hd (inv_ne_zero hx0))
    · intro x1 _ x2 _ heq
      have hdx : d * x1⁻¹ = d * x2⁻¹ := by linear_combination heq
      exact inv_injective (mul_left_cancel₀ hd hdx)
    · intro y hy
      have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      refine ⟨d * (y - 1)⁻¹,
        Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hsub), Finset.mem_univ _⟩, ?_⟩
      field_simp
      ring
    · intro x _; rfl
  rw [hbij]
  have htot := quadraticChar_sum_zero hF
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1), map_one] at htot
  linarith
