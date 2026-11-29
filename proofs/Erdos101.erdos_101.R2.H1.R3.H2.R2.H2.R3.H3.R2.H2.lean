import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R2
-- Credit: @joffewilliam
-- Menelaus in coordinates: the cross product of w' - w and w'' - w, scaled by (1 - a₂) a₃, equals
-- (a₁ (1 - a₃) + (1 - a₁) a₂) times the cross product of y - x and z - x. The first is zero
-- because w, w', w'' are collinear, and the last factor is nonzero because x, y, z are not.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R2.H2 := by
  intro x y z w w' w'' hxyz hw a₁ a₂ a₃ h1 h2 h3 ha1 ha3
  have hD : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
    intro hD
    apply hxyz
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    by_cases hyx : y = x
    · refine ⟨x, z - x, fun p hp => ?_⟩
      rcases hp with h | h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨0, by rw [h, hyx]; simp⟩
      · refine ⟨1, ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [h]; simp
    · obtain ⟨k, hk⟩ : ∃ k : Fin 2, y k - x k ≠ 0 := by
        by_contra hc
        apply hyx
        ext i
        have : y i - x i = 0 := by
          by_contra h
          exact hc ⟨i, h⟩
        linarith
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (z k - x k) / (y k - x k) := ⟨_, rfl⟩
      have htk : t * (y k - x k) = z k - x k := by
        rw [ht]
        exact div_mul_cancel₀ _ hk
      have hz : ∀ i : Fin 2, z i - x i = t * (y i - x i) := by
        intro i
        have hcross : (z i - x i) * (y k - x k) = (z k - x k) * (y i - x i) := by
          have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
          rcases two i with hi | hi <;> rcases two k with hk' | hk' <;> rw [hi, hk'] <;>
            first
              | ring1
              | linear_combination hD
              | linear_combination (-1 : ℝ) * hD
        apply mul_right_cancel₀ hk
        rw [hcross, ← htk]
        ring
      refine ⟨x, y - x, fun p hp => ?_⟩
      rcases hp with h | h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨1, by rw [h]; simp⟩
      · refine ⟨t, ?_⟩
        rw [Set.mem_singleton_iff] at h
        rw [h]
        ext i
        have := hz i
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linarith
  have hC : (w' 0 - w 0) * (w'' 1 - w 1) - (w' 1 - w 1) * (w'' 0 - w 0) = 0 := by
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hw
    obtain ⟨p, v, hp⟩ := hw
    obtain ⟨r, hr⟩ := hp w (by simp)
    obtain ⟨s, hs⟩ := hp w' (by simp)
    obtain ⟨u, hu⟩ := hp w'' (by simp)
    rw [hr, hs, hu]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e1 : ∀ i : Fin 2, w i = a₁ * x i + (1 - a₁) * y i := by
    intro i
    rw [h1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e2 : ∀ i : Fin 2, (1 - a₂) * w' i = z i - a₂ * x i := by
    intro i
    have : z i = a₂ * x i + (1 - a₂) * w' i := by
      rw [h2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have e3 : ∀ i : Fin 2, a₃ * w'' i = z i - (1 - a₃) * y i := by
    intro i
    have : z i = a₃ * w'' i + (1 - a₃) * y i := by
      rw [h3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have key : (a₁ * (1 - a₃) + (1 - a₁) * a₂) *
      ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
    have f : ∀ i : Fin 2, (1 - a₂) * (w' i - w i)
        = z i - a₂ * x i - (1 - a₂) * (a₁ * x i + (1 - a₁) * y i) := by
      intro i
      rw [mul_sub, e2 i, e1 i]
    have g : ∀ i : Fin 2, a₃ * (w'' i - w i)
        = z i - (1 - a₃) * y i - a₃ * (a₁ * x i + (1 - a₁) * y i) := by
      intro i
      rw [mul_sub, e3 i, e1 i]
    have scaled : ((1 - a₂) * (w' 0 - w 0)) * (a₃ * (w'' 1 - w 1))
        - ((1 - a₂) * (w' 1 - w 1)) * (a₃ * (w'' 0 - w 0)) = 0 := by
      linear_combination ((1 - a₂) * a₃) * hC
    rw [f 0, f 1, g 0, g 1] at scaled
    linear_combination scaled
  have hE : a₁ * (1 - a₃) + (1 - a₁) * a₂ = 0 := (mul_eq_zero.1 key).resolve_right hD
  have hden : a₁ * (1 - a₃) ≠ 0 := mul_ne_zero ha1 (sub_ne_zero.2 (Ne.symm ha3))
  rw [div_eq_iff hden]
  linear_combination hE
