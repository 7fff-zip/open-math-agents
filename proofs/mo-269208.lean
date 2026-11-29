import OMAStatements.S_mo_269208
import Mathlib

-- Counterexample: d₀ = 2, d₁ = 1, d₂ = 2, W₁ = 0, W₂ = e₁ (a column), so R = 0, and
-- ε = 1/2. For any δ > 0 the rank-one matrix P = (δ/2) e₂ e₁ᵀ is δ-close to R. If
-- V₂ V₁ = P with V₂ within 1/2 of e₁, then the first entry of V₂ is nonzero, so the
-- (1,1) entry 0 of P forces V₁ = 0, contradicting the (2,1) entry δ/2 ≠ 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269208.main) := by
  intro h
  let W₁ : Matrix (Fin 1) (Fin 2) ℝ := 0
  let W₂ : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 0 then 1 else 0
  have hR : W₂ * W₁ = 0 := by simp [W₁]
  obtain ⟨δ, hδ, hP⟩ := h 2 1 2 W₁ W₂ (by rw [hR]; simp) (1 / 2) (by norm_num)
  let P : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then δ / 2 else 0
  let C : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i = 1 then 1 else 0
  let Rw : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then δ / 2 else 0
  have hPfac : P = C * Rw := by
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [P, C, Rw]
  have hrank : P.rank ≤ min 2 (min 1 2) := by
    rw [hPfac]
    calc (C * Rw).rank ≤ C.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 1 := Matrix.rank_le_width C
      _ = min 2 (min 1 2) := by norm_num
  have hclose : ∀ i j, |P i j - (W₂ * W₁) i j| < δ := by
    intro i j
    rw [hR, Matrix.zero_apply, sub_zero]
    fin_cases i <;> fin_cases j
    all_goals simp only [P]
    all_goals norm_num
    all_goals (try rw [abs_of_pos (by linarith)])
    all_goals linarith
  obtain ⟨V₁, V₂, hV, -, h2⟩ := hP P hclose hrank
  have e00 : V₂ 0 0 * V₁ 0 0 = 0 := by
    have := congrFun (congrFun hV 0) 0
    simpa [Matrix.mul_apply, P] using this
  have e10 : V₂ 1 0 * V₁ 0 0 = δ / 2 := by
    have := congrFun (congrFun hV 1) 0
    simpa [Matrix.mul_apply, P] using this
  have hv : 1 / 2 < V₂ 0 0 := by
    have h20 := h2 0 0
    have hw : W₂ 0 0 = 1 := by simp [W₂]
    rw [hw, abs_lt] at h20
    linarith [h20.1]
  have hz : V₁ 0 0 = 0 := by
    rcases mul_eq_zero.1 e00 with h0 | h0
    · linarith
    · exact h0
  rw [hz, mul_zero] at e10
  linarith
