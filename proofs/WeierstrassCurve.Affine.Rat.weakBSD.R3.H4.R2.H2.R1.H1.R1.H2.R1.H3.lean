import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H3`:
Second-order linear recurrence bound `|x k| ≤ (k + 1) * q ^ k` when `1 ≤ q` and `|a| ≤ q`.
Credit: @7fff-zip.
-/

namespace RecurrenceBoundProof

private lemma roots_of_bound {a q : ℝ} (hq : 1 ≤ q) (ha : |a| ≤ q) :
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ q ∧ ‖β‖ ≤ q := by
  have hq0 : 0 ≤ q := by linarith
  by_cases hD : a ^ 2 ≤ 4 * q
  · set d : ℝ := Real.sqrt (4 * q - a ^ 2)
    have hd_nn : 0 ≤ 4 * q - a ^ 2 := by linarith
    have hd_sq : d ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt hd_nn
    set α : ℂ := ⟨a / 2, d / 2⟩
    set β : ℂ := ⟨a / 2, -(d / 2)⟩
    have hsum : α + β = (a : ℂ) := by
      apply Complex.ext <;> simp [α, β] <;> ring
    have hprod : α * β = (q : ℂ) := by
      apply Complex.ext
      · simp [α, β]; nlinarith
      · simp [α, β]; ring
    have hα_sq : ‖α‖ ^ 2 = q := by
      dsimp [α]
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have hβ_sq : ‖β‖ ^ 2 = q := by
      dsimp [β]
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have hq_sq : q ≤ q ^ 2 := by nlinarith
    have hα_le : ‖α‖ ≤ q := by nlinarith [norm_nonneg α]
    have hβ_le : ‖β‖ ≤ q := by nlinarith [norm_nonneg β]
    exact ⟨α, β, hsum, hprod, hα_le, hβ_le⟩
  · have hD' : 4 * q < a ^ 2 := lt_of_not_ge hD
    set d : ℝ := Real.sqrt (a ^ 2 - 4 * q)
    have hd_nn : 0 ≤ a ^ 2 - 4 * q := by linarith
    have hd_sq : d ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt hd_nn
    have hd_pos : 0 ≤ d := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 ≤ q ^ 2 := by
      rcases abs_le.mp ha with ⟨ha1, ha2⟩
      nlinarith
    have hd_le_q : d ≤ q := by nlinarith
    set r₁ : ℝ := (a + d) / 2
    set r₂ : ℝ := (a - d) / 2
    have hr₁ : |r₁| ≤ q := by
      rcases abs_le.mp ha with ⟨ha1, ha2⟩
      exact abs_le.mpr ⟨by dsimp [r₁]; linarith, by dsimp [r₁]; linarith⟩
    have hr₂ : |r₂| ≤ q := by
      rcases abs_le.mp ha with ⟨ha1, ha2⟩
      exact abs_le.mpr ⟨by dsimp [r₂]; linarith, by dsimp [r₂]; linarith⟩
    refine ⟨(r₁ : ℂ), (r₂ : ℂ), ?_, ?_, ?_, ?_⟩
    · rw [← Complex.ofReal_add]; congr 1; dsimp [r₁, r₂]; ring
    · rw [← Complex.ofReal_mul]; congr 1; dsimp [r₁, r₂]; nlinarith
    · simpa [Complex.norm_real] using hr₁
    · simpa [Complex.norm_real] using hr₂

private def geomSum (α β : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)

private lemma geomSum_succ (α β : ℂ) (k : ℕ) :
    geomSum α β (k + 1) = α * geomSum α β k + β ^ (k + 1) := by
  unfold geomSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ']
  ring

private lemma geomSum_rec (α β : ℂ) (k : ℕ) :
    geomSum α β (k + 2) = (α + β) * geomSum α β (k + 1) - (α * β) * geomSum α β k := by
  rw [geomSum_succ α β (k + 1), geomSum_succ α β k]
  ring

private lemma eq_geomSum {a q : ℝ} {x : ℕ → ℝ} {α β : ℂ}
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ))
    (hx0 : x 0 = 1) (hx1 : x 1 = a)
    (hrec : ∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) :
    ∀ k : ℕ, (x k : ℂ) = geomSum α β k
  | 0 => by simp [geomSum, hx0]
  | 1 => by
    rw [geomSum_succ]
    simp [geomSum, hx1, ← hsum]
  | k + 2 => by
    have ih1 := eq_geomSum hsum hprod hx0 hx1 hrec k
    have ih2 := eq_geomSum hsum hprod hx0 hx1 hrec (k + 1)
    rw [hrec k]
    push_cast
    rw [← hsum, ← hprod, ih1, ih2, ← geomSum_rec]

theorem main_bound :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro a q x hq ha hx0 hx1 hrec k
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := roots_of_bound hq ha
  have hq0 : 0 ≤ q := by linarith
  have hxk := eq_geomSum hsum hprod hx0 hx1 hrec k
  have hnorm : |x k| = ‖(x k : ℂ)‖ := (Complex.norm_real (x k)).symm
  rw [hnorm, hxk]
  unfold geomSum
  calc ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), q ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ j * ‖β‖ ^ (k - j)
            ≤ q ^ j * q ^ (k - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j))
                (pow_nonneg (norm_nonneg _) _) (pow_nonneg hq0 _)
          _ = q ^ (j + (k - j)) := (pow_add q j (k - j)).symm
          _ = q ^ k := by rw [Nat.add_sub_of_le hj_le]
    _ = (k + 1) * q ^ k := by simp

end RecurrenceBoundProof

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 :=
  RecurrenceBoundProof.main_bound
