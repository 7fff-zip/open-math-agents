import OMAStatements.S_arxiv_2611_30430
import Mathlib

namespace OMA.Helpers
open OMA.S_arxiv_2611_30430

theorem tri_pos {a b c : ℝ} (h : 0 < a * b * c) :
    (0 < a ∧ 0 < b ∧ 0 < c) ∨ (0 < a ∧ b < 0 ∧ c < 0) ∨ (a < 0 ∧ 0 < b ∧ c < 0) ∨
      (a < 0 ∧ b < 0 ∧ 0 < c) := by
  rcases mul_pos_iff.1 h with ⟨h1, hc⟩ | ⟨h1, hc⟩
  · rcases mul_pos_iff.1 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> tauto
  · rcases mul_neg_iff.1 h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> tauto

theorem fA (θ φ : ℝ) :
    B₀ θ φ + C₀ θ φ - A₀ θ φ = 2 * (φ * (θ + 1) * (2 * θ + φ - 1)) := by
  simp only [A₀, B₀, C₀]; ring

theorem fB (θ φ : ℝ) :
    A₀ θ φ + C₀ θ φ - B₀ θ φ = 2 * (θ * (1 - φ) * (θ + 2 * φ + 1)) := by
  simp only [A₀, B₀, C₀]; ring

theorem fC (θ φ : ℝ) :
    A₀ θ φ + B₀ θ φ - C₀ θ φ = 2 * ((φ + 1) * (1 - θ) * (θ + 1 - φ)) := by
  simp only [A₀, B₀, C₀]; ring

theorem dir_iff (θ φ : ℝ) : DirectlyAdmissible θ φ ↔
    0 < φ * (θ + 1) * (2 * θ + φ - 1) ∧ 0 < θ * (1 - φ) * (θ + 2 * φ + 1) ∧
      0 < (φ + 1) * (1 - θ) * (θ + 1 - φ) := by
  unfold DirectlyAdmissible
  have h1 := fA θ φ
  have h2 := fB θ φ
  have h3 := fC θ φ
  constructor <;> rintro ⟨g1, g2, g3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem part4 (θ φ : ℝ) : DirectlyAdmissible θ φ ↔ InF θ φ ∨ InD₂ θ φ ∨ InD₃ θ φ := by
  rw [dir_iff]
  unfold InF InD₂ InD₃
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases tri_pos h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
    rcases tri_pos h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases tri_pos h3 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;>
    first
      | (exfalso; linarith)
      | (left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
      | (right; right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · refine ⟨mul_pos (mul_pos ?_ ?_) ?_, mul_pos (mul_pos ?_ ?_) ?_,
        mul_pos (mul_pos ?_ ?_) ?_⟩ <;> linarith
    · refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ?_ ?_) ?_,
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ?_ ?_) ?_,
        mul_pos (mul_pos ?_ ?_) ?_⟩ <;> linarith
    · refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ?_ ?_) ?_,
        mul_pos (mul_pos ?_ ?_) ?_, mul_pos (mul_pos ?_ ?_) ?_⟩ <;> linarith

theorem part5 (θ φ : ℝ) : (DirectlyAdmissible θ φ ∧ 0 < θ ∧ θ < 1 ∧ 0 < φ ∧ φ < 1) ↔
    (0 < θ ∧ θ < 1 ∧ 0 < φ ∧ φ < 1 ∧ 1 < φ + 2 * θ) := by
  rw [dir_iff]
  constructor
  · rintro ⟨⟨h1, _, _⟩, t0, t1, p0, p1⟩
    refine ⟨t0, t1, p0, p1, ?_⟩
    rcases tri_pos h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> linarith
  · rintro ⟨t0, t1, p0, p1, h⟩
    exact ⟨⟨mul_pos (mul_pos p0 (by linarith)) (by linarith),
      mul_pos (mul_pos t0 (by linarith)) (by linarith),
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩, t0, t1, p0, p1⟩

theorem heron_abs (a b c : ℝ) : heronQ |a| |b| |c| = heronQ a b c := by
  have e : ∀ x y z : ℝ, heronQ x y z
      = 2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 - (x ^ 2) ^ 2 - (y ^ 2) ^ 2
        - (z ^ 2) ^ 2 := by
    intro x y z
    unfold heronQ
    ring
  rw [e, e, sq_abs, sq_abs, sq_abs]

theorem heron_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsNondegTriangle a b c ↔ 0 < heronQ a b c := by
  unfold IsNondegTriangle heronQ
  constructor
  · rintro ⟨a0, b0, c0, h1, h2, h3⟩
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  · intro h
    have hs : 0 ≤ a + b + c := by linarith
    have hs' : 0 < a + b + c := by
      rcases hs.eq_or_lt with h0 | h0
      · rw [← h0] at h
        simp at h
      · exact h0
    have hxyz : 0 < (-a + b + c) * (a - b + c) * (a + b - c) := by
      have e : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)
          = (a + b + c) * ((-a + b + c) * (a - b + c) * (a + b - c)) := by ring
      rw [e] at h
      have h2 := div_pos h hs'
      rwa [mul_div_cancel_left₀ _ hs'.ne'] at h2
    rcases tri_pos hxyz with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith

theorem part3 (θ φ : ℝ) : SignedAdmissible θ φ ↔ 0 < H θ φ := by
  unfold SignedAdmissible H
  rw [heron_iff (abs_nonneg _) (abs_nonneg _) (abs_nonneg _), heron_abs]

end OMA.Helpers

open OMA.Helpers OMA.S_arxiv_2611_30430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30430.main := by
  refine ⟨?_, ?_, part3, part4, part5⟩
  · intro θ φ
    constructor <;> (simp only [A₀, B₀, C₀, K₀, L₀]; ring)
  · intro θ φ
    simp only [H, heronQ, A₀, B₀, C₀, G]
    ring
