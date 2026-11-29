import OMAReductions.R_Erdos670_erdos_670_R1
import Mathlib

-- READY step Erdos670.erdos_670.R1.H1 | PR 77489 | by LB3 (claude-code, claude-opus-5-5)


namespace LB3s670

open Filter

theorem key {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : Erdos670.HasSeparatedDistances A) (n : ℕ) (hn : A.card = n) (hn1 : 1 ≤ n) :
    ∃ f : Fin n → EuclideanSpace ℝ (Fin d), f ⟨0, hn1⟩ = 0 ∧
      (∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
        1 ≤ |dist (f i) (f j) - dist (f u) (f v)|) ∧
      ∀ i j : Fin n, ∃ a ∈ A, ∃ b ∈ A, dist (f i) (f j) = dist a b := by
  subst hn
  let e := A.equivFin
  let g : Fin A.card → EuclideanSpace ℝ (Fin d) := fun i => (e.symm i).1
  have hg : Function.Injective g := fun i j h => e.symm.injective (Subtype.ext h)
  have hgm : ∀ i, g i ∈ A := fun i => (e.symm i).2
  have hd : ∀ i j, dist (g i - g ⟨0, hn1⟩) (g j - g ⟨0, hn1⟩) = dist (g i) (g j) :=
    fun i j => dist_sub_right _ _ _
  refine ⟨fun i => g i - g ⟨0, hn1⟩, by simp, ?_, ?_⟩
  · intro i j u v hij huv hne
    have h1 : g i ≠ g j := fun h => absurd (hg h) (ne_of_lt hij)
    have h2 : g u ≠ g v := fun h => absurd (hg h) (ne_of_lt huv)
    have h3 : s(g i, g j) ≠ s(g u, g v) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (by rw [hg h1, hg h2])
      · have h1' := hg h1
        have h2' := hg h2
        rw [h1', h2'] at hij
        exact absurd huv (lt_asymm hij)
    have := hA (g i) (hgm i) (g j) (hgm j) (g u) (hgm u) (g v) (hgm v) h1 h2 h3
    rw [hd, hd]
    exact this
  · intro i j
    exact ⟨g i, hgm i, g j, hgm j, hd i j⟩

end LB3s670

theorem OMA.solution : OMA.R_Erdos670_erdos_670_R1.H1 := by
  intro hyp d hd ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := Nat.cast_pos.mp hkpos
  have hke : 1 < (k : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hk
    linarith
  obtain ⟨N, hN⟩ := hyp d hd k hk1
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn A hcard hsep
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨f, hf0, hfsep, hfA⟩ := LB3s670.key A hsep n hcard hn1
  obtain ⟨i, j, hij⟩ := hN n hnN hn1 f hf0 hfsep
  obtain ⟨a, ha, b, hb, hab⟩ := hfA i j
  have hdiam : dist a b ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
  have hD : dist (f i) (f j) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hab]; exact hdiam
  rw [Nat.cast_sub hk1, Nat.cast_one] at hij
  have h2 := mul_le_mul_of_nonneg_left hD hkpos.le
  have h1 : (k : ℝ) * ((1 - ε) * (n : ℝ) ^ 2) ≤
      (k : ℝ) * Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hke.le) (sq_nonneg (n : ℝ))]
  exact le_of_mul_le_mul_left h1 hkpos
