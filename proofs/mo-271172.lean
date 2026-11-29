import OMAStatements.S_mo_271172
import Mathlib

open scoped ContDiff Topology

private theorem main :
    let gradient := fun (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) =>
      (deriv (fun x => f (x, z.2)) z.1, deriv (fun y => f (z.1, y)) z.2)
    let normSq := fun (z : ℝ × ℝ) => z.1 ^ 2 + z.2 ^ 2
    ∀ δ : ℝ, 0 < δ →
      ∃ (f : ℝ × ℝ → ℝ) (x : ℕ → ℝ × ℝ) (z : ℝ × ℝ),
        ContDiff ℝ ∞ f ∧ (∃ p, ∀ q, f p ≤ f q) ∧ gradient f (x 0) ≠ 0 ∧
        (∀ k, ∃ a : ℝ, 0 ≤ a ∧ normSq (a • gradient f (x k)) ≤ δ ^ 2 ∧
          x (k + 1) = x k - a • gradient f (x k) ∧
          ∀ b : ℝ, 0 ≤ b → normSq (b • gradient f (x k)) ≤ δ ^ 2 →
            f (x (k + 1)) ≤ f (x k - b • gradient f (x k))) ∧
        Filter.Tendsto x Filter.atTop (𝓝 z) ∧ ¬IsLocalMin f z := by
  intro gradient normSq δ hδ
  let f : ℝ × ℝ → ℝ := fun z => z.1 ^ 2 + (z.2 ^ 2 - 1) ^ 2
  let t : ℕ → ℝ := fun k => if k = 0 then δ / 2 else 0
  let x : ℕ → ℝ × ℝ := fun k => (t k, 0)
  have hg (u : ℝ) : gradient f (u, 0) = (2 * u, 0) := by
    apply Prod.ext
    · change deriv (fun v : ℝ => v ^ 2 + ((0 : ℝ) ^ 2 - 1) ^ 2) u = 2 * u
      simp
    · change deriv (fun v : ℝ => u ^ 2 + (v ^ 2 - 1) ^ 2) 0 = 0
      simp
  have hnext (k : ℕ) : x (k + 1) = (0, 0) := by simp [x, t]
  refine ⟨f, x, (0, 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f]
    fun_prop
  · refine ⟨(0, 1), fun q => ?_⟩
    simpa [f] using add_nonneg (sq_nonneg q.1) (sq_nonneg (q.2 ^ 2 - 1))
  · change gradient f (t 0, 0) ≠ (0, 0)
    rw [hg]
    intro he
    have h := congrArg Prod.fst he
    norm_num [t] at h
    linarith
  · intro k
    change ∃ a : ℝ, 0 ≤ a ∧ normSq (a • gradient f (t k, 0)) ≤ δ ^ 2 ∧
      x (k + 1) = (t k, 0) - a • gradient f (t k, 0) ∧
      ∀ b : ℝ, 0 ≤ b → normSq (b • gradient f (t k, 0)) ≤ δ ^ 2 →
        f (x (k + 1)) ≤ f ((t k, 0) - b • gradient f (t k, 0))
    rw [hg, hnext]
    refine ⟨1 / 2, by norm_num, ?_, ?_, ?_⟩
    · change (1 / 2 * (2 * t k)) ^ 2 + (1 / 2 * 0) ^ 2 ≤ δ ^ 2
      by_cases hk : k = 0
      · simp only [t, if_pos hk]
        nlinarith [sq_nonneg δ]
      · simp [t, hk, sq_nonneg]
    · apply Prod.ext <;> simp <;> ring
    · intro b _ _
      change (0 : ℝ) ^ 2 + (0 ^ 2 - 1) ^ 2 ≤
        (t k - b * (2 * t k)) ^ 2 + ((0 - b * 0) ^ 2 - 1) ^ 2
      simp [sq_nonneg]
  · apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    have hne : k ≠ 0 := by omega
    simp [x, t, hne]
  · intro hmin
    have he : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), f (0, 0) ≤ f q := hmin
    obtain ⟨e, he₀, hall⟩ := Metric.eventually_nhds_iff.mp he
    let y := min (e / 2) (1 / 2)
    have hy : 0 < y := lt_min (by linarith) (by norm_num)
    have hy₁ : y ≤ 1 / 2 := min_le_right _ _
    have hye : y < e := (min_le_left _ _).trans_lt (by linarith)
    have hb : dist ((0, y) : ℝ × ℝ) (0, 0) < e := by
      rw [Prod.dist_eq]
      simp [abs_of_pos hy, he₀, hye]
    have hc := hall hb
    have hysq : 0 < y ^ 2 := by positivity
    have hysq₁ : y ^ 2 < 1 := by
      nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy₁)]
    have hlt : (y ^ 2 - 1) ^ 2 < 1 := by
      nlinarith [mul_pos hysq (show 0 < 2 - y ^ 2 by linarith)]
    exact (not_le.mpr hlt) (by simpa [f] using hc)

theorem OMA.solution : type_of% @OMA.S_mo_271172.main := main
