import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

/-! A gluing argument transfers reciprocal mass bounds for a fixed infinite set
to uniform bounds for finite windows. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3

open Filter OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- From a sequence of finite progression-free windows escaping to infinity,
one can select infinitely many whose union is still progression-free. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ (b : ℕ → ℕ) (S : ℕ → Finset ℕ),
    (∀ n, n ≤ b n) →
    (∀ n x, x ∈ S n → ∃ j ∈ Finset.Ico (b n) (2 * b n),
      4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) →
    (∀ n, (S n : Set ℕ).IsAPOfLengthFree k) →
    ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧ ∃ᶠ n in atTop, (S n : Set ℕ) ⊆ A

/-- For a single progression-free set, the reciprocal mass between X and
X squared tends to zero. The threshold may depend on the entire set. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (∑ x ∈ Finset.Icc X (X ^ 2), A.indicator (fun t : ℕ => (t : ℝ)⁻¹) x) ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H2 := by
  classical
  intro glue reciprocal k hk hmod
  apply weighted_blockDensity_of_window (by omega)
  intro ε hε
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose b hb S hwindow hfree hmass using h
  obtain ⟨A, hA, hsub⟩ := glue k (by omega) b S hb hwindow hfree
  obtain ⟨M, hM⟩ := eventually_atTop.mp (reciprocal k hk hmod A hA ε hε)
  obtain ⟨n, hn, hSn⟩ := frequently_atTop.mp hsub M
  let X := 4 ^ (b n + 1)
  have hX : M ≤ X := by
    have hpow : b n + 1 < 4 ^ (b n + 1) := Nat.lt_pow_self (by decide)
    exact hn.trans ((hb n).trans ((Nat.le_succ _).trans hpow.le))
  have hcover : S n ⊆ Finset.Icc X (X ^ 2) := by
    intro x hx
    obtain ⟨j, hj, hl, hu⟩ := hwindow n x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    have h₁ : 4 ^ b n ≤ (4 : ℕ) ^ j := pow_le_pow_right₀ (by decide) hlo
    have h₂ : 4 ^ j ≤ (4 : ℕ) ^ (2 * b n) := pow_le_pow_right₀ (by decide) hhi.le
    apply Finset.mem_Icc.mpr
    dsimp [X]
    rw [← pow_mul, show (b n + 1) * 2 = 2 * b n + 2 by omega, pow_add 4 (2 * b n) 2, pow_succ 4 (b n)]
    norm_num
    omega
  have he : (∑ x ∈ S n, A.indicator (fun t : ℕ => (t : ℝ)⁻¹) x) =
      ∑ x ∈ S n, (x : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (hSn hx) _
  apply (hmass n).not_ge
  rw [← he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hcover
    (fun x _ _ => Set.indicator_nonneg (fun t _ => inv_nonneg.mpr (Nat.cast_nonneg t)) x)).trans
    (hM X hX)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3
